import Balance_Game.TrackBasic
import Lean.Elab.Tactic.Basic
import Lean.Meta.AppBuilder
import Lean.Meta.SynthInstance

namespace Balance_Game.Bare.Track
open Lean Meta Elab Tactic

partial def derive (e : Expr) (ctx : Option Expr := none) : MetaM Expr := do
  let e := e.consumeMData.headBeta
  if let .letE _ _ v b _ := e then return ← derive (b.instantiate1 v) ctx
  if let some g := ctx then
    let ty ← inferType g
    if e == g then return mkApp2 (mkConst ``Tr.id) ty (← synthInstance (← mkAppM ``Rep #[ty]))
    unless e.containsFVar g.fvarId! do
      return ← mkAppM ``Tr.const #[ty,← derive e]
    if let .lam _ t b _ := e then
      let pq ← mkAppM ``Prod #[ty,t]
      return ← withLocalDeclD `p pq fun p => do
        let l ← mkAppM ``Prod.fst #[p]
        let r ← mkAppM ``Prod.snd #[p]
        let u := (b.instantiate1 r).replaceFVar g l
        let pf ← derive u p
        let pf ← mkAppM ``Tr.cur #[pf]
        return pf
    if let .app f x := e then
      return ← mkAppM ``Tr.app #[← derive f g,← derive x g]
    throwError "Cannot lift {e} in {g}"
  if let .lam n t b _ := e then
    return ← withLocalDeclD n t fun x => derive (b.instantiate1 x) x
  let target ← mkAppM ``Tr #[e]
  if let some v ← synthInstance? target then return v
  if let .app f x := e then
    if (← whnf (← inferType f)).isArrow then
      return ← mkAppM ``Tr.apply #[← derive f,← derive x]
  throwError "No compiled definition for {e}"

elab "track" : tactic => withMainContext do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  unless ty.isAppOf ``Tr do throwError "Expected Tr"
  let pf ← derive ty.appArg!
  unless ← isDefEq ty (← inferType pf) do
    throwError "Derived wrong type {← inferType pf}"
  g.assign pf
  replaceMainGoal []

end Balance_Game.Bare.Track
