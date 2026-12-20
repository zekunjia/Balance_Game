import Balance_Game.TrackStruct
import Balance_Game.TrackNat

namespace Balance_Game.Bare
variable {α β : Type} [Rep α] [Rep β]

instance trGetD : Tr (@Option.getD α) := by
  rw [show @Option.getD α = fun o a => opt a (fun x => x) o by funext o a; cases o <;> rfl]
  track

instance trIsSome : Tr (@Option.isSome α) := by
  rw [show @Option.isSome α = fun o => opt false (fun _ => true) o by funext o; cases o <;> rfl]
  track

instance trMapO : Tr (@Option.map α β) := by
  rw [show @Option.map α β = fun f o => opt none (fun x => some (f x)) o by
    funext f o; cases o <;> rfl]
  track

instance trBindO : Tr (@Option.bind α β) := by
  rw [show @Option.bind α β = fun o f => opt none f o by funext o f; cases o <;> rfl]
  track

def eqb {α : Type} [DecidableEq α] (x y : α) := decide (x = y)

instance trEqN : Tr (@eqb Nat _) := tr_dec_eq
instance trEqB : Tr (@eqb Bool _) := by
  rw [show @eqb Bool _ = fun a b : Bool => a == b by funext a b; cases a <;> cases b <;> rfl]
  track

theorem byPick {α : Type} (p : Prop) [Decidable p] (x y : α) :
    (if p then x else y) = pick (decide p) x y := by simp [pick]

theorem decEq {α : Type} [DecidableEq α] (x y : α) [Decidable (x = y)] :
    decide (x = y) = eqb x y := by unfold eqb; exact decide_eq_decide.mpr Iff.rfl

theorem decAnd (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ∧ q)] :
    decide (p ∧ q) = (decide p && decide q) := by apply Bool.eq_iff_iff.mpr; simp

theorem decOr (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ∨ q)] :
    decide (p ∨ q) = (decide p || decide q) := by apply Bool.eq_iff_iff.mpr; simp

theorem decLe (x y : Nat) [Decidable (x ≤ y)] : decide (x ≤ y) = Nat.ble x y := by
  apply Bool.eq_iff_iff.mpr; simp [Nat.ble_eq]

theorem decLt (x y : Nat) [Decidable (x < y)] : decide (x < y) = Nat.blt x y := by
  apply Bool.eq_iff_iff.mpr; simp [Nat.blt_eq]

theorem decMem {α : Type} [DecidableEq α] (x : α) (l : List α) [Decidable (x ∈ l)] :
    decide (x ∈ l) = l.any (eqb x) := by apply Bool.eq_iff_iff.mpr; simp [eqb]

theorem decBeq {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (x y : α) :
    (x == y) = eqb x y := by apply Bool.eq_iff_iff.mpr; simp [eqb]

macro "arithTrack" : tactic => `(tactic|
  (try simp only [byPick, ge_iff_le, gt_iff_lt, Ne, decAnd, decOr, decide_not, decLe, decLt, decEq, decMem, decBeq]
   track))

end Balance_Game.Bare
