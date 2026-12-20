import Balance_Game.Decision
import Balance_Game.Variation

namespace Balance_Game.Decision
open Balance_Game.Balance Balance_Game.Funding Balance_Game.Price

/-- `cut` is the state immediately after the latest payment ≤ the new cut. -/
def marked (s cut : State) (v : Node) : Prop :=
  1 ≤ Variation.scale v.ht * ((s v).variation - (cut v).variation)
instance (s cut : State) (v : Node) : Decidable (marked s cut v) :=
  inferInstanceAs (Decidable ((1:Rat) ≤ _))

def onM (s cut : State) (m : Node) (u : Nat) (v : Node) :=
  m.within v ∧ ¬v.has u ∧ marked s cut v

def onX (s cut : State) (m : Node) (u : Nat) (v : Node) :=
  ¬m.within v ∧ v.has u ∧ marked s cut v

instance (s cut : State) (m : Node) (u : Nat) (v : Node) :
    Decidable (onM s cut m u v) := by unfold onM Node.within; infer_instance
instance (s cut : State) (m : Node) (u : Nat) (v : Node) :
    Decidable (onX s cut m u v) := by unfold onX Node.within; infer_instance

def common (m : Node) (u : Nat) := level (max m.hi u)
def path (m : Node) (u a : Nat) := (List.range (common m u + 1)).map (atSite · a)

def left? (s cut : State) (m : Node) (u : Nat) :=
  (path m u m.lo).find? fun v => decide (onM s cut m u v)
def right? (s cut : State) (m : Node) (u : Nat) :=
  (path m u u).reverse.find? fun v => decide (onX s cut m u v)

/-- Second component distinguishes variation from the site account. -/
def target (s cut : State) (m : Offer) (u : Nat) : Node × Bool :=
  let site := (atSite 0 u, false)
  if u < m.support.hi then
    match left? s cut m.owner u with
    | some v => (v,true)
    | none => match right? s cut m.owner u with
      | some v => (v,true)
      | none => site
  else site

theorem target_spec (s cut : State) (m : Offer) (u : Nat) :
    target s cut m u = (atSite 0 u,false) ∨
    (u < m.support.hi ∧ (target s cut m u).2 = true ∧
    (onM s cut m.owner u (target s cut m u).1 ∨ onX s cut m.owner u (target s cut m u).1)) := by
  unfold target
  dsimp only
  split
  · rename_i e
    cases l : left? s cut m.owner u with
    | some v =>
      unfold left? at l
      have h := List.find?_some l
      exact .inr ⟨e,rfl,.inl (of_decide_eq_true h)⟩
    | none =>
      cases r : right? s cut m.owner u with
      | some v =>
        unfold right? at r
        have h := List.find?_some r
        exact .inr ⟨e,rfl,.inr (of_decide_eq_true h)⟩
      | none => exact .inl rfl
  · exact .inl rfl

end Balance_Game.Decision
