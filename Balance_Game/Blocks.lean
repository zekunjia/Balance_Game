import Std

namespace Balance_Game

/-- Capacitated online selection of one block in the span of a batch.
Labels are zero-based. u and v count past inputs and outputs. -/
structure BlockRule (C n : Nat) where
  State : Type
  init : State
  step : State → List Nat → Nat × State
  Inv : State → (Nat → Nat) → (Nat → Nat) → Prop
  initial : Inv init (fun _ => 0) (fun _ => 0)
  valid : ∀ σ u v xs, Inv σ u v → xs.Pairwise (· < ·) → xs.length = n →
    (∀ b ∈ xs, u b < C) →
    let r := step σ xs
    (∃ l ∈ xs, ∃ h ∈ xs, l ≤ r.1 ∧ r.1 ≤ h) ∧
      v r.1 < C / 2 ∧
      Inv r.2 (fun b => if b ∈ xs then u b + 1 else u b)
        (fun b => if b = r.1 then v b + 1 else v b)

end Balance_Game
