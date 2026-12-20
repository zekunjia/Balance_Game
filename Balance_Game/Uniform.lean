import Balance_Game.Executable

namespace Balance_Game.Balance
open Balance_Game.Machine Balance_Game.Bare

/-- Increasing the bound for Player 1 leaves the bound of one for Player 2 intact. -/
theorem Safe.mono {j k : Nat} {es : List Event} (h : Safe j es) (le : j ≤ k) :
    Safe k es := by
  intro y pre rest eq
  obtain ⟨a, d⟩ := h y pre rest eq
  exact ⟨Nat.le_trans a le, d⟩

/-- The strategy and its legal replies are unchanged when the bound increases. -/
theorem Wins.mono {j k : Nat} {σ : Strategy} (win : Wins j σ) (le : j ≤ k) :
    Wins k σ := by
  intro rs follows
  obtain ⟨safe, step⟩ := win rs follows
  refine ⟨safe.mono le, ?_⟩
  intro a fresh
  obtain ⟨before, legal, after⟩ := step a fresh
  exact ⟨before.mono le, legal, after.mono le⟩

theorem defense_wins (k : Nat) (hk : J ≤ k) : Wins k defense :=
  theoremD.mono hk

/-- On every finite history and current input the program halts and returns
exactly the encoded reply. The game parameter is not an input. -/
def Computes (P : Turing.Program) (σ : Strategy) : Prop :=
  ∀ h a x, (∃ t, Turing.run P (encodeHistory h) (Turing.unary a) t = some x) ↔
    x = encodeReply (σ h a)

/-- Uniform Theorem D: one strategy and one program work for every k ≥ J. -/
theorem uniform_computable_win :
    ∃ (σ : Strategy) (P : Turing.Program), Computes P σ ∧ ∀ k ≥ J, Wins k σ := by
  obtain ⟨P, computes⟩ := tapeDefense
  exact ⟨defense, P, computes, defense_wins⟩

end Balance_Game.Balance
