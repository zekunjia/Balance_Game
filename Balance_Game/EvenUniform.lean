import Balance_Game.EvenRooms

namespace Balance_Game.Even
open Balance_Game.Machine Balance_Game.Bare

/-- The constructive six-stage strategy. No game parameter or future
offer is used in its initialization or transition. -/
def computableStrategy : Strategy :=
  strategy (Transfer.six Online.machine)

theorem computableStrategy_unordered (z : computableStrategy.State) {xs ys : List Nat}
    (same : ∀ x, x ∈ xs ↔ x ∈ ys) :
    computableStrategy.step z xs = computableStrategy.step z ys :=
  unordered (Transfer.six Online.machine) z same

theorem computableStrategy_wins (k : Nat) (hk : 25 * 2^100 * (5^6 + 1) + 1 ≤ k) :
    Winning k computableStrategy :=
  transfer (Transfer.six Online.machine) (by decide) (by decide) hk

theorem tapeStrategy : ∃ P, Computes P computableStrategy := by
  letI : Rep Online.machine.State := inferInstanceAs (Rep Online.State)
  letI : Tr Online.machine.init := inferInstanceAs (Tr Online.init)
  letI : Tr Online.machine.step := inferInstanceAs (Tr Online.step)
  exact tapeSix Online.machine

/-- Uniform Theorem E. One tape program computes one winning strategy
at every sufficiently large parameter, with the original six-stage bound. -/
theorem uniform_computable_win :
    ∃ (s : Strategy) (P : Turing.Program), Computes P s ∧
      ∀ k ≥ 25 * 2^100 * (5^6 + 1) + 1, Winning k s := by
  obtain ⟨P, hp⟩ := tapeStrategy
  exact ⟨computableStrategy, P, hp, computableStrategy_wins⟩

theorem computable_concrete_win : Winning (2^119) computableStrategy :=
  computableStrategy_wins _ (by decide)

/-- In particular, a single program halts with a legal response at every
turn of every legal play, using just the previous and current offers. -/
theorem uniform_tape_replies :
    ∃ P : Turing.Program, ∀ k ≥ 25 * 2^100 * (5^6 + 1) + 1,
      ∀ h xs, LegalHistory k h → Offer k h.flatten xs →
        ∃ d, Reply (replies computableStrategy h) xs d ∧
          ∃ t, Turing.run P (encodeOffers h) (encodeOffer xs) t = some (Turing.unary d) := by
  obtain ⟨P, hp⟩ := tapeStrategy
  exact ⟨P, fun k hk _ _ hh hx => hp.reply (computableStrategy_wins k hk) hh hx⟩

end Balance_Game.Even
