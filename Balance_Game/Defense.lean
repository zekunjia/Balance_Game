import Balance_Game.Certified

/-! Every calculation through the provisional service is based only on
strictly earlier payments. There is no legal-reply assumption for it. -/
namespace Balance_Game.Replay
open Balance_Game.Balance Balance_Game.Funding Balance_Game.Decision
open Balance_Game.Balance.Op

theorem sparse : SparseFunded route := by
  intro h prev x high sel
  have e : dense? h x = none := by
    cases eq : dense? h x with
    | none => rfl
    | some v =>
      unfold dense? at eq
      have k := List.find?_some eq
      have hit : (inner h x).contains v ∧ t ≤ v.num (firstJ h x) := of_decide_eq_true k
      exact (Nat.not_le.mpr (sel.thin v hit.1) hit.2).elim
  apply (pending prev sel).valid.funded
  intro v
  rw [last,stateOf,step_spec]
  have norm := normalize_offer ((plan h x).choices sel).served
  change normalize (inner h x) (route h x) = (route h x) at norm
  simp only [adjust,uses,counts h v prev,pick,choose,e,owner,norm,true_and]
  rfl

end Balance_Game.Replay

namespace Balance_Game.Balance

def allocator : Alloc := allocate Replay.pick

theorem clipped : AllocatorOK J allocator :=
  allocation_of_selection (selection_of_funding (choose_geometric Replay.route)
    (all_funded Replay.sparse))

def defense : Strategy := strategy J allocator

theorem theoremD : Wins J defense := balance_of_allocator _ clipped

end Balance_Game.Balance
