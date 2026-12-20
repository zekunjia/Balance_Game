import Balance_Game.TrackRat
import Balance_Game.TrackEquality

namespace Balance_Game.Bare

theorem Fraction.decLe (x y : Rat) [Decidable (x ≤ y)] : decide (x ≤ y) = Fraction.ble x y :=
  decide_eq_decide.mpr Iff.rfl
theorem Fraction.decLt (x y : Rat) [Decidable (x < y)] : decide (x < y) = Fraction.blt x y :=
  decide_eq_decide.mpr Iff.rfl

instance trEqRat : Tr (@eqb Rat _) := Fraction.trBeq

macro "ratTrack" : tactic => `(tactic|
  (try simp only [byPick,ge_iff_le,gt_iff_lt,Ne,decAnd,decOr,decide_not,
    Fraction.decLe,Fraction.decLt,decLe,decLt,decEq,decMem,decBeq]
   track))

instance trFL : Tr Balance.L := by unfold Balance.L; track
instance trFR : Tr Balance.R := by unfold Balance.R; track

instance trAbsR : Tr Funding.absR := by unfold Funding.absR; ratTrack
instance trPos : Tr Funding.pos := by unfold Funding.pos; ratTrack
instance trQuadratic : Tr Funding.F := by unfold Funding.F; track
instance trSlope : Tr Funding.G := by unfold Funding.G; track
instance trBump : Tr Funding.bump := by unfold Funding.bump; track

instance trFP : Tr Funding.P := by unfold Funding.P; track
instance trFC : Tr Funding.C := by unfold Funding.C; track
instance trFT : Tr Funding.T := by unfold Funding.T; track
instance trFK : Tr Funding.K := by unfold Funding.K; track
instance trFQ : Tr Funding.Q := by unfold Funding.Q; track
instance trRate : Tr Funding.rate := by unfold Funding.rate; track
instance trReserve : Tr Funding.reserve := by unfold Funding.reserve; track
instance trPrincipal : Tr Funding.principal := by unfold Funding.principal; ratTrack
instance trMultiplier : Tr Funding.multiplier := by unfold Funding.multiplier; track
instance trCredit : Tr Funding.credit := by unfold Funding.credit; track

end Balance_Game.Bare
