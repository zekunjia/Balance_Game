import Balance_Game.EvenRounding
import Balance_Game.EvenPolicyCore

/-! Compilation of the explicit path policy. Boards are functions from
blocks to finite tuples. Evaluating a transition only queries the input
board at given blocks; no traversal of the infinite forest is required. -/

namespace Balance_Game.Bare
open Balance_Game.Policy

private abbrev CellTuple := Rat × Rat × Rat × Rat × Nat × Int
private def fields (z : Cell) : CellTuple := (z.x,z.y,z.i,z.s,z.d,z.w)
private def pack (p : CellTuple) : Cell :=
  ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2⟩

instance : Rep Cell := ⟨fun z => rel (fields z)⟩
private instance : Tr fields := ⟨D,fun _ _ h => ⟨_,same,h⟩⟩
private instance : Tr pack := ⟨D,fun _ _ h => ⟨_,same,h⟩⟩

instance : Tr Cell.mk := by
  change Tr (fun x y i s d w => pack (x,y,i,s,d,w))
  track
instance : Tr Cell.x := by change Tr (fun z => (fields z).1); track
instance : Tr Cell.y := by change Tr (fun z => (fields z).2.1); track
instance : Tr Cell.i := by change Tr (fun z => (fields z).2.2.1); track
instance : Tr Cell.s := by change Tr (fun z => (fields z).2.2.2.1); track
instance : Tr Cell.d := by change Tr (fun z => (fields z).2.2.2.2.1); track
instance : Tr Cell.w := by change Tr (fun z => (fields z).2.2.2.2.2); track

instance : Tr Costs.U := by unfold Costs.U; track
instance : Tr Costs.F := by unfold Costs.F; track
instance : Tr Rank.P := by unfold Rank.P; track
instance : Tr Rank.A := by unfold Rank.A; track
instance : Tr Rank.B := by unfold Rank.B; track
instance : Tr Rank.Q := by unfold Rank.Q; track
instance : Tr Rank.b := by unfold Rank.b; track
instance : Tr Rank.Rprior := by unfold Rank.Rprior; track
instance : Tr Rank.U := by unfold Rank.U; track
instance : Tr Rank.F := by unfold Rank.F; track

instance : Tr payments := by unfold payments; track
instance : Tr funds := by unfold funds; track
instance : Tr cost := by unfold cost; track
instance : Tr Policy.set := by unfold Policy.set; ratTrack
instance : Tr Policy.zero := by unfold Policy.zero; track

instance : Tr leafOptions := by unfold leafOptions; track
instance : Tr extendOptions := by unfold extendOptions Rank.Small; ratTrack
instance : Tr options := by unfold options; track
instance : Tr decideUpper := by unfold decideUpper Rank.Small; ratTrack
instance : Tr solve := by unfold solve; track

end Balance_Game.Bare
