import Balance_Game.EvenArithmetic

/-! Realizers for the integer wallet and descent from a selected block.
The recursion returns a function of the block index, keeping both children
available without representing an infinite tree. -/

namespace Balance_Game.Bare
open Balance_Game.Forest Balance_Game.Transfer Balance_Game.Rounding

instance : Tr allowance := by unfold allowance; track
instance : Tr seed := by unfold seed; track
instance : Tr delta := by unfold delta; arithTrack
instance : Tr pay := by unfold pay; track
instance : Tr left := by unfold left; track

instance : Tr free := by
  rw [show free = fun W u v => iter
      (fun i => 4*(credits : Int) - 3*tickets + 3*(u i : Int) - 4*v i - W ⟨0,i⟩)
      (fun h prev i => prev (2*i) + prev (2*i+1) - W ⟨h+1,i⟩) by
    funext W u v h
    induction h with
    | zero => rfl
    | succ h ih => funext i; rw [free,iter,ih]]
  track

instance : Tr space := by unfold space; track

instance : Tr descend := by
  rw [show descend = fun W u v => iter (fun i => i)
      (fun h prev i => if 0 < space W u v (left h i) then prev (2*i) else prev (2*i+1)) by
    funext W u v h
    induction h with
    | zero => rfl
    | succ h ih => funext i; rw [descend,iter,ih]]
  simp only [byPick, show ∀ x : Int, decide (0 < x) = positiveInt x from fun _ => rfl]
  track

end Balance_Game.Bare
