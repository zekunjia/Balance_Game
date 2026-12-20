import Balance_Game.Executable

namespace Balance_Game.Forest

/-- Explicit list of blocks after the first point on a forest path. -/
inductive Route : Block → List Block → Block → Prop
  | refl (u : Block) : Route u [] u
  | down {u w v : Block} {ws : List Block} :
    Child u w → Route w ws v → Route u (w :: ws) v

theorem Route.path {u v : Block} {ws : List Block} (r : Route u ws v) : Path u v := by
  induction r with
  | refl => exact .refl _
  | down c _ ih => exact .down c ih

end Balance_Game.Forest

namespace Balance_Game.Bare
open Balance_Game.Forest

instance : Rep Block := ⟨fun b => rel (b.h,b.i)⟩
instance : Tr Block.mk := by
  obtain ⟨c,h⟩ := (show Tr (@Prod.mk Nat Nat) by infer_instance).un
  refine ⟨c,fun x u hx => ?_⟩
  obtain ⟨d,e,hd⟩ := h x u hx
  exact ⟨d,e,fun y v hy => hd y v hy⟩

instance : Tr Block.h := by
  obtain ⟨c,h⟩ := (show Tr (@Prod.fst Nat Nat) by infer_instance).un
  exact ⟨c,fun b u hb => h (b.h,b.i) u hb⟩
instance : Tr Block.i := by
  obtain ⟨c,h⟩ := (show Tr (@Prod.snd Nat Nat) by infer_instance).un
  exact ⟨c,fun b u hb => h (b.h,b.i) u hb⟩
instance : Tr Block.lo := by unfold Block.lo; arithTrack
instance : Tr Block.hi := by unfold Block.hi; arithTrack

end Balance_Game.Bare
