import Balance_Game.TrackGame
import Balance_Game.TrackFunding

namespace Balance_Game.Bare
open Balance_Game.Balance Balance_Game.Funding Balance_Game.Decision

def asTurn (v : Turn) : (List Op) × (Nat) × (State) × (State) := (v.h,v.x,v.s,v.cut)
instance : Rep Turn := ⟨fun x => rel (asTurn x)⟩
instance : Tr Turn.mk := by
  have k : Tr (fun (a0 : List Op) (a1 : Nat) (a2 : State) (a3 : State) => (a0,a1,a2,a3)) := by track
  obtain ⟨d,h⟩ := k.compiled
  refine ⟨d,?_⟩
  intro x0 v0 hx0
  obtain ⟨u0,e0,h0⟩ := h x0 v0 hx0
  refine ⟨_,e0,?_⟩
  intro x1 v1 hx1
  obtain ⟨u1,e1,h1⟩ := h0 x1 v1 hx1
  refine ⟨_,e1,?_⟩
  intro x2 v2 hx2
  obtain ⟨u2,e2,h2⟩ := h1 x2 v2 hx2
  refine ⟨_,e2,?_⟩
  intro x3 v3 hx3
  obtain ⟨u3,e3,h3⟩ := h2 x3 v3 hx3
  exact ⟨_,e3,h3⟩
instance : Tr Turn.h := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (List Op) × (Nat) × (State) × (State) => x.1) by track).un
  exact ⟨d,fun x u h1 => h (asTurn x) u h1⟩
instance : Tr Turn.x := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (List Op) × (Nat) × (State) × (State) => x.2.1) by track).un
  exact ⟨d,fun x u h1 => h (asTurn x) u h1⟩
instance : Tr Turn.s := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (List Op) × (Nat) × (State) × (State) => x.2.2.1) by track).un
  exact ⟨d,fun x u h1 => h (asTurn x) u h1⟩
instance : Tr Turn.cut := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (List Op) × (Nat) × (State) × (State) => x.2.2.2) by track).un
  exact ⟨d,fun x u h1 => h (asTurn x) u h1⟩

end Balance_Game.Bare
