import Balance_Game.TrackRat
import Balance_Game.TrackEquality

namespace Balance_Game.Bare
open Balance_Game.Balance Balance_Game.Funding Balance_Game.Decision

def asAccount (v : Account) : (Nat) × (Rat) × (Rat) × (Rat) × (Rat) × (Rat) := (v.count,v.pot,v.spent,v.site,v.variation,v.S)
instance : Rep Account := ⟨fun x => rel (asAccount x)⟩
instance : Tr Account.mk := by
  have k : Tr (fun (a0 : Nat) (a1 : Rat) (a2 : Rat) (a3 : Rat) (a4 : Rat) (a5 : Rat) => (a0,a1,a2,a3,a4,a5)) := by track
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
  refine ⟨_,e3,?_⟩
  intro x4 v4 hx4
  obtain ⟨u4,e4,h4⟩ := h3 x4 v4 hx4
  refine ⟨_,e4,?_⟩
  intro x5 v5 hx5
  obtain ⟨u5,e5,h5⟩ := h4 x5 v5 hx5
  exact ⟨_,e5,h5⟩
instance : Tr Account.count := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Nat) × (Rat) × (Rat) × (Rat) × (Rat) × (Rat) => x.1) by track).un
  exact ⟨d,fun x u h1 => h (asAccount x) u h1⟩
instance : Tr Account.pot := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Nat) × (Rat) × (Rat) × (Rat) × (Rat) × (Rat) => x.2.1) by track).un
  exact ⟨d,fun x u h1 => h (asAccount x) u h1⟩
instance : Tr Account.spent := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Nat) × (Rat) × (Rat) × (Rat) × (Rat) × (Rat) => x.2.2.1) by track).un
  exact ⟨d,fun x u h1 => h (asAccount x) u h1⟩
instance : Tr Account.site := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Nat) × (Rat) × (Rat) × (Rat) × (Rat) × (Rat) => x.2.2.2.1) by track).un
  exact ⟨d,fun x u h1 => h (asAccount x) u h1⟩
instance : Tr Account.variation := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Nat) × (Rat) × (Rat) × (Rat) × (Rat) × (Rat) => x.2.2.2.2.1) by track).un
  exact ⟨d,fun x u h1 => h (asAccount x) u h1⟩
instance : Tr Account.S := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Nat) × (Rat) × (Rat) × (Rat) × (Rat) × (Rat) => x.2.2.2.2.2) by track).un
  exact ⟨d,fun x u h1 => h (asAccount x) u h1⟩


def asInput (v : Input) : (Node → Nat) × (Node → Rat) × (Node → Rat) := (v.delta,v.charge,v.site)
instance : Rep Input := ⟨fun x => rel (asInput x)⟩
instance : Tr Input.mk := by
  have k : Tr (fun (a0 : Node → Nat) (a1 : Node → Rat) (a2 : Node → Rat) => (a0,a1,a2)) := by track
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
  exact ⟨_,e2,h2⟩
instance : Tr Input.delta := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Node → Nat) × (Node → Rat) × (Node → Rat) => x.1) by track).un
  exact ⟨d,fun x u h1 => h (asInput x) u h1⟩
instance : Tr Input.charge := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Node → Nat) × (Node → Rat) × (Node → Rat) => x.2.1) by track).un
  exact ⟨d,fun x u h1 => h (asInput x) u h1⟩
instance : Tr Input.site := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Node → Nat) × (Node → Rat) × (Node → Rat) => x.2.2) by track).un
  exact ⟨d,fun x u h1 => h (asInput x) u h1⟩

end Balance_Game.Bare
