import Balance_Game.TrackBool
import Balance_Game.Main
namespace Balance_Game.Bare
open Balance_Game.Balance Balance_Game.Funding Balance_Game.Decision Balance_Game.Degrees Balance_Game.Machine Balance_Game.Machine.Turing

def asNode (v : Node) : (Nat) × (Nat) := (v.ht,v.idx)
instance : Rep Node := ⟨fun x => rel (asNode x)⟩
instance : Tr Node.mk := by
  have k : Tr (fun (a0 : Nat) (a1 : Nat) => (a0,a1)) := by track
  obtain ⟨d,h⟩ := k.compiled
  refine ⟨d,?_⟩
  intro x0 v0 hx0
  obtain ⟨u0,e0,h0⟩ := h x0 v0 hx0
  refine ⟨_,e0,?_⟩
  intro x1 v1 hx1
  obtain ⟨u1,e1,h1⟩ := h0 x1 v1 hx1
  exact ⟨_,e1,h1⟩
instance : Tr Node.ht := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Nat) × (Nat) => x.1) by track).un
  exact ⟨d,fun x u h1 => h (asNode x) u h1⟩
instance : Tr Node.idx := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Nat) × (Nat) => x.2) by track).un
  exact ⟨d,fun x u h1 => h (asNode x) u h1⟩


def asOrder : Order → Bool × Bool
  | .rel => (false,false)
  | .plain => (true,false)
  | .pf => (false,true)
instance : Rep Order := ⟨fun x => rel (asOrder x)⟩
instance : Tr Order.rel := ⟨(show Tr (asOrder .rel) by rw [asOrder]; track).compiled⟩
instance : Tr Order.plain := ⟨(show Tr (asOrder .plain) by rw [asOrder]; track).compiled⟩
instance : Tr Order.pf := ⟨(show Tr (asOrder .pf) by rw [asOrder]; track).compiled⟩
instance : Tr asOrder := ⟨D,fun _ _ h => ⟨_,same,h⟩⟩


def asMove : Move → Bool × Bool
  | .left => (false,false)
  | .stay => (true,false)
  | .right => (false,true)
instance : Rep Move := ⟨fun x => rel (asMove x)⟩
instance : Tr Move.left := ⟨(show Tr (asMove .left) by rw [asMove]; track).compiled⟩
instance : Tr Move.stay := ⟨(show Tr (asMove .stay) by rw [asMove]; track).compiled⟩
instance : Tr Move.right := ⟨(show Tr (asMove .right) by rw [asMove]; track).compiled⟩
instance : Tr asMove := ⟨D,fun _ _ h => ⟨_,same,h⟩⟩


def asLetter : Letter → Bool
  | .A => false
  | .D => true

instance : Rep Letter := ⟨fun x => rel (asLetter x)⟩
instance : Tr Letter.A := ⟨(show Tr (asLetter .A) by rw [asLetter]; track).compiled⟩
instance : Tr Letter.D := ⟨(show Tr (asLetter .D) by rw [asLetter]; track).compiled⟩
instance : Tr asLetter := ⟨D,fun _ _ h => ⟨_,same,h⟩⟩

def asWindow (v : Window) : (Nat) × (Nat) := (v.lo,v.hi)
instance : Rep Window := ⟨fun x => rel (asWindow x)⟩
instance : Tr Window.mk := by
  have k : Tr (fun (a0 : Nat) (a1 : Nat) => (a0,a1)) := by track
  obtain ⟨d,h⟩ := k.compiled
  refine ⟨d,?_⟩
  intro x0 v0 hx0
  obtain ⟨u0,e0,h0⟩ := h x0 v0 hx0
  refine ⟨_,e0,?_⟩
  intro x1 v1 hx1
  obtain ⟨u1,e1,h1⟩ := h0 x1 v1 hx1
  exact ⟨_,e1,h1⟩
instance : Tr Window.lo := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Nat) × (Nat) => x.1) by track).un
  exact ⟨d,fun x u h1 => h (asWindow x) u h1⟩
instance : Tr Window.hi := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Nat) × (Nat) => x.2) by track).un
  exact ⟨d,fun x u h1 => h (asWindow x) u h1⟩


def asOffer (v : Offer) : (Node) × (Node) × (Window) := (v.owner,v.dest,v.support)
instance : Rep Offer := ⟨fun x => rel (asOffer x)⟩
instance : Tr Offer.mk := by
  have k : Tr (fun (a0 : Node) (a1 : Node) (a2 : Window) => (a0,a1,a2)) := by track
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
instance : Tr Offer.owner := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Node) × (Node) × (Window) => x.1) by track).un
  exact ⟨d,fun x u h1 => h (asOffer x) u h1⟩
instance : Tr Offer.dest := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Node) × (Node) × (Window) => x.2.1) by track).un
  exact ⟨d,fun x u h1 => h (asOffer x) u h1⟩
instance : Tr Offer.support := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Node) × (Node) × (Window) => x.2.2) by track).un
  exact ⟨d,fun x u h1 => h (asOffer x) u h1⟩


def asMachines (v : Machines) : (Steps) × (Steps) × (Steps) := (v.rel,v.plain,v.pf)
instance : Rep Machines := ⟨fun x => rel (asMachines x)⟩
instance : Tr Machines.mk := by
  have k : Tr (fun (a0 : Steps) (a1 : Steps) (a2 : Steps) => (a0,a1,a2)) := by track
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
instance : Tr Machines.rel := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Steps) × (Steps) × (Steps) => x.1) by track).un
  exact ⟨d,fun x u h1 => h (asMachines x) u h1⟩
instance : Tr Machines.plain := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Steps) × (Steps) × (Steps) => x.2.1) by track).un
  exact ⟨d,fun x u h1 => h (asMachines x) u h1⟩
instance : Tr Machines.pf := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Steps) × (Steps) × (Steps) => x.2.2) by track).un
  exact ⟨d,fun x u h1 => h (asMachines x) u h1⟩


def asStage (v : Stage) : (SetBits) × (Nat → Nat) := (v.D,v.L)
instance : Rep Stage := ⟨fun x => rel (asStage x)⟩
instance : Tr Stage.mk := by
  have k : Tr (fun (a0 : SetBits) (a1 : Nat → Nat) => (a0,a1)) := by track
  obtain ⟨d,h⟩ := k.compiled
  refine ⟨d,?_⟩
  intro x0 v0 hx0
  obtain ⟨u0,e0,h0⟩ := h x0 v0 hx0
  refine ⟨_,e0,?_⟩
  intro x1 v1 hx1
  obtain ⟨u1,e1,h1⟩ := h0 x1 v1 hx1
  exact ⟨_,e1,h1⟩
instance : Tr Stage.D := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (SetBits) × (Nat → Nat) => x.1) by track).un
  exact ⟨d,fun x u h1 => h (asStage x) u h1⟩
instance : Tr Stage.L := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (SetBits) × (Nat → Nat) => x.2) by track).un
  exact ⟨d,fun x u h1 => h (asStage x) u h1⟩


def asBasis (v : Basis) : (Nat → Stream) × (Nat → Order → Steps) := (v.source,v.machines)
instance : Rep Basis := ⟨fun x => rel (asBasis x)⟩
instance : Tr Basis.mk := by
  have k : Tr (fun (a0 : Nat → Stream) (a1 : Nat → Order → Steps) => (a0,a1)) := by track
  obtain ⟨d,h⟩ := k.compiled
  refine ⟨d,?_⟩
  intro x0 v0 hx0
  obtain ⟨u0,e0,h0⟩ := h x0 v0 hx0
  refine ⟨_,e0,?_⟩
  intro x1 v1 hx1
  obtain ⟨u1,e1,h1⟩ := h0 x1 v1 hx1
  exact ⟨_,e1,h1⟩
instance : Tr Basis.source := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Nat → Stream) × (Nat → Order → Steps) => x.1) by track).un
  exact ⟨d,fun x u h1 => h (asBasis x) u h1⟩
instance : Tr Basis.machines := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Nat → Stream) × (Nat → Order → Steps) => x.2) by track).un
  exact ⟨d,fun x u h1 => h (asBasis x) u h1⟩


def asRow (v : Row) : (Nat) × (Nat) × (Nat) × (Move) × (Nat) := (v.state,v.read,v.write,v.move,v.next)
instance : Rep Row := ⟨fun x => rel (asRow x)⟩
instance : Tr Row.mk := by
  have k : Tr (fun (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Move) (a4 : Nat) => (a0,a1,a2,a3,a4)) := by track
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
  exact ⟨_,e4,h4⟩
instance : Tr Row.state := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Nat) × (Nat) × (Nat) × (Move) × (Nat) => x.1) by track).un
  exact ⟨d,fun x u h1 => h (asRow x) u h1⟩
instance : Tr Row.read := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Nat) × (Nat) × (Nat) × (Move) × (Nat) => x.2.1) by track).un
  exact ⟨d,fun x u h1 => h (asRow x) u h1⟩
instance : Tr Row.write := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Nat) × (Nat) × (Nat) × (Move) × (Nat) => x.2.2.1) by track).un
  exact ⟨d,fun x u h1 => h (asRow x) u h1⟩
instance : Tr Row.move := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Nat) × (Nat) × (Nat) × (Move) × (Nat) => x.2.2.2.1) by track).un
  exact ⟨d,fun x u h1 => h (asRow x) u h1⟩
instance : Tr Row.next := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Nat) × (Nat) × (Nat) × (Move) × (Nat) => x.2.2.2.2) by track).un
  exact ⟨d,fun x u h1 => h (asRow x) u h1⟩


def asConfig (v : Config) : (Nat) × (List Nat) × (Nat) × (List Nat) := (v.state,v.left,v.head,v.right)
instance : Rep Config := ⟨fun x => rel (asConfig x)⟩
instance : Tr Config.mk := by
  have k : Tr (fun (a0 : Nat) (a1 : List Nat) (a2 : Nat) (a3 : List Nat) => (a0,a1,a2,a3)) := by track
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
instance : Tr Config.state := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Nat) × (List Nat) × (Nat) × (List Nat) => x.1) by track).un
  exact ⟨d,fun x u h1 => h (asConfig x) u h1⟩
instance : Tr Config.left := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Nat) × (List Nat) × (Nat) × (List Nat) => x.2.1) by track).un
  exact ⟨d,fun x u h1 => h (asConfig x) u h1⟩
instance : Tr Config.head := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Nat) × (List Nat) × (Nat) × (List Nat) => x.2.2.1) by track).un
  exact ⟨d,fun x u h1 => h (asConfig x) u h1⟩
instance : Tr Config.right := by
  obtain ⟨d,h⟩ := (show Tr (fun x : (Nat) × (List Nat) × (Nat) × (List Nat) => x.2.2.2) by track).un
  exact ⟨d,fun x u h1 => h (asConfig x) u h1⟩


end Balance_Game.Bare
