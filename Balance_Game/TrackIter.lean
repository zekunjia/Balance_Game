import Balance_Game.Tracks

/-! Tracking primitive recursion and natural arithmetic by combinator terms. -/
namespace Balance_Game.Bare
open V

def iter {α : Type} (z : α) (f : Nat → α → α) : Nat → α
  | 0 => z
  | n+1 => f n (iter z f n)

namespace Recursor

/-- State (m, ((z, f), n)), with m the body itself. -/
def state (m u v : V) (n : Nat) := pair m (pair (pair u v) (tag n))

def predIndex := C (C S S) S
def callStep := C (P (C (C S F) S) predIndex) A
def recurse := C (P F (P F (P (C S F) predIndex))) A
def body := C (P (C S S) (P F S))
  (I (C S (C F F)) (C (P callStep recurse) A))

theorem zero (u v : V) : App body (state body u v 0) u :=
  .seq (.pair (.seq .snd .snd) (.pair .fst .snd)) (.ifNil (.seq .snd (.seq .fst .fst)))

theorem predecessor (m u v : V) (n : Nat) :
    App predIndex (state m u v (n+1)) (tag n) :=
  .seq (.seq .snd .snd) .snd

theorem next (u v w y z : V) (n : Nat)
    (rec : App body (state body u v n) y)
    (step : App v (tag n) w) (done : App w y z) :
    App body (state body u v (n+1)) z := by
  have ix := predecessor body u v n
  have a : App callStep (state body u v (n+1)) w :=
    .seq (.pair (.seq (.seq .snd .fst) .snd) ix) (.eval step)
  have b : App recurse (state body u v (n+1)) y :=
    .seq (.pair .fst (.pair .fst (.pair (.seq .snd .fst) ix))) (.eval rec)
  exact .seq (.pair (.seq .snd .snd) (.pair .fst .snd))
    (.ifPair (.seq (.pair a b) (.eval done)))

variable {α : Type} [Rep α]

theorem run {z : α} {f : Nat → α → α} {u v : V} (hz : rel z u) (hf : rel f v)
    (n : Nat) : ∃ y, App body (state body u v n) y ∧ rel (iter z f n) y := by
  induction n with
  | zero => exact ⟨u,zero _ _,hz⟩
  | succ n ih =>
    obtain ⟨y,rec,hy⟩ := ih
    obtain ⟨w,step,hw⟩ := hf n (tag n) rfl
    obtain ⟨a,done,ha⟩ := hw _ _ hy
    exact ⟨a,next u v w y a n rec step done,ha⟩

theorem uncurry_iter :
    Tr (fun p : (α × (Nat → α → α)) × Nat => iter p.1.1 p.1.2 p.2) := by
  refine ⟨C (P (K body) (P F S)) body,?_⟩
  rintro p _ ⟨uv,a,rfl,⟨u,v,rfl,hz,hf⟩,hn⟩
  change a = tag p.2 at hn
  subst a
  obtain ⟨y,e,hy⟩ := run hz hf p.2
  exact ⟨y,.seq (.pair .k (.pair .fst .snd)) e,hy⟩

end Recursor

instance tr_iter {α : Type} [Rep α] : Tr (@iter α) :=
  Tr.cur (Tr.cur (Recursor.uncurry_iter (α:=α)))

instance tr_succ : Tr Nat.succ :=
  ⟨P (K nil) (B (K nil) (P F S)),by
    intro n u h
    change u = tag n at h
    subst u
    cases n with
    | zero => exact ⟨_,.pair .k (.left .k),rfl⟩
    | succ n => exact ⟨_,.pair .k (.right (.pair .fst .snd)),rfl⟩⟩

instance tr_pred : Tr Nat.pred :=
  ⟨B (K nil) S,by
    intro n u h
    change u = tag n at h
    subst u
    cases n with
    | zero => exact ⟨_,.left .k,rfl⟩
    | succ n => exact ⟨_,.right .snd,rfl⟩⟩

#print axioms tr_iter

end Balance_Game.Bare
