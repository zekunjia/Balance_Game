import Balance_Game.TrackEquality
import Balance_Game.TreeStack
import Balance_Game.StackTape
import Balance_Game.UniversalEval
namespace Balance_Game.Bare
open Balance_Game.Degrees Balance_Game.Machine V
theorem word_ok (x : Word) : rel x (word x) := by
  induction x with
  | nil => exact ListRel.nil
  | cons b l ih => exact ListRel.cons (show rel b (bit b) from rfl) ih

theorem word_match {x : Word} {v : V} (h : rel x v) : v = word x := by
  change ListRel x v at h
  induction h with
  | nil => rfl
  | cons h _ ih => rw [word,ih,h]

theorem word_inj {x y : Word} (h : word x = word y) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [word]
  | cons b l ih =>
    cases y with
    | nil => contradiction
    | cons a k =>
      obtain ⟨he,ht⟩ := V.pair.inj h
      rw [ih ht]
      cases a <;> cases b <;> simp_all [bit]

def query (p w : Word) (t : Nat) := pair (pair (word p) (word w)) (tag t)
def advance (x : V) := nilCase x.cdr
  (pair nil (pair x.car.car (pair nil x.car.cdr))) (pair (pair nil nil) x.cdr.car)

theorem compiledAdvance : Total advance :=
  Total.input.second.choose ((Total.constant nil).join
    (Total.input.first.first.join ((Total.constant nil).join Total.input.first.second)))
    ((Total.constant (pair nil nil)).join Total.input.second.first)

def out (p w : Word) (t : Nat) : Option Word → V
  | none => pair nil (query p w (t+1))
  | some x => pair (pair nil nil) (word x)

theorem evaluate {m : Steps} (h : Tr m) :
    ∃ c : Code, ∀ p w t, Run c (query p w t) (out p w t (m p w t)) := by
  letI : Tr m := h
  have a : Tr (fun x : (Word × Word) × Nat => m x.1.1 x.1.2 x.2) := by track
  obtain ⟨f,hf⟩ := a.un
  obtain ⟨eval,ev⟩ := interpreter
  obtain ⟨const,hc⟩ := Total.constant f
  obtain ⟨step,hs⟩ := compiledAdvance
  refine ⟨.seq (.pair .id (.seq (.pair const .id) eval)) step,?_⟩
  intro p w t
  obtain ⟨v,e,r⟩ := hf ((p,w),t) (query p w t)
    ⟨_,_,rfl,⟨_,_,rfl,word_ok _,word_ok _⟩,rfl⟩
  refine .seq (.pair .id (.seq (.pair (hc _) .id) (ev _ _ _ e))) ?_
  change OptRel (m p w t) v at r
  generalize m p w t = o at r ⊢
  cases r with
  | none => exact hs _
  | some h =>
    rw [word_match h]
    exact hs _


section
variable {m : Steps} {c : Code} (e : ∀ p w t, Run c (query p w t) (out p w t (m p w t)))
include e

theorem success (stable : Compiler.Persists m) {p w x} {n k : Nat}
    (hit : m p w (n+k) = some x) : Run (.loop c) (query p w n) (word x) := by
  induction k generalizing n with
  | zero =>
    have h := e p w n
    rw [Nat.add_zero] at hit
    rw [hit] at h
    exact .done h
  | succ k ih =>
    have h := e p w n
    cases o : m p w n with
    | some y =>
      have eq := stable p w n y o (n+k.succ) (by omega)
      rw [hit] at eq
      cases eq
      rw [o] at h
      exact .done h
    | none =>
      rw [o] at h
      rw [show n+k.succ = n+1+k by omega] at hit
      exact .more h (ih hit)

theorem witness {p w : Word} {v : V} {n : Nat} (r : Run (.loop c) (query p w n) v) :
    ∃ s y, m p w s = some y ∧ v = word y := by
  generalize hn : query p w n = a at r
  generalize he : Code.loop c = b at r
  induction r generalizing n with
  | done h =>
    cases he; subst_vars
    have eq := (e p w n).det h
    cases hit : m p w n with
    | none => simp [hit,out] at eq
    | some y =>
      rw [hit] at eq
      exact ⟨n,y,hit,(V.pair.inj eq).2.symm⟩
  | more h _ _ ih =>
    cases he; subst_vars
    have eq := (e p w n).det h
    cases hit : m p w n with
    | some y => simp [hit,out] at eq
    | none =>
      rw [hit] at eq
      exact ih (n:=n+1) (V.pair.inj eq).2 rfl
  | _ => contradiction

end

/-- Exact tape semantics for any compiled deterministic stage test. -/
theorem realize {m : Steps} (h : Tr m) (stable : Compiler.Persists m) :
    ∃ P : Turing.Program, ∀ p w x, (∃ t, m p w t = some x) ↔
      ∃ t, Turing.run P p w t = some x := by
  obtain ⟨c,e⟩ := evaluate h
  let start := Code.pair .id .zero
  obtain ⟨s,hs⟩ := toStack (.seq start (.loop c))
  obtain ⟨p,hp⟩ := Balance_Game.Stack.toTape s
  refine ⟨p,fun a b x => ?_⟩
  rw [← hp,← hs]
  have init : Run start (pair (word a) (word b)) (query a b 0) := .pair .id .zero
  constructor
  · rintro ⟨n,hx⟩
    exact .seq init (success e stable (k:=n) (by simpa using hx))
  · intro r
    cases r with
    | seq g v =>
      rw [g.det init] at v
      obtain ⟨t,y,u,q⟩ := witness e v
      rw [word_inj q]
      exact ⟨t,u⟩


end Balance_Game.Bare
