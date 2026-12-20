import Balance_Game.Upper
import Balance_Game.Defense
import Balance_Game.DegreesCompiler

/-! Public corollaries, using the two independently constructed strategies. -/
namespace Balance_Game.Even

abbrev History := List (List Nat × Nat)
abbrev Challenger := History → List Nat
def offered (h : History) := h.flatMap Prod.fst
def replied (h : History) := h.map Prod.snd

/-- No restriction on how an opponent may depend on the complete play so far. -/
inductive Match (k : Nat) (f : Challenger) (s : Strategy) : s.State → History → Prop
  | start : Match k f s s.init []
  | next {z h} : Match k f s z h → Offer k (offered h) (f h) →
      Reply (replied h) (f h) (s.step z (f h)).1 →
      Match k f s (s.step z (f h)).2 ((f h,(s.step z (f h)).1) :: h)

def FirstForces (k : Nat) (f : Challenger) : Prop :=
  ∀ s : Strategy, ∃ z h, Match k f s z h ∧ Offer k (offered h) (f h) ∧
    ¬∃ d, Reply (replied h) (f h) d

theorem next_available {k : Nat} {s : Strategy} (win : Winning k s)
    {f : Challenger} {z h} (r : Match k f s z h) (o : Offer k (offered h) (f h)) :
    Reply (replied h) (f h) (s.step z (f h)).1 := by
  apply win _ o
  clear o
  induction r with
  | start => exact .nil
  | next _ off _ ih => exact .play ih off

theorem not_universal : ¬∀ k ≥ 4, ∃ f, FirstForces k f := by
  intro all
  obtain ⟨f,force⟩ := all (2^119) (by decide)
  obtain ⟨z,h,r,o,bad⟩ := force largeStrategy
  exact bad ⟨_,next_available concreteWin r o⟩

end Balance_Game.Even

namespace Balance_Game.Balance
open Letter

/-- State the guarantee in chronological order, with no reference to the
reversed-list convention, on every contiguous segment at every cut. -/
def Chronological (es : List Event) :=
  ∀ y (p q : List Letter) n,
    (J < n → (project y es).reverse ≠ p ++ (List.replicate n A ++ q)) ∧
    (1 < n → (project y es).reverse ≠ p ++ (List.replicate n D ++ q))

theorem chronological {es : List Event} (h : Safe J es) : Chronological es := by
  intro y p q n
  have e := (h y).excludes q.reverse p.reverse n
  constructor
  · intro hn he
    exact e.1 hn (by simpa [List.append_assoc] using List.reverse_eq_iff.mp he)
  · intro hn he
    exact e.2 hn (by simpa [List.append_assoc] using List.reverse_eq_iff.mp he)

theorem each_move (rs : List Round) (h : Follows defense rs) (a : Nat)
    (fresh : (A,a) ∉ events rs) :
    Chronological (events rs) ∧ Chronological ((A,a) :: events rs) ∧
    Legal (events rs) (defense rs a) ∧ Chronological (events ((a,defense rs a) :: rs)) := by
  obtain ⟨p,t⟩ := theoremD rs h
  obtain ⟨u,v,w⟩ := t a fresh
  exact ⟨chronological p,chronological u,v,chronological w⟩

theorem total_extension (rs : List Round) (a : Nat)
    (bad : ¬ Follows defense rs ∨ (A,a) ∈ events rs) : defense rs a = none := by
  exact bad.elim (fun h => pass_on_inconsistent h a) pass_on_repeat

end Balance_Game.Balance

namespace Balance_Game.Degrees

variable {M : Machines} {K : Costs} {E : Stream → Prop}

/-- Direct specialization to any given adequate machine system. The
alternative, constructed-machine specialization is in Balance_Game.Main. -/
theorem paperABC (m : Compiler.UniversalMachines M K E)
    (h : Compiler.Closed M Balance.defense E) :
    (∀ x, CE E x → ∃ y, CE E y ∧ Compression K x y) ∧
    (∀ x y, CE E x → CE E y → ∃ w, CE E w ∧ ∀ r, Join K r x y w) ∧
    (∀ r x y, CE E x → CE E y → LtDeg K r x y →
      ∃ z, CE E z ∧ LtDeg K r x z ∧ LtDeg K r z y) :=
  Compiler.main Balance.theoremD m h

end Balance_Game.Degrees
