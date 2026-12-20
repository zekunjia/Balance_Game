import Balance_Game.Main

/-! Separate the exact tape-model statement from the theorem in the
implemented language. Neither direction of an optimality inequality, nor
any complexity or degree conclusion, is assumed in TapeCompilation. -/
namespace Balance_Game.Main
open Balance_Game.Degrees Balance_Game.Machine Balance_Game.Degrees.Compiler

def TapeOptimal (L : Costs) :=
  ∀ r : Order, ∀ P : Turing.Program, (r = .pf → PrefixFree (Turing.run P)) →
    ∃ c, ∀ p w s x, Turing.run P p (aux r w) s = some x →
      cost L r x w ≤ p.length + c

def RealizedOnTape (L : Costs) :=
  ∀ r : Order, ∃ P : Turing.Program,
    (r = .pf → PrefixFree (Turing.run P)) ∧
    ∀ x w, ∃ p t, Turing.run P p (aux r w) t = some x ∧ p.length = cost L r x w

/-- Compiler interface. Balance_Game.Main.compiled in Balance_Game/Final.lean proves both
translations to the bare one-tape language without hypotheses. -/
structure TapeCompilation : Prop where
  streams : ∀ e : Term, ∃ P : Turing.Program, ∀ a,
    (∃ t, eval basis Balance.defense machines e t a = true) ↔
    ∃ t, (Turing.clock P (Turing.unary a) [] t).state = 0
  interpreters : ∀ r, ∃ P : Turing.Program, ∀ p w x,
    (∃ t, raw machines r p w t = some x) ↔ (∃ t, Turing.run P p (aux r w) t = some x)

theorem same_sets (h : TapeCompilation) : Enumerable = Turing.Enumerable := by
  funext x
  apply propext
  refine ⟨?_,includes_tm⟩
  rintro ⟨_,⟨e,rfl⟩,ap⟩
  obtain ⟨P,hP⟩ := h.streams e
  refine ⟨P,fun a => ?_⟩
  rw [← hP]
  obtain ⟨n,eq⟩ := ap.lim (a+1)
  have eqa (s) (hs : n ≤ s) := pre_eq.mp (eq _ hs) a (Nat.lt_succ_self a)
  constructor
  · intro ha
    exact ⟨n,(eqa n (Nat.le_refl _)).trans ha⟩
  · rintro ⟨t,ht⟩
    exact (eqa (max n t) (Nat.le_max_left _ _)).symm.trans
      (ap.mono t _ (Nat.le_max_right _ _) a ht)

theorem dominates_tapes {K L : Costs} (h : Lengths machines K) (tape : RealizedOnTape L) :
    Dominates K L := by
  intro r
  obtain ⟨P,ok,len⟩ := tape r
  obtain ⟨c,costs⟩ := optimal h r P ok
  refine ⟨c,fun x w => ?_⟩
  obtain ⟨p,s,hit,e⟩ := len x w
  rw [← e]
  exact costs p w s x hit


theorem tape_dominates {K L : Costs} (h : TapeCompilation) (m : Lengths machines K)
    (opt : TapeOptimal L) : Dominates L K := by
  intro r
  obtain ⟨P,hP⟩ := h.interpreters r
  have ok : r = .pf → PrefixFree (Turing.run P) := by
    rintro rfl p suff s t x y e f
    obtain ⟨u,hu⟩ := (hP p [] x).mpr ⟨s,e⟩
    obtain ⟨v,hv⟩ := (hP (p ++ suff) [] y).mpr ⟨t,f⟩
    exact prefix_domain (σ:=Balance.defense) proper p suff u v x y hu hv
  obtain ⟨c,bnd⟩ := opt r P ok
  refine ⟨c,fun x w => ?_⟩
  obtain ⟨p,s,hx,len⟩ := (raw_shortest m r).attain x w
  obtain ⟨t,ht⟩ := (hP p w x).mp ⟨s,hx⟩
  rw [← len]
  exact bnd p w t x ht

theorem ordinaryABC (h : TapeCompilation) {L : Costs} (tape : RealizedOnTape L)
    (opt : TapeOptimal L) : Claims L Turing.Enumerable := by
  obtain ⟨K,m,r⟩ := realized
  rw [← same_sets h]
  exact transfer (dominates_tapes m tape) (tape_dominates h m opt) r


end Balance_Game.Main
