import Balance_Game.Executable

namespace Balance_Game.Main
open Balance_Game.Degrees Balance_Game.Degrees.Compiler Balance_Game.Machine Balance_Game.Bare

/-- The two low-level translations for the precise machines, including the
response operator on all finite histories. No compiler premise. -/
theorem compiled : TapeCompilation := by
  constructor
  · intro e
    have k : Tr (Machine.eval basis Balance.defense machines) := by track
    exact enumerator (k.apply (term e))
  · intro r
    have k : Tr (raw machines) := by track
    have st : Persists (raw machines r) := persists (causal basis Balance.defense) r
    obtain ⟨P,h⟩ := realize (k.apply (orderTr r)) st
    refine ⟨P,fun p w x => ?_⟩
    rw [← h]
    simp only [raw_aux]

theorem exact_sets : Enumerable = Turing.Enumerable := same_sets compiled

theorem tapeABC {L : Costs} (real : RealizedOnTape L) (opt : TapeOptimal L) :
    Claims L Turing.Enumerable := ordinaryABC compiled real opt

/-- In each mode the same finite machine is used for all words and
conditions. Its successful program lengths are bounded below by the
declared cost, and that minimum is attained. Absolute modes use [] as
condition, and the prefix-free mode additionally satisfies PrefixFree. -/
def ExactTapeCosts (K : Costs) : Prop :=
  ∀ r : Order, ∃ P : Turing.Program,
    (r = .pf → PrefixFree (Turing.run P)) ∧
    Shortest (fun p w => Turing.run P p (aux r w)) (cost K r)

theorem ExactTapeCosts.real {K : Costs} (h : ExactTapeCosts K) : RealizedOnTape K := by
  intro r
  obtain ⟨P,ok,m⟩ := h r
  exact ⟨P,ok,m.attain⟩

theorem exact_costs {K : Costs} (m : Lengths machines K) : ExactTapeCosts K := by
  intro r
  obtain ⟨P,hP⟩ := compiled.interpreters r
  have shortest := raw_shortest m r
  refine ⟨P,?_,?_,?_,?_⟩
  · rintro rfl p suff s t x y e f
    obtain ⟨u,hu⟩ := (hP p [] x).mpr ⟨s,e⟩
    obtain ⟨v,hv⟩ := (hP (p ++ suff) [] y).mpr ⟨t,f⟩
    exact prefix_domain (σ:=Balance.defense) proper p suff u v x y hu hv
  · intro p w t x e
    exact Turing.persist P p (aux r w) t x e
  · intro p w t x e
    obtain ⟨s,hs⟩ := (hP p w x).mpr ⟨t,e⟩
    exact shortest.lower _ _ _ _ hs
  · intro x w
    obtain ⟨p,s,hx,len⟩ := shortest.attain x w
    obtain ⟨t,ht⟩ := (hP p w x).mp ⟨s,hx⟩
    exact ⟨p,t,ht,len⟩

/-- No arbitrary model parameters are needed for this choice. Only the
unbounded minimum is noncomputable; the three interpreters have already
been compiled. -/
noncomputable def standardCosts : Costs :=
  Classical.choose (hasLengths basis Balance.defense)

theorem standard_lengths : Lengths machines standardCosts :=
  Classical.choose_spec (hasLengths basis Balance.defense)

theorem standard : ExactTapeCosts standardCosts ∧ TapeOptimal standardCosts :=
  ⟨exact_costs standard_lengths,optimal standard_lengths⟩

theorem allResults : Claims standardCosts Turing.Enumerable :=
  tapeABC standard.1.real standard.2

theorem theoremA (x : SetBits) (hx : Turing.Enumerable x) :
    ∃ y, Turing.Enumerable y ∧ ∃ c, ∀ n,
      standardCosts.cond (pre x n) (pre y (n/2)) ≤ c ∧
      standardCosts.cond (pre y (n/2)) (pre x n) ≤ c :=
  allResults.1 x hx

theorem theoremB (x y : SetBits) (hx : Turing.Enumerable x) (hy : Turing.Enumerable y) :
    ∃ w, Turing.Enumerable w ∧ ∀ r, Join standardCosts r x y w :=
  allResults.2.1 x y hx hy

theorem theoremC (r : Order) (x y : SetBits)
    (hx : Turing.Enumerable x) (hy : Turing.Enumerable y) (lt : LtDeg standardCosts r x y) :
    ∃ z, Turing.Enumerable z ∧ LtDeg standardCosts r x z ∧ LtDeg standardCosts r z y :=
  allResults.2.2 r x y hx hy lt

theorem anyOptimal {K : Costs} (h : ExactTapeCosts K) (opt : TapeOptimal K) :
    Claims K Turing.Enumerable :=
  tapeABC h.real opt

private theorem standardCoding : Coding standardCosts (FamilyOf basis Balance.defense) :=
  coding (universal proper standard_lengths) closed

/-- The additional column statements of Theorem B, on ordinary tape domains.
true specifies the even column, false the odd column. -/
def ColumnClaims (K : Costs) : Prop :=
  (∀ x, Turing.Enumerable x → ∀ p, ∃ u, Turing.Enumerable u ∧ column p u ∧
    Same K (full x) (full u)) ∧
  (∀ u v, Turing.Enumerable u → Turing.Enumerable v → column true u → column false v →
    Turing.Enumerable (supBits u v) ∧ (∀ r, Join K r u v (supBits u v)) ∧
    ∀ x y, Same K (full x) (full u) → Same K (full y) (full v) →
      ∀ r, Join K r x y (supBits u v))

theorem theoremB_columns : ColumnClaims standardCosts := by
  have H := standardCoding
  unfold ColumnClaims
  rw [← exact_sets]
  constructor
  · have cc : Universal standardCosts (FamilyOf basis Balance.defense) := by
      intro x hx
      obtain ⟨y,hy,c,hc⟩ := (abc standard_lengths).1 x hx
      exact ⟨y,hy,⟨c,fun n => (hc n).1⟩,⟨c,fun n => (hc n).2⟩⟩
    exact fun _ hx p => representatives H cc hx p
  · intro u v hu hv eu ov
    have j := columnJoin H hu hv eu ov
    refine ⟨cupCE H hu hv,j,?_⟩
    intro x y hx hy r
    obtain ⟨a,b,l⟩ := j r
    have P := H.toPostprocess
    exact ⟨(hx.1.lift P r).trans P a, (hy.1.lift P r).trans P b, fun z xz yz =>
      l z ((hx.2.lift P r).trans P xz) ((hy.2.lift P r).trans P yz)⟩

theorem columnsAnyOptimal {K : Costs} (h : ExactTapeCosts K) (opt : TapeOptimal K) :
    ColumnClaims K := by
  have kl := dominates_tapes standard_lengths h.real
  have lk := tape_dominates compiled standard_lengths opt
  simpa only [ColumnClaims,Same,join_iff kl lk,below_iff kl lk] using theoremB_columns

/-- Existence, exactness, optimality and the three paper statements
together, with no hypotheses. -/
theorem verified : ∃ K, ExactTapeCosts K ∧ TapeOptimal K ∧ Claims K Turing.Enumerable :=
  ⟨standardCosts,standard.1,standard.2,allResults⟩

end Balance_Game.Main
