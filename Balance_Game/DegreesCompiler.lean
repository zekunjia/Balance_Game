import Balance_Game.DegreesMachines

/-!
# The machine hypotheses behind A–C

The relative results below use an arbitrary class of base stage enumerators.
We close it inductively under the **specific** algorithms used in the proof;
there is no hypothesis that a compressible representative, join or intermediate
degree has already been supplied. The theorem for the original base class
requires closure under those algorithms.

We exhibit the finite-step decoding machines and require the ordinary
additive optimality inequality for them. This separates the computability
and universality assumptions from all of the synchronization, limiting,
record and complexity arguments. The subsequent compiler modules supply the
bare tape realization; it is not inferred from Lean definability.
-/

namespace Balance_Game.Degrees.Compiler

/-- The effective-stream operations used by the reductions. The last two
constructors take the supplied strategy and bounded simulation tables as
algorithms. The closure is least; no arbitrary subsets or limits are added. -/
inductive Generated (M : Machines) (σ : Balance.Strategy) (base : Stream → Prop) :
    Stream → Prop where
  | input {X} : base X → Generated M σ base X
  | union {X Y} : Generated M σ base X → Generated M σ base Y →
      Generated M σ base (cup X Y)
  | insert (p : Bool) {X} : Generated M σ base X →
      Generated M σ base (fun s => pad p (X s))
  | remove {X} : Generated M σ base X → Generated M σ base (fun s => strip (X s))
  | serialized {X} : Generated M σ base X →
      Generated M σ base (reported (serial X))
  | response {X} : Generated M σ base X →
      Generated M σ base (played σ (serial X) Balance.Letter.D)
  | priority (r : Order) {X Y} : Generated M σ base X → Generated M σ base Y →
      Generated M σ base (admitted (trial M) r X Y)

variable {M : Machines} {σ : Balance.Strategy} {base eff : Stream → Prop} {K : Costs}

theorem ce_input {x} (h : CE base x) : CE (Generated M σ base) x := by
  obtain ⟨X,hx,a⟩ := h
  exact ⟨X,.input hx,a⟩

/-- Exact closure laws needed if results are desired for an independently
specified class of stage enumerators, e.g. the total computable ones. -/
structure Closed (M : Machines) (σ : Balance.Strategy) (eff : Stream → Prop) : Prop where
  union : ∀ X Y, eff X → eff Y → eff (cup X Y)
  insert : ∀ p X, eff X → eff (fun s => pad p (X s))
  remove : ∀ X, eff X → eff (fun s => strip (X s))
  serialInput : ∀ X, eff X → eff (reported (serial X))
  response : ∀ X, eff X → eff (played σ (serial X) Balance.Letter.D)
  priority : ∀ r X Y, eff X → eff Y → eff (admitted (trial M) r X Y)

theorem generatedClosed : Closed M σ (Generated M σ base) :=
  ⟨fun _ _ => .union, fun p _ => .insert p, fun _ => .remove,
    fun _ => .serialized, fun _ => .response, fun r _ _ => .priority r⟩

theorem generatedLeast (h : Closed M σ eff) (sub : ∀ X, base X → eff X)
    (X) (hx : Generated M σ base X) : eff X := by
  induction hx with
  | input g => exact sub _ g
  | union _ _ a b => exact h.union _ _ a b
  | insert p _ a => exact h.insert p _ a
  | remove _ a => exact h.remove _ a
  | serialized _ a => exact h.serialInput _ a
  | response _ a => exact h.response _ a
  | priority r _ _ a b => exact h.priority r _ _ a b

/-- Bounded search for a least successful stage. -/
def scan (P : Nat → Bool) : Nat → Option Nat
  | 0 => if P 0 then some 0 else none
  | t+1 => match scan P t with
    | some s => some s
    | none => if P (t+1) then some (t+1) else none

theorem scan_spec {P : Nat → Bool} {s t : Nat} :
    scan P t = some s ↔ s ≤ t ∧ First (fun j => P j = true) s := by
  have none_iff (t) : scan P t = none ↔ ∀ j, j ≤ t → P j ≠ true := by
    induction t with
    | zero => simp [scan]
    | succ t ih =>
      cases e : scan P t with
      | none =>
        have h := ih.mp e
        rw [scan,e]
        simp only
        split
        · rename_i f; exact iff_of_false (by simp) (fun k => k _ (Nat.le_refl _) f)
        · refine iff_of_true rfl (fun j hj => ?_)
          rcases Nat.lt_or_eq_of_le hj with lt|rfl
          · exact h _ (by omega)
          · assumption
      | some u =>
        have k : ¬(∀ j, j ≤ t → P j ≠ true) := fun h => by
          have := ih.mpr h
          simp [e] at this
        rw [scan,e]
        exact iff_of_false (by simp) (fun h => k (fun j hj => h j (by omega)))
  induction t with
  | zero =>
    rw [scan]
    split
    · rename_i a
      simp [First]
      grind
    · simp [First]
      grind
  | succ t ih =>
    rw [scan]
    cases e : scan P t with
    | some u =>
      simp only [Option.some.injEq]
      by_cases h : u = s
      · subst u; have b := ih.mp e
        exact iff_of_true rfl ⟨by omega, b.2⟩
      · have pos : ∃ j, j ≤ t ∧ P j = true := by
          apply Classical.byContradiction
          intro n
          have := (none_iff t).mpr (fun j hj hjp => n ⟨j,hj,hjp⟩)
          simp [e] at this
        obtain ⟨j,hj,hp⟩ := pos
        refine iff_of_false h ?_
        rintro ⟨_,first⟩
        have ht := first.2 j hp
        have := ih.mpr ⟨by omega, first⟩
        simp [e,h] at this
    | none =>
      have n := (none_iff t).mp e
      simp only
      have lo (j : Nat) (p : P j = true) : t+1 ≤ j := by
        exact Nat.lt_of_not_ge (fun le => n _ le p)
      split
      · rename_i a
        simp only [Option.some.injEq]
        exact ⟨fun e => by subst s; exact ⟨Nat.le_refl _, a, lo⟩,
          fun ⟨le,p,_⟩ => Nat.le_antisymm (lo _ p) le⟩
      · rename_i a
        exact iff_of_false (by simp) (fun ⟨le,p,_⟩ => a ((Nat.le_antisymm le (lo _ p)) ▸ p))

theorem scan_more {P : Nat → Bool} {s t u : Nat} (h : scan P t = some s)
    (tu : t ≤ u) : scan P u = some s := by
  obtain ⟨le,f⟩ := scan_spec.mp h
  exact scan_spec.mpr ⟨Nat.le_trans le tu, f⟩

def raw (M : Machines) : Order → Steps
  | .rel => M.rel
  | .plain => fun p _ => M.plain p []
  | .pf => fun p _ => M.pf p []

def cost (K : Costs) : Order → Word → Word → Nat
  | .rel => K.cond
  | .plain => fun x _ => K.plain x
  | .pf => fun x _ => K.pf x

theorem raw_shortest (h : Lengths M K) (r : Order) : Shortest (raw M r) (cost K r) := by
  cases r with
  | rel => exact h.relative
  | plain => exact ⟨fun p _ => h.plain.keep p [], fun p _ => h.plain.lower p [],
                    fun x _ => h.plain.attain x []⟩
  | pf => exact ⟨fun p _ => h.pf.keep p [], fun p _ => h.pf.lower p [],
                 fun x _ => h.pf.attain x []⟩

/-- A gate is either always open or queries a concrete priority record. -/
inductive Gate (M : Machines) (eff : Stream → Prop) where
  | always
  | record (r : Order) (X Y : Stream) (i : Nat) (hx : eff X) (hy : eff Y)

def allow : Gate M eff → Nat → Nat → Bool
  | .always, _, _ => true
  | .record r X Y i _ _, n, s => decide (n ≤ marks (trial M) r X Y i s)

def matchTest (Y : Stream) (g : Gate M eff) (S : Nat) (w : Word) (s : Nat) :=
  decide (S ≤ s) && allow g w.length s && (pre (Y s) w.length == w)

def extraTest (X : Stream) (n s j : Nat) (t : Nat) :=
  decide (s ≤ t ∧ changes X n t = changes X n s + j)

/-- The decoder reconstructs n from the auxiliary input. Its two loops
are bounded by the same clock, allowing arbitrary further simulation time. -/
def search (X Y : Stream) (g : Gate M eff) (S j : Nat) : Steps :=
  fun _ w b => do
    let s ← scan (matchTest Y g S w) b
    let t ← scan (extraTest X w.length s j) b
    return pre (X t) w.length

def post (M : Machines) (r : Order) (q : Word) : Steps :=
  fun p w b => do
    let y ← raw M r p w b
    M.rel q y b

/-- Small fragment of decoder syntax needed by the reductions. A postprocessor
is fixed in the machine description, *not* prepended to a variable plain
program without a delimiter. All other instructions are conditional only. -/
inductive Code (M : Machines) (eff : Stream → Prop) : Order → Type where
  | postprocess (r : Order) (q : Word) : Code M eff r
  | copy : Code M eff .rel
  | project (p : Bool) : Code M eff .rel
  | unpackBits (p : Bool) : Code M eff .rel
  | packBits (p a b : Bool) : Code M eff .rel
  | simulate (X Y : Stream) (hx : eff X) (hy : eff Y)
      (g : Gate M eff) (S j : Nat) : Code M eff .rel

def run {r} : Code M eff r → Steps
  | .postprocess r q => post M r q
  | .copy => fun _ w _ => some w
  | .project p => fun _ w _ => some (mask p w)
  | .unpackBits p => fun _ w _ => some (unpack p w)
  | .packBits p a b => fun _ w _ => some (pack p a b w)
  | .simulate X Y _ _ g S j => search X Y g S j

def Persists (m : Steps) := ∀ p w s x, m p w s = some x → ∀ t, s ≤ t → m p w t = some x

def PrefixFree (m : Steps) :=
  ∀ p suffix s t x y, m p [] s = some x → m (p ++ suffix) [] t = some y → suffix = []

theorem stable {r} (h : Lengths M K) (d : Code M eff r) : Persists (run d) := by
  intro p w s x hrun t le
  cases d with
  | postprocess r q =>
    simp only [run, post] at *
    cases e : raw M r p w s with
    | none => simp [e] at hrun
    | some y =>
      simp [e] at hrun
      simpa [(raw_shortest h r).keep _ _ _ _ e t le] using h.relative.keep q y _ _ hrun t le
  | simulate X Y _ _ g S j =>
    simp only [run,search] at *
    cases a : scan (matchTest Y g S w) s with
    | none => simp [a] at hrun
    | some u =>
      cases b : scan (extraTest X w.length u j) s with
      | none => simp [a,b] at hrun
      | some v =>
        simp [a,b] at hrun
        simp [scan_more a le, scan_more b le, hrun]
  | _ => exact hrun

theorem prefixFree (h : PrefixFree M.pf) (d : Code M eff .pf) : PrefixFree (run d) := by
  cases d with
  | postprocess q =>
    intro p suffix s t x y u v
    simp only [run,post,raw] at u v
    cases a : M.pf p [] s with
    | none => simp [a] at u
    | some i =>
      cases b : M.pf (p ++ suffix) [] t with
      | none => simp [b] at v
      | some j => exact h p suffix s t i j a b

/-- Additive machine optimality, restricted to the displayed effective
fragment. In particular c is chosen before either p or w. -/
def Covers {r} (K : Costs) (d : Code M eff r) (c : Nat) :=
  ∀ p w b x, run d p w b = some x → cost K r x w ≤ p.length + c

def Optimal (M : Machines) (K : Costs) (eff : Stream → Prop) :=
  ∀ r (d : Code M eff r), Persists (run d) → (r = .pf → PrefixFree (run d)) →
    ∃ c, Covers K d c

structure UniversalMachines (M : Machines) (K : Costs) (eff : Stream → Prop) : Prop where
  lengths : Lengths M K
  pfDomain : PrefixFree M.pf
  optimal : Optimal M K eff

variable (u : UniversalMachines M K eff) {r : Order}

theorem cover (u : UniversalMachines M K eff) (d : Code M eff r) : ∃ c, Covers K d c :=
  u.optimal r d (stable u.lengths d) (fun e => by subst r; exact prefixFree u.pfDomain d)

theorem uniform (u : UniversalMachines M K eff) (ds : List (Code M eff r)) :
    ∃ c, ∀ d ∈ ds, Covers K d c := by
  induction ds with
  | nil => exact ⟨0, by simp⟩
  | cons d ds ih =>
    obtain ⟨a,ha⟩ := cover u d
    obtain ⟨b,hb⟩ := ih
    refine ⟨max a b, fun e he p w s x ok => ?_⟩
    rcases List.mem_cons.mp he with rfl|he
    · exact Nat.le_trans (ha p w s x ok) (Nat.add_le_add_left (Nat.le_max_left a b) _)
    · exact Nat.le_trans (hb e he p w s x ok) (Nat.add_le_add_left (Nat.le_max_right a b) _)

theorem free {d : Code M eff .rel} {c} (h : Covers K d c) {w x t}
    (e : run d [] w t = some x) : K.cond x w ≤ c := by
  have eq := h _ _ _ _ e
  simpa [cost] using eq

theorem post_bound (u : UniversalMachines M K eff) (e : Nat) (r : Order) :
    ∃ c, ∀ x y z, K.cond x y ≤ e → cost K r x z ≤ cost K r y z + c := by
  obtain ⟨c,h⟩ := uniform u ((programs e).map (Code.postprocess r))
  refine ⟨c, fun x y z le => ?_⟩
  obtain ⟨q,s,hx,lq⟩ := u.lengths.relative.attain x y
  obtain ⟨p,t,hy,lp⟩ := (raw_shortest u.lengths r).attain y z
  have qmem := (programs_spec q e).mpr (by omega)
  have code := h (.postprocess r q) (List.mem_map.mpr ⟨q,qmem,rfl⟩)
  have runOk : run (Code.postprocess (M:=M) (eff:=eff) r q) p z (max s t) = some x := by
    simp [run,post,(raw_shortest u.lengths r).keep _ _ _ _ hy _ (Nat.le_max_right s t),
      u.lengths.relative.keep _ _ _ _ hx _ (Nat.le_max_left s t)]
  rw [← lp]
  exact code p z _ x runOk

theorem postprocessing (u : UniversalMachines M K eff) : Postprocess K := by
  constructor
  · obtain ⟨c,h⟩ := cover u .copy
    exact ⟨c, fun w => free h (t:=0) rfl⟩
  · intro e
    obtain ⟨a,ha⟩ := post_bound u e .rel
    obtain ⟨b,hb⟩ := post_bound u e .plain
    obtain ⟨c,hc⟩ := post_bound u e .pf
    refine ⟨max a (max b c), fun x y z le r => ?_⟩
    have u1 := ha x y z le
    have u2 := hb x y z le
    have u3 := hc x y z le
    cases r <;> simp only [cost,gap] at * <;> omega

private def bits := [false,true]

private theorem mem_bits (p : Bool) : p ∈ bits := by cases p <;> simp [bits]

theorem maskBound (u : UniversalMachines M K eff) :
    ∃ c, ∀ p w, K.cond (mask p w) w ≤ c := by
  obtain ⟨c,h⟩ := uniform u (bits.map Code.project)
  exact ⟨c, fun p w =>
    free (h (.project p) (List.mem_map.mpr ⟨p,mem_bits p,rfl⟩)) (t:=0) rfl⟩

theorem unpackBound (u : UniversalMachines M K eff) :
    ∃ c, ∀ p w, K.cond (unpack p w) w ≤ c := by
  obtain ⟨c,h⟩ := uniform u (bits.map Code.unpackBits)
  exact ⟨c, fun p w =>
    free (h (.unpackBits p) (List.mem_map.mpr ⟨p,mem_bits p,rfl⟩)) (t:=0) rfl⟩

theorem packBound (u : UniversalMachines M K eff) :
    ∃ c, ∀ p a b w, K.cond (pack p a b w) w ≤ c := by
  obtain ⟨c,h⟩ := uniform u (bits.flatMap fun p => bits.flatMap fun a =>
    bits.map (Code.packBits p a))
  refine ⟨c, fun p a b w => free (h (.packBits p a b) ?_) (t:=0) rfl⟩
  exact List.mem_flatMap.mpr ⟨p,mem_bits p,List.mem_flatMap.mpr
    ⟨a,mem_bits a,List.mem_map.mpr ⟨b,mem_bits b,rfl⟩⟩⟩

private theorem hit_length {X : Stream} {w s n}
    (e : pre (X s) n = w) : w.length = n :=
  e ▸ word_length _ _

private theorem scanFirst {P : Nat → Prop} {Q : Nat → Bool} {s t}
    (h : First P s) (test : ∀ i, Q i = true ↔ P i) (st : s ≤ t) : scan Q t = some s :=
  scan_spec.mpr ⟨st,(test s).mpr h.1,fun i e => h.2 _ ((test i).mp e)⟩

theorem searchCost {X Y : Stream} {hx : eff X} {hy : eff Y}
    {g : Gate M eff} {S j c : Nat} {w : Word} {n s t : Nat}
    (d : Covers K (.simulate X Y hx hy g S j) c)
    (h : First (fun i => S ≤ i ∧ allow g n i = true ∧ pre (Y i) n = w) s)
    (e : First (fun i => s ≤ i ∧ changes X n i = changes X n s + j) t) :
    K.cond (pre (X t) n) w ≤ c := by
  have len := hit_length h.1.2.2
  have a : scan (matchTest Y g S w) t = some s := by
    apply scanFirst h _ e.1.1
    intro i
    simp [matchTest,len,and_assoc]
  have b : scan (extraTest X n s j) t = some t := by
    apply scanFirst e _ (Nat.le_refl _)
    intro i
    simp [extraTest]
  exact free d (t:=t) (by simp [run,search,a,len,b])

private theorem zeroExtra (X : Stream) (s n : Nat) :
    First (fun i => s ≤ i ∧ changes X n i = changes X n s + 0) s :=
  ⟨⟨Nat.le_refl _,rfl⟩,fun _ h => h.1⟩

private theorem alwaysFirst {Y : Stream} {n : Nat} {w : Word} {s : Nat}
    (h : First (fun i => pre (Y i) n = w) s) :
    First (fun i => 0 ≤ i ∧ allow (Gate.always (M:=M) (eff:=eff)) n i = true ∧
      pre (Y i) n = w) s := by
  simpa [allow] using h

theorem matchCosts (u : UniversalMachines M K eff) : MatchBound K eff := by
  intro X Y hx hy
  obtain ⟨c,h⟩ := cover u (.simulate X Y hx hy .always 0 0)
  exact ⟨c, fun s n w e => searchCost h (alwaysFirst e) (zeroExtra _ _ _)⟩

theorem lagCosts (u : UniversalMachines M K eff) : LagCoding K eff := by
  intro X Y hx hy k
  obtain ⟨c,h⟩ := uniform u ((List.range (k+1)).map (Code.simulate X Y hx hy .always 0))
  refine ⟨c,fun n w s j t le p q => ?_⟩
  have hj := h (.simulate X Y hx hy .always 0 j)
    (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩)
  exact searchCost hj (alwaysFirst p) q

theorem recordCosts (u : UniversalMachines M K eff) (r : Order)
    (U V : Stream) (hu : eff U) (hv : eff V) (i : Nat) :
    WaitBound K eff (marks (trial M) r U V i) := by
  intro X Y hx hy S
  obtain ⟨c,h⟩ := cover u (.simulate X Y hx hy (.record r U V i hu hv) S 0)
  refine ⟨c,fun s n w p => searchCost h ?_ (zeroExtra X s n)⟩
  simpa [allow,hit] using p

theorem coding (u : UniversalMachines M K eff) (h : Closed M σ eff) : Coding K eff :=
  ⟨postprocessing u,matchCosts u,h.union,maskBound u,unpackBound u,packBound u,h.insert,h.remove⟩

theorem effective (u : UniversalMachines M K eff) (h : Closed M σ eff) :
    Closure K M eff σ :=
  ⟨h.serialInput,h.response,h.priority,recordCosts u⟩

/-- A–C for any stream class closed under the six displayed stage
algorithms. The only complexity assumption is optimality of the underlying
machines for the explicit fragment; neither lag costs nor priority search
costs are independent hypotheses. -/
theorem main {k} (wins : Balance.Wins k σ)
    (u : UniversalMachines M K eff) (h : Closed M σ eff) :
    (∀ x, CE eff x → ∃ y, CE eff y ∧ Compression K x y) ∧
    (∀ x y, CE eff x → CE eff y → ∃ w, CE eff w ∧ ∀ r, Join K r x y w) ∧
    (∀ r x y, CE eff x → CE eff y → LtDeg K r x y →
      ∃ z, CE eff z ∧ LtDeg K r x z ∧ LtDeg K r z y) := by
  have c := effective u h
  obtain ⟨A,B,C⟩ := consequences_of_wins (coding u h) (lagCosts u)
    (priorityCoding c u.lengths) wins (simulation c)
  refine ⟨?_,B,C⟩
  intro x hx
  obtain ⟨y,hy,p⟩ := A x hx
  exact ⟨y,hy,oneBound p⟩

/-- Unconditional closure for the generated stage algorithms: any supplied
base family is included by 'ce_input', and 'generatedLeast' shows why
these enumerators belong to any larger closed class. Optimality must hold
for decoders over *all* the generated streams. -/
theorem generated (base : Stream → Prop) {k} (wins : Balance.Wins k σ)
    (u : UniversalMachines M K (Generated M σ base)) :
    let E := Generated M σ base
    (∀ x, CE E x → ∃ y, CE E y ∧ Compression K x y) ∧
    (∀ x y, CE E x → CE E y → ∃ w, CE E w ∧ ∀ r, Join K r x y w) ∧
    (∀ r x y, CE E x → CE E y → LtDeg K r x y →
      ∃ z, CE E z ∧ LtDeg K r x z ∧ LtDeg K r z y) :=
  main wins u generatedClosed

#print axioms main
#print axioms generated

end Balance_Game.Degrees.Compiler
