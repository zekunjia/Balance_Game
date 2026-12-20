import Balance_Game.DegreesBalance

/-! Finite simulation tests (§8).  All machine tables below take a program,
a conditional input and a step bound.  The absolute tables ignore the
conditional input.  A missing minimum is not counted as a success. -/
namespace Balance_Game.Degrees

abbrev Steps := Word → Word → Nat → Option Word

def programs : Nat → List Word
  | 0 => [[]]
  | n+1 => let L := programs n
           [] :: (L.map (false :: ·) ++ L.map (true :: ·))

theorem programs_spec (p : Word) (n : Nat) : p ∈ programs n ↔ p.length ≤ n := by
  induction n generalizing p with
  | zero => simp [programs]
  | succ n ih =>
    cases p with
    | nil => simp [programs]
    | cons b p => cases b <;> simp [programs, ih]

def lengths (m : Steps) (x y : Word) (s : Nat) : List Nat :=
  ((programs s).filter (fun p => m p y s == some x)).map List.length

def current (m : Steps) (x y : Word) (s : Nat) : Option Nat :=
  (lengths m x y s).min?

/-- The length equals the shortest successful program, and reported successes
persist at all higher bounds. Optimality between machines is a separate issue. -/
structure Shortest (m : Steps) (cost : Word → Word → Nat) : Prop where
  keep : ∀ p y s x, m p y s = some x → ∀ t, s ≤ t → m p y t = some x
  lower : ∀ p y s x, m p y s = some x → cost x y ≤ p.length
  attain : ∀ x y, ∃ p s, m p y s = some x ∧ p.length = cost x y

theorem current_correct {m : Steps} {cost} (h : Shortest m cost) (x y : Word) :
    eventually (fun s => current m x y s = some (cost x y)) := by
  obtain ⟨p, t, ht, hp⟩ := h.attain x y
  refine ⟨max t p.length, fun s hs => ?_⟩
  change current m x y s = some (cost x y)
  rw [current, List.min?_eq_some_iff]
  constructor
  · apply List.mem_map.mpr
    exact ⟨p, List.mem_filter.mpr ⟨(programs_spec _ _).mpr (by omega),
      beq_iff_eq.mpr (h.keep p y t x ht s (by omega))⟩, hp⟩
  · intro n hn
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
    exact h.lower q y s x (beq_iff_eq.mp (List.mem_filter.mp hq).2)

structure Machines where
  rel : Steps
  plain : Steps
  pf : Steps

structure Lengths (M : Machines) (K : Costs) : Prop where
  relative : Shortest M.rel K.cond
  plain : Shortest M.plain (fun x _ => K.plain x)
  pf : Shortest M.pf (fun x _ => K.pf x)

def absTest (m : Steps) (e s : Nat) (x y : Word) : Bool :=
  match current m x [] s, current m y [] s with
  | some a, some b => decide (a ≤ b + e)
  | _, _ => false

def trial (M : Machines) : Trial
  | .rel, e, s, x, y =>
    match current M.rel x y s with
    | some a => decide (a ≤ e)
    | none => false
  | .plain, e, s, x, y => absTest M.plain e s x y
  | .pf, e, s, x, y => absTest M.pf e s x y

theorem absTest_correct {m : Steps} {H : Word → Nat}
    (h : Shortest m (fun x _ => H x)) (e : Nat) (x y : Word) :
    eventually (fun s => absTest m e s x y = true ↔ H x - H y ≤ e) := by
  obtain ⟨S, hs⟩ := current_correct h x []
  obtain ⟨T, ht⟩ := current_correct h y []
  refine ⟨max S T, fun s st => ?_⟩
  simp [absTest, hs s (by omega), ht s (by omega)]
  omega

theorem trial_converges {M K} (h : Lengths M K) : Converges K (trial M) := by
  intro r e x y
  cases r with
  | rel =>
    obtain ⟨S, hs⟩ := current_correct h.relative x y
    exact ⟨S, fun s st => by simp [trial, gap, hs s st]⟩
  | plain => exact absTest_correct h.plain e x y
  | pf => exact absTest_correct h.pf e x y

def frame (k : Nat) : Option Nat :=
  (List.range (k+1)).find? (fun t => decide (t*t ≤ k ∧ k < (t+1)*(t+1)))

def serial (X : Stream) (k : Nat) : Option Nat :=
  match frame k with
  | none => none
  | some s => if X s (k - s*s) then some (k - s*s) else none

theorem frame_hit {t a : Nat} (ha : a ≤ t) : frame (t*t+a) = some t := by
  have le : t ≤ t*t := Nat.le_mul_self _
  have lt : t*t+a < (t+1)*(t+1) := by simp [Nat.mul_add, Nat.add_mul]; omega
  cases h : frame (t*t+a) with
  | none =>
    have none := List.find?_eq_none.mp h
    have fail := none t (List.mem_range.mpr (by omega))
    simp [lt] at fail
  | some s =>
    unfold frame at h
    have hs := List.find?_some h
    simp only [decide_eq_true_eq] at hs
    have : s = t := by
      by_cases st : s < t
      · have : (s+1)*(s+1) ≤ t*t := Nat.mul_le_mul st st; omega
      by_cases ts : t < s
      · have : (t+1)*(t+1) ≤ s*s := Nat.mul_le_mul ts ts; omega
      omega
    rw [this]

theorem serial_hit {X : Stream} {t a} (ha : a ≤ t) (h : X t a = true) :
    serial X (t*t+a) = some a := by
  simp [serial, frame_hit ha, h]

theorem serial_sound {X : Stream} {k a} (h : serial X k = some a) :
    ∃ s, X s a = true := by
  unfold serial at h
  cases f : frame k with
  | none => simp [f] at h
  | some s =>
    simp only [f] at h
    split at h
    · exact ⟨s, (Option.some.inj h) ▸ (by assumption)⟩
    · contradiction

/-- Serialize any effective increasing approximation by scanning stage t
on [0,t] during clock ticks [t²,t²+t]. Idle ticks and repeats are allowed. -/
theorem serial_correct {X x} (h : Approx X x) : limits (reported (serial X)) x := by
  have one : ∀ a, eventually (fun s => reported (serial X) s a = x a) := by
    intro a
    obtain ⟨T, hT⟩ := h.lim (a+1)
    let t := max T a
    refine ⟨t*t+a+1, fun s hs => ?_⟩
    apply Bool.eq_iff_iff.mpr
    simp only [reported, List.any_eq_true, List.mem_range, beq_iff_eq]
    constructor
    · rintro ⟨k, _, hk⟩
      obtain ⟨j, hj⟩ := serial_sound hk
      have eq := pre_eq.mp (hT (max j T) (by omega)) a (by omega)
      exact eq.symm.trans (h.mono j (max j T) (by omega) a hj)
    · intro xa
      have ha := pre_eq.mp (hT t (by omega)) a (by omega)
      exact ⟨t*t+a, by omega, serial_hit (by omega) (ha.trans xa)⟩
  intro n
  obtain ⟨S, hS⟩ := eventual_below one n
  exact ⟨S, fun t ht => pre_eq.mpr (hS t ht)⟩

/-- Effectivity hypotheses for the actual stage algorithms; they do not
assert their correctness, limits, or even monotonicity. -/
structure Closure (K : Costs) (M : Machines) (eff : Stream → Prop)
    (σ : Balance.Strategy) : Prop where
  input : ∀ X, eff X → eff (reported (serial X))
  output : ∀ X, eff X → eff (played σ (serial X) Balance.Letter.D)
  admission : ∀ r U V, eff U → eff V → eff (admitted (trial M) r U V)
  search : ∀ r U V, eff U → eff V → ∀ i, WaitBound K eff (marks (trial M) r U V i)

theorem simulation {K M eff σ} (h : Closure K M eff σ) :
    Simulation eff (fun e => ∃ X, eff X ∧ e = serial X) σ where
  serialize := by
    rintro x ⟨X, eX, hx⟩
    exact ⟨serial X, ⟨X, eX, rfl⟩, serial_correct hx⟩
  inputStream := by
    rintro e ⟨X, eX, rfl⟩
    exact h.input X eX
  outputStream := by
    rintro e ⟨X, eX, rfl⟩
    exact h.output X eX

theorem priorityCoding {K M eff σ} (h : Closure K M eff σ) (m : Lengths M K) :
    PriorityCoding K eff (trial M) :=
  ⟨trial_converges m, h.admission, h.search⟩

def Compression (K : Costs) (x y : SetBits) :=
  ∃ c, ∀ n, K.cond (pre x n) (pre y (n/2)) ≤ c ∧ K.cond (pre y (n/2)) (pre x n) ≤ c

theorem oneBound {K x y} (h : Same K (full x) (half y)) : Compression K x y := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  exact ⟨max a b, fun n => ⟨Nat.le_trans (ha n) (Nat.le_max_left _ _),
    Nat.le_trans (hb n) (Nat.le_max_right _ _)⟩⟩

/-- A–C conditional on the allocator estimate and effective coding of the
algorithms into the given machines. The input and all stage tests are
explicit. Quantification over competing upper bounds in Join is unrestricted. -/
theorem mainResults {K M eff} (f : Balance.Alloc) (ok : Balance.AllocatorOK Balance.J f)
    (m : Lengths M K) (h : Coding K eff) (l : LagCoding K eff)
    (c : Closure K M eff (Balance.strategy Balance.J f)) :
    (∀ x, CE eff x → ∃ y, CE eff y ∧ Compression K x y) ∧
    (∀ x y, CE eff x → CE eff y → ∃ w, CE eff w ∧ ∀ r, Join K r x y w) ∧
    (∀ r x y, CE eff x → CE eff y → LtDeg K r x y →
      ∃ z, CE eff z ∧ LtDeg K r x z ∧ LtDeg K r z y) := by
  obtain ⟨A, B, C⟩ := consequences_of_allocator h l (priorityCoding c m) f ok (simulation c)
  refine ⟨?_, B, C⟩
  intro x hx
  obtain ⟨y, cy, xy⟩ := A x hx
  exact ⟨y, cy, oneBound xy⟩

#print axioms serial_correct
#print axioms trial_converges
#print axioms mainResults

end Balance_Game.Degrees
