import Std

/-!
The combinatorial core of §§7.2–8.  Bits have indices 0,1,...; a prefix of
length n uses exactly the indices below n.  No complexity machine is postulated.
The final results are implications, parameterized by the coding and effective
enumeration hypotheses stated below.
-/
namespace Balance_Game.Degrees

abbrev SetBits := Nat → Bool
abbrev Stream := Nat → SetBits
abbrev Word := List Bool
abbrev Family := Nat → Word
def pre (X : SetBits) (n : Nat) : Word := (List.range n).map X
def full (X : SetBits) : Family := pre X
def half (X : SetBits) : Family := fun n => pre X (n / 2)
def supBits (X Y : SetBits) : SetBits := fun a => X a || Y a
def cup (U V : Stream) : Stream := fun s => supBits (U s) (V s)
def bottom : SetBits := fun _ => false
def agrees (X Y : SetBits) (n : Nat) := ∀ a, a < n → X a = Y a

theorem pre_eq {X Y : SetBits} {n : Nat} : pre X n = pre Y n ↔ agrees X Y n := by
  constructor
  · intro h a ha
    have i := congrArg (fun w : Word => w[a]?) h
    simpa [pre, List.getElem?_range, ha] using i
  · intro h
    exact List.map_congr_left (fun a ha => h a (List.mem_range.mp ha))

def eventually (P : Nat → Prop) : Prop := ∃ S, ∀ s, S ≤ s → P s
def inc (X : Stream) : Prop :=
  ∀ s t, s ≤ t → ∀ a, X s a = true → X t a = true
def limits (X : Stream) (x : SetBits) : Prop :=
  ∀ n, eventually (fun s => pre (X s) n = pre x n)

theorem eventual_below {P : Nat → Nat → Prop} (h : ∀ a, eventually (P a)) (n : Nat) :
    eventually (fun s => ∀ a, a < n → P a s) := by
  induction n with
  | zero => exact ⟨0, by intros; omega⟩
  | succ n ih =>
    obtain ⟨S, hS⟩ := ih
    obtain ⟨T, hT⟩ := h n
    refine ⟨max S T, fun s hs a ha => ?_⟩
    by_cases e : a = n
    · subst a; exact hT s (by omega)
    · exact hS s (by omega) a (by omega)

theorem leastNat {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  classical
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases ex : ∃ m, m < n ∧ P m
    · obtain ⟨m, hm, hpm⟩ := ex
      exact ih m hm hpm
    · exact ⟨n, hn, fun m hpm => Nat.le_of_not_gt fun hmn => ex ⟨m, hmn, hpm⟩⟩

/-- Length of the initial segment of successful tests, capped at b. -/
def runLen (T : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if runLen T n = n ∧ T n then n+1 else runLen T n

theorem runCap (T : Nat → Bool) (b : Nat) : runLen T b ≤ b := by
  induction b with
  | zero => exact Nat.le_refl 0
  | succ b ih => rw [runLen]; split <;> omega

theorem runIff (T : Nat → Bool) (n b : Nat) :
    n ≤ runLen T b ↔ n ≤ b ∧ ∀ a, a < n → T a = true := by
  induction b generalizing n with
  | zero =>
    rw [runLen]
    exact ⟨fun h => ⟨h, by intros; omega⟩, fun h => h.1⟩
  | succ b ih =>
    have hi := runCap T b
    rw [runLen]
    split
    · rename_i h
      have success := ((ih b).mp (Nat.le_of_eq h.1.symm)).2
      constructor
      · intro le
        refine ⟨le, fun a ha => ?_⟩
        by_cases he : a = b
        · subst a; exact h.2
        · exact success a (by omega)
      · exact fun h => h.1
    · rename_i h
      rw [ih n]
      constructor
      · exact fun ht => ⟨by omega, ht.2⟩
      · rintro ⟨hl, ht⟩
        refine ⟨?_, ht⟩
        apply Nat.le_of_not_gt
        intro hnb
        have eq : runLen T b = b := by
          apply Nat.le_antisymm hi
          exact (ih b).mpr ⟨Nat.le_refl _, fun a ha => ht a (by omega)⟩
        exact h ⟨eq, ht b (by omega)⟩

def Unbounded (R : Nat → Nat) : Prop := ∀ n, ∃ s, n ≤ R s
def Rising (R : Nat → Nat) : Prop := ∀ s t, s ≤ t → R s ≤ R t

/-- R s is the record *before* stage s. Thus the admission decision at the
transition s ↦ s+1 may use R (s+1), calculated from completed data at s. -/
def Record (e : Nat) (T : Nat → Nat → Bool) (R : Nat → Nat) : Prop :=
  R 0 = 0 ∧ ∀ s, R (s+1) = max (R s) (if e ≤ s then runLen (T s) s else 0)

theorem Record.rising {e T R} (h : Record e T R) : Rising R := by
  intro s t le
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [h.2]; omega

theorem Record.bounded {e T R} (h : Record e T R) (s : Nat) : R s ≤ s := by
  induction s with
  | zero => simp [h.1]
  | succ s ih =>
    have := runCap (T s) s
    rw [h.2 s]
    split <;> omega

/-- Lemma 8.5. Only pointwise convergence is needed, with no effective modulus. -/
theorem Record.unbounded_iff {e T R} (h : Record e T R) {P : Nat → Prop}
    (conv : ∀ n, eventually (fun s => T s n = true ↔ P n)) :
    Unbounded R ↔ ∀ n, P n := by
  constructor
  · intro un n
    obtain ⟨S, hS⟩ := conv n
    apply Classical.byContradiction
    intro hn
    have small : ∀ s, R s ≤ max n S := by
      intro s
      induction s with
      | zero => simp [h.1]
      | succ s ih =>
        by_cases hs : s < S
        · have := h.bounded (s+1); omega
        have cut : runLen (T s) s ≤ n := by
          apply Nat.le_of_not_gt
          intro hbig
          have success := ((runIff (T s) (n+1) s).mp hbig).2 n (by omega)
          exact hn ((hS s (by omega)).mp success)
        rw [h.2 s]
        split <;> omega
    obtain ⟨s, hs⟩ := un (max n S + 1)
    have := small s
    omega
  · intro hP n
    obtain ⟨S, hS⟩ := eventual_below conv n
    let s := max e (max S n)
    have he : e ≤ s := by omega
    have hl : n ≤ runLen (T s) s :=
      (runIff _ _ _).mpr ⟨by omega, fun a ha => (hS s (by omega) a ha).mpr (hP a)⟩
    refine ⟨s+1, ?_⟩
    rw [h.2 s, if_pos he]
    omega

/-- The test index 2e is positive, 2e+1 negative. -/
def positive (i : Nat) : Bool := decide (i % 2 = 0)

def choose (s : Nat) (L : Nat → Nat) (a : Nat) : Bool :=
  (List.range (2*(s+1))).any fun i =>
    positive i && decide (a < L i) &&
    (List.range i).all (fun j => decide (L j ≤ a))

theorem choose_first {s i a : Nat} {L : Nat → Nat} (live : i / 2 ≤ s)
    (hi : a < L i) (first : ∀ j, j < i → L j ≤ a) : choose s L a = positive i := by
  apply Bool.eq_iff_iff.mpr
  simp only [choose, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨j, _, ⟨hj, hj'⟩, earlier⟩
    have he : i = j := by
      by_cases h : i < j
      · have := earlier i h; omega
      by_cases h' : j < i
      · have := first j h'; omega
      omega
    exact he.symm ▸ hj
  · exact fun hp => ⟨i, by omega, ⟨hp, hi⟩, first⟩

theorem firstUnbounded {L : Nat → Nat → Nat} (ex : ∃ i, Unbounded (L i)) :
    ∃ i M, Unbounded (L i) ∧ ∀ j, j < i → ∀ s, L j s ≤ M := by
  obtain ⟨i, hi, hfirst⟩ := leastNat ex
  have aux : ∀ k, k ≤ i → ∃ M, ∀ j, j < k → ∀ s, L j s ≤ M := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨0, by intros; omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨M, hM⟩ := ih (by omega)
      have hb : ∃ b, ∀ s, L k s ≤ b := by
        apply Classical.byContradiction
        intro bad
        have un : Unbounded (L k) := by
          intro b
          apply Classical.byContradiction
          intro no
          exact bad ⟨b, fun s => Nat.le_of_not_ge (fun hge => no ⟨s, hge⟩)⟩
        have := hfirst k un
        omega
      obtain ⟨b, hb⟩ := hb
      refine ⟨max M b, fun j hj s => ?_⟩
      by_cases he : j = k
      · subst j; have := hb s; omega
      · have := hM j (by omega) s; omega
  obtain ⟨M, hM⟩ := aux i (Nat.le_refl _)
  exact ⟨i, M, hi, hM⟩

inductive Order where | rel | plain | pf
  deriving DecidableEq

/-- Candidate plain conditional, plain and prefix-free complexity functions.
No assertion about a particular universal machine is built in. -/
structure Costs where
  cond : Word → Word → Nat
  plain : Word → Nat
  pf : Word → Nat

def gap (K : Costs) (r : Order) (x y : Word) : Nat :=
  match r with
  | .rel => K.cond x y
  | .plain => K.plain x - K.plain y
  | .pf => K.pf x - K.pf y

def Below (K : Costs) (r : Order) (X Y : Family) :=
  ∃ c, ∀ n, gap K r (X n) (Y n) ≤ c

def LtDeg (K : Costs) (r : Order) (X Y : SetBits) :=
  Below K r (full X) (full Y) ∧ ¬Below K r (full Y) (full X)

/-- Ordinary finite-list composition and postprocessing overhead.
For fixed e one hardcodes a decoder of size at most e; d is independent
of every data string. This does not assume constant-overhead pairing of
two variable-length plain programs. -/
structure Postprocess (K : Costs) : Prop where
  idBound : ∃ c, ∀ w, K.cond w w ≤ c
  post : ∀ e, ∃ d, ∀ x y z, K.cond x y ≤ e →
    ∀ r, gap K r x z ≤ gap K r y z + d

variable {K : Costs} {r : Order} {X Y Z : Family}

theorem Below.trans (h : Postprocess K) (xy : Below K r X Y) (yz : Below K r Y Z) :
    Below K r X Z := by
  obtain ⟨a, ha⟩ := xy
  obtain ⟨b, hb⟩ := yz
  cases r with
  | rel =>
    obtain ⟨d, hd⟩ := h.post a
    exact ⟨b+d, fun n => Nat.le_trans (hd _ _ _ (ha n) .rel) (Nat.add_le_add_right (hb n) d)⟩
  | plain =>
    refine ⟨a+b, fun n => ?_⟩
    have u := ha n; have v := hb n; simp only [gap] at *; omega
  | pf =>
    refine ⟨a+b, fun n => ?_⟩
    have u := ha n; have v := hb n; simp only [gap] at *; omega

theorem Below.lift (h : Postprocess K) (xy : Below K .rel X Y) (r : Order) :
    Below K r X Y := by
  obtain ⟨a, ha⟩ := xy
  obtain ⟨d, hd⟩ := h.post a
  obtain ⟨b, hb⟩ := h.idBound
  refine ⟨b+d, fun n => ?_⟩
  apply Nat.le_trans (hd _ _ _ (ha n) r)
  apply Nat.add_le_add_right
  cases r with
  | rel => exact hb _
  | plain => simp [gap]
  | pf => simp [gap]

/-- Increasing approximation to x, empty at stage 0. -/
structure Approx (U : Stream) (x : SetBits) : Prop where
  zero : U 0 = bottom
  mono : inc U
  lim : limits U x

theorem Approx.frozen {U x} (h : Approx U x) {s n : Nat} (hs : pre (U s) n = pre x n)
    (t : Nat) (ht : s ≤ t) : pre (U t) n = pre x n := by
  obtain ⟨S, hS⟩ := h.lim n
  apply pre_eq.mpr
  intro a ha
  have u := pre_eq.mp hs a ha
  have v := pre_eq.mp (hS (max S t) (by omega)) a ha
  have p := h.mono s t ht a
  have q := h.mono t (max S t) (by omega) a
  exact Bool.eq_iff_iff.mpr ⟨fun ht => v.symm.trans (q ht), fun hx => p (u.trans hx)⟩

theorem Approx.union {U V x y} (h : Approx U x) (g : Approx V y) :
    Approx (cup U V) (supBits x y) := by
  constructor
  · simp only [cup, h.zero, g.zero]; rfl
  · intro s t hst a
    simp only [cup, supBits, Bool.or_eq_true]
    exact Or.imp (h.mono s t hst a) (g.mono s t hst a)
  · intro n
    obtain ⟨s, hs⟩ := h.lim n
    obtain ⟨t, ht⟩ := g.lim n
    refine ⟨max s t, fun u hu => pre_eq.mpr ?_⟩
    intro a ha
    simp [cup, supBits, pre_eq.mp (hs u (by omega)) a ha, pre_eq.mp (ht u (by omega)) a ha]

def CE (eff : Stream → Prop) (x : SetBits) := ∃ U, eff U ∧ Approx U x

def First (P : Nat → Prop) (s : Nat) := P s ∧ ∀ t, P t → s ≤ t

/-- A generic partial decoder searches for the first matching prefix,
subject to an optional stage cutoff S and a computable gate G. -/
def hit (Y : Stream) (G : Nat → Nat) (S n : Nat) (w : Word) (s : Nat) :=
  S ≤ s ∧ n ≤ G s ∧ pre (Y s) n = w

def WaitBound (K : Costs) (eff : Stream → Prop) (G : Nat → Nat) :=
  ∀ X Y, eff X → eff Y → ∀ S, ∃ c, ∀ s n w, First (hit Y G S n w) s →
    K.cond (pre (X s) n) w ≤ c

/-- No guard: n ≤ G(s) is replaced by True, so simultaneous last
stabilization is tested from stage zero. -/
def MatchBound (K : Costs) (eff : Stream → Prop) :=
  ∀ X Y, eff X → eff Y → ∃ c, ∀ s n w,
    First (fun t => pre (Y t) n = w) s → K.cond (pre (X s) n) w ≤ c

abbrev Trial := Order → Nat → Nat → Word → Word → Bool
def Converges (K : Costs) (T : Trial) :=
  ∀ r e u v, eventually (fun s => T r e s u v = true ↔ gap K r u v ≤ e)

def checked (T : Trial) (r : Order) (U V : Stream) (s : Nat) (d : SetBits)
    (i n : Nat) : Bool :=
  let f := supBits (U s) d
  if positive i then T r (i/2) s (pre f n) (pre (U s) n)
  else T r (i/2) s (pre (V s) n) (pre f n)

structure Stage where
  D : SetBits
  L : Nat → Nat

/-- The stage-s tests see completed data only. Multiple simultaneous arrivals
can use the same record array, so no thinning of the given enumeration is
required. The two functions in a Stage are queried only at finite arguments. -/
def build (T : Trial) (r : Order) (U V : Stream) : Nat → Stage
  | 0 => ⟨bottom, fun _ => 0⟩
  | s+1 =>
    let p := build T r U V s
    let L := fun i => max (p.L i)
      (if i/2 ≤ s then runLen (checked T r U V s p.D i) s else 0)
    ⟨fun a => if V s a then p.D a else V (s+1) a && choose s L a, L⟩

def admitted (T : Trial) (r : Order) (U V : Stream) : Stream :=
  fun s => (build T r U V s).D

def marks (T : Trial) (r : Order) (U V : Stream) (i s : Nat) :=
  (build T r U V s).L i

variable {T : Trial} {U V : Stream} {u v : SetBits}

theorem marks_record (T r U V i) :
    Record (i / 2) (fun s => checked T r U V s (admitted T r U V s) i)
      (marks T r U V i) := by
  exact ⟨rfl, fun _ => rfl⟩

theorem earlierZero {i s} (h : s ≤ i/2) : marks T r U V i s = 0 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [(marks_record _ _ _ _ _).2 s, ih (by omega), if_neg (by omega)]
    rfl

theorem admitStep (s a : Nat) :
    admitted T r U V (s+1) a =
    (if V s a then admitted T r U V s a
     else V (s+1) a && choose s (fun i => marks T r U V i (s+1)) a) := by
  rfl

theorem admitted_sub (s a : Nat) (hv : inc V) :
    admitted T r U V s a = true → V s a = true := by
  cases s with
  | zero => simp [admitted, build, bottom]
  | succ s =>
    rw [admitStep]
    split
    · exact fun _ => hv s (s+1) (by omega) a (by assumption)
    · exact fun h => (Bool.and_eq_true _ _ |>.mp h).1

theorem admitted_inc (hv : inc V) : inc (admitted T r U V) := by
  intro s t st a hh
  induction st with
  | refl => exact hh
  | step _ ih => rw [admitStep, if_pos (admitted_sub _ _ hv ih)]; exact ih

/-- An arrival once handled has a permanent decision. -/
theorem noChange (hv : inc V) {s t a : Nat} (st : s ≤ t) (he : V s a = V t a) :
    admitted T r U V s a = admitted T r U V t a := by
  by_cases h : V s a = true
  · clear he
    induction st with
    | refl => rfl
    | step st ih => rw [admitStep, if_pos (hv _ _ st a h)]; exact ih
  · apply Bool.eq_iff_iff.mpr
    exact ⟨fun x => False.elim (h (admitted_sub _ _ hv x)),
      fun y => False.elim (h (he.trans (admitted_sub _ _ hv y)))⟩

theorem existsLimit {X : Stream} (h : inc X) : ∃ x, limits X x := by
  classical
  let x := fun a => decide (∃ s, X s a = true)
  have one : ∀ a, eventually (fun s => X s a = x a) := by
    intro a
    by_cases e : ∃ s, X s a = true
    · have eq : x a = true := decide_eq_true e
      obtain ⟨s, hs⟩ := e
      exact ⟨s, fun t st => (h s t st a hs).trans eq.symm⟩
    · exact ⟨0, fun s _ => by simp [x, e, Bool.eq_false_iff.mpr (fun j => e ⟨s,j⟩)]⟩
  refine ⟨x, fun n => ?_⟩
  obtain ⟨s, hs⟩ := eventual_below one n
  exact ⟨s, fun t st => pre_eq.mpr (hs t st)⟩

def finalTest (K : Costs) (r : Order) (u v d : SetBits) (i n : Nat) : Prop :=
  if positive i then gap K r (pre (supBits u d) n) (pre u n) ≤ i / 2
  else gap K r (pre v n) (pre (supBits u d) n) ≤ i / 2

theorem marks_iff (ht : Converges K T) (hu : Approx U u) (hv : Approx V v)
    {d} (hd : Approx (admitted T r U V) d) (i : Nat) :
    Unbounded (marks T r U V i) ↔ ∀ n, finalTest K r u v d i n := by
  apply (marks_record T r U V i).unbounded_iff
  intro n
  obtain ⟨s, hs⟩ := hu.lim n
  obtain ⟨t, ht'⟩ := hv.lim n
  obtain ⟨w, hw⟩ := (hu.union hd).lim n
  obtain ⟨a, ha⟩ := ht r (i/2) (pre (supBits u d) n) (pre u n)
  obtain ⟨b, hb⟩ := ht r (i/2) (pre v n) (pre (supBits u d) n)
  refine ⟨max s (max t (max w (max a b))), fun z hz => ?_⟩
  have H := hw z (by omega)
  simp only [cup] at H
  simp only [checked, finalTest, H, hs z (by omega), ht' z (by omega)]
  split
  · exact ha z (by omega)
  · exact hb z (by omega)

/-- After a first unbounded record reaches n, it decides every future
arrival in [M,n). The parameters i and M are needed only in this proof. -/
theorem firstControls {i M s n a : Nat}
    (small : ∀ j, j < i → ∀ t, marks T r U V j t ≤ M)
    (up : n ≤ marks T r U V i s) (lo : M ≤ a) (hi : a < n)
    (t : Nat) (st : s ≤ t) :
    choose t (fun j => marks T r U V j (t+1)) a = positive i := by
  have grows := (marks_record T r U V i).rising s (t+1) (by omega)
  have big : a < marks T r U V i (t+1) := by omega
  have live : i/2 ≤ t := by
    apply Nat.le_of_not_gt
    intro h
    have z : marks T r U V i (t+1) = 0 := earlierZero h
    omega
  exact choose_first (L := fun j => marks T r U V j (t+1))
    live big (fun j hj => Nat.le_trans (small j hj (t+1)) lo)

theorem onArrival (hV : inc V) {i M s n a : Nat}
    (small : ∀ j, j < i → ∀ t, marks T r U V j t ≤ M)
    (up : n ≤ marks T r U V i s) (lo : M ≤ a) (hi : a < n)
    (t : Nat) (st : s ≤ t) (h : V s a = false) :
    admitted T r U V t a = (V t a && positive i) := by
  induction st with
  | refl =>
    rw [h, Bool.false_and]
    exact Bool.eq_false_iff.mpr (fun e => Bool.noConfusion ((admitted_sub _ _ hV e).symm.trans h))
  | @step t st ih =>
    rw [admitStep, firstControls small up lo hi t st]
    split
    · rename_i e
      rw [ih, e, hV t (t+1) (by omega) a e]
    · rfl

variable {eff : Stream → Prop}

theorem byWaiting {X Y : Stream} {x y : SetBits} {G : Nat → Nat}
    (w : WaitBound K eff G) (rise : Rising G) (un : Unbounded G)
    (hx : eff X) (hy : eff Y) (ly : limits Y y) (S : Nat)
    (ok : ∀ n s, S ≤ s → n ≤ G s → pre (Y s) n = pre y n → pre (X s) n = pre x n) :
    Below K .rel (full x) (full y) := by
  obtain ⟨c, hc⟩ := w X Y hx hy S
  refine ⟨c, fun n => ?_⟩
  obtain ⟨t, ht⟩ := un n
  obtain ⟨s, hs⟩ := ly n
  have good : ∃ j, hit Y G S n (pre y n) j := by
    let j := max S (max t s)
    exact ⟨j, by omega, Nat.le_trans ht (rise t j (by omega)), hs j (by omega)⟩
  obtain ⟨j, hj, hfirst⟩ := leastNat good
  have b := hc j n (pre y n) ⟨hj, hfirst⟩
  rw [ok n j hj.1 hj.2.1 hj.2.2] at b
  exact b

theorem firstDecision {i M : Nat}
    (hv : Approx V v) {d} (hd : Approx (admitted T r U V) d)
    (small : ∀ j, j < i → ∀ t, marks T r U V j t ≤ M)
    (un : Unbounded (marks T r U V i))
    (w : WaitBound K eff (marks T r U V i))
    (eV : eff V) (eD : eff (admitted T r U V)) (eU : eff U) (hu : Approx U u)
    (eF : eff (cup U (admitted T r U V))) :
    (positive i = true → Below K .rel (full v) (full d)) ∧
    (positive i = false → Below K .rel (full (supBits u d)) (full u)) := by
  have rise := (marks_record T r U V i).rising
  constructor
  · intro hp
    obtain ⟨S, hS⟩ := hv.lim M
    apply byWaiting w rise un eV eD hd.lim S
    intro n s hs up matched
    apply pre_eq.mpr
    intro a ha
    by_cases smallA : a < M
    · exact pre_eq.mp (hS _ hs) a smallA
    obtain ⟨t, ht⟩ := hv.lim n
    have futura := pre_eq.mp (ht (max t s) (by omega)) a ha
    by_cases hvs : V s a = true
    · exact hvs.trans ((hv.mono _ _ (Nat.le_max_right t s) a hvs).symm.trans futura)
    have h0 := Bool.eq_false_iff.mpr hvs
    have late := onArrival hv.mono small up (by omega) ha (max t s) (by omega) h0
    have hds := pre_eq.mp matched a ha
    have hdt := pre_eq.mp (hd.frozen matched (max t s) (by omega)) a ha
    rw [hp, Bool.and_true] at late
    apply h0.trans
    apply Eq.symm
    apply Bool.eq_false_iff.mpr
    intro hvf
    exact hvs (admitted_sub _ _ hv.mono (hds.trans (hdt.symm.trans
      (late.trans (futura.trans hvf)))))
  · intro hn
    obtain ⟨S, hS⟩ := hd.lim M
    apply byWaiting w rise un eF eU hu.lim S
    intro n s hs up matched
    apply pre_eq.mpr
    intro a ha
    have finalD : admitted T r U V s a = d a := by
      by_cases smallA : a < M
      · exact pre_eq.mp (hS _ hs) a smallA
      obtain ⟨t, ht⟩ := hd.lim n
      have future := pre_eq.mp (ht (max t s) (by omega)) a ha
      refine Eq.trans ?_ future
      by_cases hvs : V s a = true
      · exact noChange hv.mono (Nat.le_max_right _ _)
          (hvs.trans (hv.mono s (max t s) (by omega) a hvs).symm)
      have h0 := Bool.eq_false_iff.mpr hvs
      rw [onArrival hv.mono small up (by omega) ha (max t s) (by omega) h0, hn,
        Bool.and_false]
      exact Bool.eq_false_iff.mpr (fun e => hvs (admitted_sub _ _ hv.mono e))
    simp [cup, supBits, finalD, pre_eq.mp matched a ha]

def column (p : Bool) (X : SetBits) := ∀ a, positive a ≠ p → X a = false
def pad (p : Bool) (X : SetBits) : SetBits :=
  fun a => if positive a = p then X (a/2) else false
def strip (X : SetBits) : SetBits := fun a => X (2*a)

def mask (p : Bool) (w : Word) : Word :=
  (List.range w.length).map (fun i => if positive i = p then w[i]?.getD false else false)
def unpack (p : Bool) (w : Word) : Word :=
  (List.range (w.length / 2)).map fun i => w[2*i + (if p then 0 else 1)]?.getD false
def pack (p odd extra : Bool) (w : Word) : Word :=
  (List.range (2*w.length + (if odd then 1 else 0))).map fun a =>
    if positive a = p then w[a/2]?.getD extra else false

theorem word_read (x : SetBits) (a n : Nat) :
    (pre x n)[a]? = if a < n then some (x a) else none := by
  by_cases h : a < n <;> simp [pre, h]

theorem word_length (x : SetBits) (n : Nat) : (pre x n).length = n := by simp [pre]

theorem mask_left {x y : SetBits} (hx : column true x) (hy : column false y) (n : Nat) :
    mask true (pre (supBits x y) n) = pre x n := by
  unfold mask
  rw [word_length]
  apply List.map_congr_left
  intro a ha
  rw [word_read, if_pos (List.mem_range.mp ha)]
  by_cases he : positive a = true
  · simp [supBits, he, hy a (by simp [he])]
  · simp [he, hx a he]

theorem mask_right {x y : SetBits} (hx : column true x) (hy : column false y) (n : Nat) :
    mask false (pre (supBits x y) n) = pre y n := by
  unfold mask
  rw [word_length]
  apply List.map_congr_left
  intro a ha
  rw [word_read, if_pos (List.mem_range.mp ha)]
  by_cases he : positive a = false
  · simp [supBits, he, hx a (by simp [he])]
  · simp [he, hy a he]

theorem pack_correct (p : Bool) (x : SetBits) (n : Nat) :
    pack p (decide (n % 2 = 1)) (x (n/2)) (pre x (n / 2)) = pre (pad p x) n := by
  unfold pack
  rw [word_length]
  have len : 2 * (n / 2) + (if decide (n % 2 = 1) then 1 else 0) = n := by
    simp; split <;> omega
  rw [len]
  apply List.map_congr_left
  intro a ha
  have ha' := List.mem_range.mp ha
  rw [word_read]
  unfold pad
  split
  · split
    · rfl
    · rw [show a / 2 = n / 2 by omega]; rfl
  · rfl

theorem unpack_correct (p : Bool) (x : SetBits) (n : Nat) :
    unpack p (pre (pad p x) n) = pre x (n/2) := by
  unfold unpack
  rw [word_length]
  apply List.map_congr_left
  intro a ha
  have ha' := List.mem_range.mp ha
  cases p
  · have eq : positive (2*a+1) = false := by simp [positive]
    have le : 2*a+1 < n := by omega
    have ha2 : (2*a+1)/2 = a := by omega
    simp [word_read, le, pad, eq, ha2]
  · have eq : positive (2*a) = true := by simp [positive]
    have le : 2*a < n := by omega
    have ha2 : 2*a/2 = a := by omega
    simp [word_read, le, pad, eq, ha2]

structure Coding (K : Costs) (eff : Stream → Prop) : Prop extends Postprocess K where
  matched : MatchBound K eff
  cupEff : ∀ X Y, eff X → eff Y → eff (cup X Y)
  maskCost : ∃ c, ∀ p w, K.cond (mask p w) w ≤ c
  unpackCost : ∃ c, ∀ p w, K.cond (unpack p w) w ≤ c
  packCost : ∃ c, ∀ p r b w, K.cond (pack p r b w) w ≤ c
  padded : ∀ p X, eff X → eff (fun s => pad p (X s))
  stripped : ∀ X, eff X → eff (fun s => strip (X s))

def Join (K : Costs) (r : Order) (x y z : SetBits) :=
  Below K r (full x) (full z) ∧ Below K r (full y) (full z) ∧
  ∀ w, Below K r (full x) (full w) → Below K r (full y) (full w) → Below K r (full z) (full w)

theorem cupPre {X Y : Stream} {x y : SetBits} {s n : Nat}
    (hx : pre (X s) n = pre x n) (hy : pre (Y s) n = pre y n) :
    pre (cup X Y s) n = pre (supBits x y) n := by
  apply pre_eq.mpr
  intro a ha
  simp [cup, supBits, pre_eq.mp hx a ha, pre_eq.mp hy a ha]

theorem lastFlag (h : Coding K eff) (cu : CE eff u) (cv : CE eff v) :
    ∃ c, ∀ n, K.cond (pre (supBits u v) n) (pre u n) ≤ c ∨
               K.cond (pre (supBits u v) n) (pre v n) ≤ c := by
  obtain ⟨X, ex, hx⟩ := cu
  obtain ⟨Y, ey, hy⟩ := cv
  have ef := h.cupEff X Y ex ey
  obtain ⟨a, ha⟩ := h.matched (cup X Y) X ef ex
  obtain ⟨b, hb⟩ := h.matched (cup X Y) Y ef ey
  refine ⟨max a b, fun n => ?_⟩
  obtain ⟨S, hS⟩ := hx.lim n
  obtain ⟨T, hT⟩ := hy.lim n
  obtain ⟨s, hs, fs⟩ := leastNat (P := fun t => pre (X t) n = pre u n)
    ⟨S, hS S (Nat.le_refl _)⟩
  obtain ⟨t, ht, ft⟩ := leastNat (P := fun t => pre (Y t) n = pre v n)
    ⟨T, hT T (Nat.le_refl _)⟩
  by_cases le : t ≤ s
  · have cost := ha s n _ ⟨hs, fs⟩
    rw [cupPre hs (hy.frozen ht s le)] at cost
    exact Or.inl (Nat.le_trans cost (Nat.le_max_left _ _))
  · have cost := hb t n _ ⟨ht, ft⟩
    rw [cupPre (hx.frozen hs t (by omega)) ht] at cost
    exact Or.inr (Nat.le_trans cost (Nat.le_max_right _ _))

theorem columnJoin (h : Coding K eff) (cu : CE eff u) (cv : CE eff v)
    (eu : column true u) (ov : column false v) (r : Order) :
    Join K r u v (supBits u v) := by
  obtain ⟨b, hb⟩ := h.maskCost
  have hu : Below K .rel (full u) (full (supBits u v)) := by
    refine ⟨b, fun n => ?_⟩
    have e := hb true (pre (supBits u v) n)
    rw [mask_left eu ov] at e
    exact e
  have hv : Below K .rel (full v) (full (supBits u v)) := by
    refine ⟨b, fun n => ?_⟩
    have e := hb false (pre (supBits u v) n)
    rw [mask_right eu ov] at e
    exact e
  refine ⟨hu.lift h.toPostprocess r, hv.lift h.toPostprocess r, ?_⟩
  rintro w ⟨a, ha⟩ ⟨d, hd⟩
  obtain ⟨k, hk⟩ := lastFlag h cu cv
  obtain ⟨m, hm⟩ := h.post k
  refine ⟨max a d + m, fun n => ?_⟩
  rcases hk n with left | right
  · exact Nat.le_trans (hm _ _ _ left r)
      (Nat.add_le_add_right (Nat.le_trans (ha n) (Nat.le_max_left _ _)) m)
  · exact Nat.le_trans (hm _ _ _ right r)
      (Nat.add_le_add_right (Nat.le_trans (hd n) (Nat.le_max_right _ _)) m)

def Same (K : Costs) (X Y : Family) :=
  Below K .rel X Y ∧ Below K .rel Y X

theorem Same.trans (h : Postprocess K) (xy : Same K X Y) (yz : Same K Y Z) :
    Same K X Z :=
  ⟨xy.1.trans h yz.1, yz.2.trans h xy.2⟩

theorem padCost (h : Coding K eff) (p : Bool) (x : SetBits) :
    Same K (half x) (full (pad p x)) := by
  obtain ⟨a, ha⟩ := h.unpackCost
  obtain ⟨b, hb⟩ := h.packCost
  constructor
  · refine ⟨a, fun n => ?_⟩
    have he := ha p (pre (pad p x) n)
    rw [unpack_correct] at he
    exact he
  · refine ⟨b, fun n => ?_⟩
    have he := hb p (decide (n%2=1)) (x (n/2)) (pre x (n/2))
    rw [pack_correct] at he
    exact he

theorem padCE (h : Coding K eff) (p : Bool) (cu : CE eff u) :
    CE eff (pad p u) := by
  obtain ⟨X, ex, hx⟩ := cu
  refine ⟨_, h.padded p X ex, ?_, ?_, ?_⟩
  · funext a; simp [pad, hx.zero, bottom]
  · intro s t st a
    simp only [pad]
    split
    · exact hx.mono s t st _
    · exact id
  · intro n
    obtain ⟨S, hS⟩ := hx.lim n
    refine ⟨S, fun t ht => pre_eq.mpr ?_⟩
    intro a ha
    simp [pad, pre_eq.mp (hS t ht) (a/2) (by omega)]

theorem cupCE (h : Coding K eff) (cu : CE eff u) (cv : CE eff v) :
    CE eff (supBits u v) := by
  obtain ⟨X, ex, hx⟩ := cu
  obtain ⟨Y, ey, hy⟩ := cv
  exact ⟨_, h.cupEff _ _ ex ey, hx.union hy⟩

def Universal (K : Costs) (eff : Stream → Prop) :=
  ∀ x, CE eff x → ∃ y, CE eff y ∧ Same K (full x) (half y)

theorem representatives (h : Coding K eff) (cc : Universal K eff)
    (cu : CE eff u) (p : Bool) :
    ∃ x, CE eff x ∧ column p x ∧ Same K (full u) (full x) := by
  obtain ⟨y, ey, hy⟩ := cc u cu
  exact ⟨pad p y, padCE h p ey, fun a ha => if_neg ha,
    hy.trans h.toPostprocess (padCost h p y)⟩

/-- Theorem B as a consequence of universal compression and coding. -/
theorem simultaneousJoins (h : Coding K eff) (cc : Universal K eff)
    (cu : CE eff u) (cv : CE eff v) :
    ∃ w, CE eff w ∧ ∀ r, Join K r u v w := by
  obtain ⟨x, cx, ex, hx⟩ := representatives h cc cu true
  obtain ⟨y, cy, oy, hy⟩ := representatives h cc cv false
  refine ⟨supBits x y, cupCE h cx cy, fun r => ?_⟩
  obtain ⟨u1,v1,l⟩ := columnJoin h cx cy ex oy r
  have P := h.toPostprocess
  exact ⟨(hx.1.lift P r).trans P u1, (hy.1.lift P r).trans P v1, fun z uz vz =>
    l z ((hx.2.lift P r).trans P uz) ((hy.2.lift P r).trans P vz)⟩

theorem admittedBelow (h : Coding K eff)
    (eV : eff V) (eD : eff (admitted T r U V)) (hv : Approx V v)
    {d} (hd : Approx (admitted T r U V) d) :
    Below K .rel (full d) (full v) := by
  obtain ⟨c, hc⟩ := h.matched _ _ eD eV
  refine ⟨c, fun n => ?_⟩
  obtain ⟨s, hs⟩ := hv.lim n
  obtain ⟨t, ht, ft⟩ := leastNat (P := fun t => pre (V t) n = pre v n)
    ⟨s, hs s (Nat.le_refl _)⟩
  obtain ⟨w, hw⟩ := hd.lim n
  have decided : pre (admitted T r U V t) n = pre d n := by
    apply pre_eq.mpr
    intro a ha
    have hvt := hv.frozen ht (max t w) (by omega)
    have same := pre_eq.mp (ht.trans hvt.symm) a ha
    exact (noChange hv.mono (Nat.le_max_left t w) same).trans
      (pre_eq.mp (hw (max t w) (by omega)) a ha)
  have b := hc t n _ ⟨ht, ft⟩
  rw [decided] at b
  exact b

theorem admittedOdd (hv : Approx V v) (ov : column false v)
    {d} (hd : Approx (admitted T r U V) d) : column false d := by
  intro a ha
  obtain ⟨s, hs⟩ := hv.lim (a+1)
  obtain ⟨t, ht⟩ := hd.lim (a+1)
  have vd := pre_eq.mp (hs (max s t) (by omega)) a (by omega)
  have dd := pre_eq.mp (ht (max s t) (by omega)) a (by omega)
  exact Bool.eq_false_iff.mpr fun h => Bool.noConfusion
    ((admitted_sub _ _ hv.mono (dd.trans h)).symm.trans (vd.trans (ov _ ha)))

structure PriorityCoding (K : Costs) (eff : Stream → Prop) (T : Trial) : Prop where
  converges : Converges K T
  -- Closure under the explicit bounded recursion above.
  effective : ∀ r U V, eff U → eff V → eff (admitted T r U V)
  -- First-match simulation with the computed stage record as gate.
  waits : ∀ r U V, eff U → eff V → ∀ i, WaitBound K eff (marks T r U V i)

theorem densityColumns (h : Coding K eff) (q : PriorityCoding K eff T)
    (cu : CE eff u) (cv : CE eff v) (eu : column true u) (ov : column false v)
    (lt : LtDeg K r u v) :
    ∃ f, CE eff f ∧ LtDeg K r u f ∧ LtDeg K r f v := by
  obtain ⟨U, eU, hu⟩ := cu
  obtain ⟨V, eV, hv⟩ := cv
  have eD := q.effective r U V eU eV
  have eF := h.cupEff _ _ eU eD
  have incD : inc (admitted T r U V) := admitted_inc hv.mono
  obtain ⟨d, ld⟩ := existsLimit incD
  have hd : Approx (admitted T r U V) d := ⟨rfl, incD, ld⟩
  have od := admittedOdd hv ov hd
  have dv := admittedBelow h eV eD hv hd
  have P := h.toPostprocess
  obtain ⟨uf, df, least⟩ := columnJoin h ⟨U,eU,hu⟩ ⟨_,eD,hd⟩ eu od r
  have fv := least v lt.1 (dv.lift P r)
  have bounded : ¬ ∃ i, Unbounded (marks T r U V i) := by
    intro ex
    obtain ⟨i, M, un, small⟩ := firstUnbounded ex
    have passes := (marks_iff q.converges hu hv hd i).mp un
    obtain ⟨pos, neg⟩ := firstDecision hv hd small un
      (q.waits r U V eU eV i) eV eD eU hu eF
    apply lt.2
    cases tag : positive i with
    | true =>
      have fu : Below K r (full (supBits u d)) (full u) :=
        ⟨i/2, fun n => by simpa only [finalTest, tag, if_true, full] using passes n⟩
      exact (((pos tag).lift P r).trans P df).trans P fu
    | false =>
      have vf : Below K r (full v) (full (supBits u d)) :=
        ⟨i/2, fun n => by simpa [finalTest, tag, full] using passes n⟩
      exact vf.trans P ((neg tag).lift P r)
  refine ⟨supBits u d, ⟨_,eF,hu.union hd⟩, ⟨uf,?_⟩, ⟨fv,?_⟩⟩
  · rintro ⟨e, he⟩
    apply bounded
    refine ⟨2*e, (marks_iff q.converges hu hv hd _).mpr ?_⟩
    intro n
    have div : 2*e/2 = e := by omega
    simpa [finalTest, positive, div, full] using he n
  · rintro ⟨e, he⟩
    apply bounded
    refine ⟨2*e+1, (marks_iff q.converges hu hv hd _).mpr ?_⟩
    intro n
    have div : (2*e+1)/2 = e := by omega
    simpa [finalTest, positive, div, full] using he n

/-- Theorem C. The interpolant may depend on the chosen order. -/
theorem density (h : Coding K eff) (q : PriorityCoding K eff T)
    (cc : Universal K eff) (cu : CE eff u) (cv : CE eff v) (lt : LtDeg K r u v) :
    ∃ f, CE eff f ∧ LtDeg K r u f ∧ LtDeg K r f v := by
  obtain ⟨x, cx, ex, hx⟩ := representatives h cc cu true
  obtain ⟨y, cy, oy, hy⟩ := representatives h cc cv false
  have P := h.toPostprocess
  have ux := hx.1.lift P r
  have xu := hx.2.lift P r
  have vy := hy.1.lift P r
  have yv := hy.2.lift P r
  have lt' : LtDeg K r x y :=
    ⟨(xu.trans P lt.1).trans P vy, fun yx => lt.2 ((vy.trans P yx).trans P xu)⟩
  obtain ⟨f, cf, xf, fy⟩ := densityColumns h q cx cy ex oy lt'
  exact ⟨f, cf, ⟨ux.trans P xf.1, fun fu => xf.2 (fu.trans P ux)⟩,
    ⟨fy.1.trans P yv, fun vf => fy.2 (yv.trans P vf)⟩⟩

/-! ## First-match decoders for synchronized enumerations (§7.2) -/

/-- Number of completed stages on which the prefix changes. In a play
with at most one new element per stream per round this counts additions. -/
def changes (X : Stream) (n : Nat) : Nat → Nat
  | 0 => 0
  | s+1 => changes X n s + if pre (X s) n = pre (X (s+1)) n then 0 else 1

theorem changes_inc (X : Stream) (n : Nat) : Rising (changes X n) := by
  intro s t h
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [changes]; omega

theorem eq_changes {X : Stream} {n s t : Nat} (st : s ≤ t)
    (same : changes X n s = changes X n t) : pre (X s) n = pre (X t) n := by
  induction st with
  | refl => rfl
  | @step t st ih =>
    have := changes_inc X n s t st
    rw [changes] at same
    split at same
    · exact (ih (by omega)).trans (by assumption)
    · omega

def Delay (X Y : Stream) (k : Nat) :=
  ∀ n s t, s ≤ t → pre (Y s) n = pre (Y t) n →
    changes X n t ≤ changes X n s + k

/-- Ordinary bounded-parameter machine overhead: simulate until the
first match in Y and then wait for j additional changes of X. -/
def LagCoding (K : Costs) (eff : Stream → Prop) :=
  ∀ X Y, eff X → eff Y → ∀ k, ∃ c, ∀ n w s j t, j ≤ k →
    First (fun u => pre (Y u) n = w) s →
    First (fun u => s ≤ u ∧ changes X n u = changes X n s + j) t →
    K.cond (pre (X t) n) w ≤ c

theorem delayReduction (l : LagCoding K eff) (eU : eff U) (eV : eff V)
    (hu : Approx U u) (hv : Approx V v) {k} (bound : Delay U V k) :
    Below K .rel (full u) (full v) := by
  obtain ⟨c, hc⟩ := l U V eU eV k
  refine ⟨c, fun n => ?_⟩
  obtain ⟨S, hS⟩ := hv.lim n
  obtain ⟨s, hs, first⟩ := leastNat (P := fun s => pre (V s) n = pre v n)
    ⟨S, hS _ (Nat.le_refl _)⟩
  obtain ⟨A, hA⟩ := hu.lim n
  let t := max A s
  have st : s ≤ t := Nat.le_max_right _ _
  have ft : pre (U t) n = pre u n := hA t (Nat.le_max_left _ _)
  have same : pre (V s) n = pre (V t) n := hs.trans (hv.frozen hs t st).symm
  let j := changes U n t - changes U n s
  have le := bound n s t st same
  have jle : j ≤ k := by omega
  have monot := changes_inc U n s t st
  have hitT : changes U n t = changes U n s + j := by omega
  obtain ⟨a, ⟨sa, ca⟩, minA⟩ := leastNat
    (P := fun a => s ≤ a ∧ changes U n a = changes U n s + j) ⟨t, st, hitT⟩
  have atMost := minA t ⟨st, hitT⟩
  have eq := eq_changes atMost (ca.trans hitT.symm)
  have cost := hc n _ s j a jle ⟨hs, first⟩ ⟨⟨sa, ca⟩, minA⟩
  rw [eq, ft] at cost
  exact cost

theorem stripCE (h : Coding K eff) (cu : CE eff u) : CE eff (strip u) := by
  obtain ⟨X, ex, hx⟩ := cu
  refine ⟨_, h.stripped X ex, ?_, ?_, ?_⟩
  · funext a; simp [strip, hx.zero, bottom]
  · exact fun s t st a => hx.mono s t st _
  · intro n
    obtain ⟨S, hS⟩ := hx.lim (2*n)
    refine ⟨S, fun t ht => pre_eq.mpr ?_⟩
    intro a ha
    exact pre_eq.mp (hS t ht) (2*a) (by omega)

theorem stripPad {x : SetBits} (hx : column true x) : pad true (strip x) = x := by
  funext a
  unfold pad strip
  by_cases ha : positive a = true
  · rw [if_pos ha]
    simp only [positive, decide_eq_true_eq] at ha
    rw [show 2*(a/2)=a by omega]
  · rw [if_neg ha, hx a ha]

/-- A single effective response stream is chosen before any prefix length.
The delay hypotheses refer to every interval of completed stages. -/
def Synchronizes (eff : Stream → Prop) (k : Nat) :=
  ∀ x, CE eff x → ∃ X Y y, eff X ∧ eff Y ∧ Approx X x ∧ Approx Y y ∧
    column true y ∧ Delay X Y k ∧ Delay Y X 1

/-- Theorem A, conditional on an effective synchronizer and machine overhead.
The extra parity bit at odd lengths is handled by pack_correct. -/
theorem compression (h : Coding K eff) (l : LagCoding K eff)
    {k : Nat} (sync : Synchronizes eff k) : Universal K eff := by
  intro x ex
  obtain ⟨X, Y, y, eX, eY, hx, hy, even, dx, dy⟩ := sync x ex
  have xy : Same K (full x) (full y) :=
    ⟨delayReduction l eX eY hx hy dx, delayReduction l eY eX hy hx dy⟩
  have yb := padCost h true (strip y)
  rw [stripPad even] at yb
  exact ⟨strip y, stripCE h ⟨Y,eY,hy⟩, xy.trans h.toPostprocess ⟨yb.2,yb.1⟩⟩

theorem allThree (h : Coding K eff) (l : LagCoding K eff) (q : PriorityCoding K eff T)
    {k : Nat} (sync : Synchronizes eff k) :
    Universal K eff ∧
    (∀ x y, CE eff x → CE eff y → ∃ w, CE eff w ∧ ∀ r, Join K r x y w) ∧
    (∀ r x y, CE eff x → CE eff y → LtDeg K r x y →
      ∃ f, CE eff f ∧ LtDeg K r x f ∧ LtDeg K r f y) := by
  have A := compression h l sync
  exact ⟨A, fun _ _ => simultaneousJoins h A, fun _ _ _ => density h q A⟩

end Balance_Game.Degrees
