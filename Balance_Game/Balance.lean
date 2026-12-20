import Std

/-!
Projected-run balance, §§3 and 7.1 of the combined paper. All histories and
words are stored newest first. The winning condition is unchanged by this
convention: a consecutive block of equal letters is its own reverse.

The public theorem `Balance_Game.Balance.balance_of_allocator` is conditional on a
clipped allocator. This file does not assume determinacy or a theorem about
infinite branches. Safety is required at *every* finite prefix, including
immediately after the input. An inconsistent history yields a pass.
-/

namespace Balance_Game.Balance

inductive Letter where
  | A
  | D
  deriving DecidableEq, Repr

open Letter

abbrev Event := Letter × Nat
abbrev Round := Nat × Option Nat
abbrev Strategy := List Round → Nat → Option Nat

/-- Passes are not letters. A site chosen by both players produces two letters. -/
def emit (r : Option Nat) (es : List Event) : List Event :=
  match r with
  | none => es
  | some d => (D,d) :: es

def events : List Round → List Event
  | [] => []
  | (a,r) :: t => emit r ((A,a) :: events t)

def project (y : Nat) : List Event → List Letter
  | [] => []
  | (c,a) :: t => if a ≤ y then c :: project y t else project y t

def run (c : Letter) : List Letter → Nat
  | [] => 0
  | b :: w => if b = c then run c w + 1 else 0

/-- A bound on all runs, not just on the currently active one. -/
def Bounded (j : Nat) (w : List Letter) : Prop :=
  ∀ pre rest, w = pre ++ rest → run A rest ≤ j ∧ run D rest ≤ 1

def Safe (j : Nat) (es : List Event) : Prop :=
  ∀ y, Bounded j (project y es)

theorem run_replicate (c : Letter) (n : Nat) (v : List Letter) :
    run c (List.replicate n c ++ v) = run c v + n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, run, ih, Nat.add_assoc]

/-- No move interval of the projection consists of too many equal letters. -/
theorem Bounded.excludes {j : Nat} {w : List Letter} (hw : Bounded j w)
    (p v : List Letter) (n : Nat) :
    (j < n → w ≠ p ++ (List.replicate n A ++ v)) ∧
    (1 < n → w ≠ p ++ (List.replicate n D ++ v)) := by
  constructor
  · intro hn eq
    have h := (hw _ _ eq).1
    rw [run_replicate] at h
    omega
  · intro hn eq
    have h := (hw _ _ eq).2
    rw [run_replicate] at h
    omega

theorem Bounded.cons {j : Nat} {w : List Letter} (hw : Bounded j w)
    {c : Letter} (ha : run A (c :: w) ≤ j) (hd : run D (c :: w) ≤ 1) :
    Bounded j (c :: w) := by
  intro pre rest eq
  cases pre with
  | nil => simp at eq; rw [← eq]; exact ⟨ha, hd⟩
  | cons b pre => exact hw pre rest (List.cons.inj eq).2

def Legal (es : List Event) : Option Nat → Prop
  | none => True
  | some d => d % 2 = 0 ∧ (D,d) ∉ es

/-- Only inputs are required to be fresh. In particular, this inductive
predicate never presupposes legality or safety of the strategy's replies. -/
inductive Follows (s : Strategy) : List Round → Prop
  | start : Follows s []
  | step {rs a} : Follows s rs → (A,a) ∉ events rs →
      Follows s ((a,s rs a) :: rs)

/-- Every legal input after every consistent finite history has a legal reply.
Both half-rounds must respect the bounds j for A and 1 for D. -/
def Wins (j : Nat) (s : Strategy) : Prop :=
  ∀ rs, Follows s rs → Safe j (events rs) ∧
    ∀ a, (A,a) ∉ events rs →
      Safe j ((A,a) :: events rs) ∧ Legal (events rs) (s rs a) ∧
      Safe j (events ((a,s rs a) :: rs))

/-! ### Clipped interval allocation

The request cut is recorded for the allocator but erased for the game. A
release at a covers every y ≥ a. At a payment d, the entire list at each
cut y ≥ d is cleared, implementing clipping of *all* intervals at d.
Neither visibility nor spending depends on the other player's freshness.
-/

inductive Op where
  | release (a : Nat)
  | pay (x d : Nat)
  deriving DecidableEq, Repr

open Op

abbrev Alloc := List Op → Nat → Nat

def erase : List Op → List Event
  | [] => []
  | release a :: t => (A,a) :: erase t
  | pay _ d :: t => (D,d) :: erase t

def starts : List Op → List Nat
  | [] => []
  | release a :: t => a :: starts t
  | pay _ _ :: t => starts t

def covers (y : Nat) : List Op → List Nat
  | [] => []
  | release a :: t => if a ≤ y then a :: covers y t else covers y t
  | pay _ d :: t => if d ≤ y then [] else covers y t

def depth (h : List Op) (y : Nat) : Nat := (covers y h).length

/-- All finite prefixes produced by f on arbitrary requests, including
successive requests with no releases. A batch is encoded one site at a time. -/
inductive AllocPlay (j : Nat) (f : Alloc) : List Op → Prop
  | empty : AllocPlay j f []
  | rel {h a} : AllocPlay j f h → (A,a) ∉ erase h → AllocPlay j f (release a :: h)
  | spend {h x} : AllocPlay j f h → j ≤ depth h x → AllocPlay j f (pay x (f h x) :: h)

/-- Only the following consequences of the (j,2,1) allocation theorem are
needed: d legal, d ≤ x, and a covering start ≤ d. The allocator of §6,
which pays in [p₂,pⱼ], satisfies a stronger location constraint. -/
def AllocatorOK (j : Nat) (f : Alloc) : Prop :=
  ∀ h, AllocPlay j f h → ∀ x, j ≤ depth h x →
    Legal (erase h) (some (f h x)) ∧ f h x ≤ x ∧
      ∃ b, b ∈ covers x h ∧ b ≤ f h x

theorem depth_eq_run (h : List Op) (y : Nat) :
    depth h y = run A (project y (erase h)) := by
  unfold depth
  induction h with
  | nil => rfl
  | cons op h ih =>
    cases op with
    | release b =>
      by_cases hb : b ≤ y <;> simp [covers, erase, project, hb, run, ih]
    | pay x d =>
      by_cases hd : d ≤ y <;> simp [covers, erase, project, hd, run, ih]

theorem covered_start {h : List Op} {x b : Nat} (hb : b ∈ covers x h) :
    b ∈ starts h ∧ b ≤ x := by
  induction h with
  | nil => simp [covers] at hb
  | cons op h ih =>
    cases op with
    | release a =>
      by_cases ha : a ≤ x
      · simp [covers, ha] at hb
        rcases hb with rfl | hb
        · exact ⟨by simp [starts], ha⟩
        · exact ⟨by simp [starts, (ih hb).1], (ih hb).2⟩
      · simp [covers, ha] at hb
        exact ⟨by simp [starts, (ih hb).1], (ih hb).2⟩
    | pay c d =>
      by_cases hd : d ≤ x
      · simp [covers, hd] at hb
      · exact ih (by simpa [covers, hd] using hb)

theorem covered_between {h : List Op} {b y x : Nat} (hb : b ∈ covers x h)
    (by' : b ≤ y) (yx : y ≤ x) : b ∈ covers y h := by
  induction h with
  | nil => simp [covers] at hb
  | cons op h ih =>
    cases op with
    | release a =>
      by_cases ha : a ≤ x
      · simp [covers, ha] at hb
        rcases hb with rfl | hb
        · simp [covers, by']
        · by_cases h' : a ≤ y <;> simp [covers, h', ih hb]
      · have h' : ¬ a ≤ y := by omega
        simp [covers, ha] at hb
        simpa [covers, h'] using ih hb
    | pay c d =>
      by_cases hd : d ≤ x
      · simp [covers, hd] at hb
      · have h' : ¬ d ≤ y := by omega
        simp [covers, hd] at hb
        simpa [covers, h'] using ih hb

theorem depth_lower {h : List Op} {x y : Nat} (yx : y ≤ x)
    (small : ∀ b, b ∈ covers x h → b ≤ y) : depth h x ≤ depth h y := by
  unfold depth
  induction h with
  | nil => exact Nat.le_refl _
  | cons op h ih =>
    cases op with
    | release a =>
      by_cases ha : a ≤ x
      · simp [covers, ha] at small
        simpa [covers, ha, small.1] using ih small.2
      · have h' : ¬ a ≤ y := by omega
        simp [covers, ha] at small
        simpa [covers, ha, h'] using ih small
    | pay c d =>
      by_cases hd : d ≤ x
      · simp [covers, hd]
      · have h' : ¬ d ≤ y := by omega
        simp [covers, hd] at small
        simpa [covers, hd, h'] using ih small

/-! ### Effective search over the release list, not over the infinite board. -/

def candidates (j : Nat) (h : List Op) : List Nat :=
  (starts h).filter fun x => decide (j ≤ depth h x)

def cut? (j : Nat) (h : List Op) : Option Nat := (candidates j h).min?

theorem candidate_iff {j x : Nat} {h : List Op} :
    x ∈ candidates j h ↔ x ∈ starts h ∧ j ≤ depth h x := by
  simp [candidates]

theorem threshold_witness {j x : Nat} {h : List Op} (pos : 0 < j)
    (high : j ≤ depth h x) : ∃ y, y ∈ candidates j h ∧ y ≤ x := by
  cases hm : (covers x h).max? with
  | none =>
    have he := List.max?_eq_none_iff.mp hm
    simp [depth, he] at high
    omega
  | some y =>
    obtain ⟨hy, large⟩ := List.max?_eq_some_iff.mp hm
    obtain ⟨hs, le⟩ := covered_start hy
    exact ⟨y, candidate_iff.mpr ⟨hs, Nat.le_trans high (depth_lower le large)⟩, le⟩

theorem pass_iff {j : Nat} {h : List Op} (pos : 0 < j) :
    cut? j h = none ↔ ∀ x, depth h x < j := by
  constructor
  · intro eq x
    have he : candidates j h = [] := List.min?_eq_none_iff.mp eq
    apply Nat.lt_of_not_ge
    intro high
    obtain ⟨y,hy,_⟩ := threshold_witness pos high
    simp [he] at hy
  · intro low
    cases eq : cut? j h with
    | none => rfl
    | some x =>
      have hx := (candidate_iff.mp (List.min?_mem eq)).2
      exact False.elim (Nat.not_le.mpr (low x) hx)

theorem cut_spec {j x : Nat} {h : List Op} (pos : 0 < j)
    (eq : cut? j h = some x) :
    j ≤ depth h x ∧ ∀ z, j ≤ depth h z → x ≤ z := by
  obtain ⟨hx, least⟩ := List.min?_eq_some_iff.mp eq
  refine ⟨(candidate_iff.mp hx).2, ?_⟩
  intro z high
  obtain ⟨y, hy, yz⟩ := threshold_witness pos high
  exact Nat.le_trans (least y hy) yz

/-! ### The deterministic transducer and the round invariant. -/

def turn (j : Nat) (f : Alloc) (h : List Op) (a : Nat) : Option Nat × List Op :=
  let u := release a :: h
  match cut? j u with
  | none => (none, u)
  | some x => let d := f u x; (some d, pay x d :: u)

structure Inv (j : Nat) (f : Alloc) (h : List Op) : Prop where
  reached : AllocPlay j f h
  safe : Safe j (erase h)
  slack : ∀ y, depth h y < j

theorem initial {j : Nat} (pos : 0 < j) (f : Alloc) : Inv j f [] where
  reached := .empty
  safe := by
    intro y p v e
    simp [erase, project] at e
    simp [e.2, run]
  slack := by intro y; exact pos

theorem safe_input {j : Nat} {f : Alloc} {h : List Op} (inv : Inv j f h)
    (a : Nat) : Safe j ((A,a) :: erase h) := by
  intro y
  have good := inv.safe y
  have bound := inv.slack y
  rw [depth_eq_run] at bound
  by_cases ha : a ≤ y
  · rw [project, if_pos ha]
    apply good.cons
    · simp [run]; omega
    · simp [run]
  · simpa [project, ha] using good

theorem reaches_iff {j : Nat} {f : Alloc} {h : List Op} (inv : Inv j f h)
    {a x : Nat} (high : j ≤ depth (release a :: h) x) :
    a ≤ x ∧ depth (release a :: h) x = j := by
  have sl := inv.slack x
  by_cases ha : a ≤ x
  · have inc : depth (release a :: h) x = depth h x + 1 := by
      simp [depth, covers, ha]
    exact ⟨ha, by omega⟩
  · have same : depth (release a :: h) x = depth h x := by
      simp [depth, covers, ha]
    omega

/-- At every cut seeing the new payment, the last visible letter was A.
For cuts through x, use a witness interval. Beyond x, use the new input. -/
theorem positive_before_pay {j : Nat} {f : Alloc} {h : List Op} (inv : Inv j f h)
    {a x d : Nat} (high : j ≤ depth (release a :: h) x)
    (wit : ∃ b, b ∈ covers x (release a :: h) ∧ b ≤ d)
    {y : Nat} (dy : d ≤ y) : 0 < depth (release a :: h) y := by
  by_cases yx : y ≤ x
  · obtain ⟨b,hb,bd⟩ := wit
    have mem := covered_between hb (Nat.le_trans bd dy) yx
    exact List.length_pos_of_mem mem
  · have ax := (reaches_iff inv high).1
    have ay : a ≤ y := by omega
    simp [depth, covers, ay]

theorem opposite_zero {w : List Letter} (pos : 0 < run A w) : run D w = 0 := by
  cases w with
  | nil => rfl
  | cons c w => cases c <;> simp [run] at pos ⊢

theorem after_pay {j : Nat} (pos : 0 < j) {f : Alloc} {h : List Op}
    (inv : Inv j f h) {a x d : Nat} (fresh : (A,a) ∉ erase h)
    (choice : cut? j (release a :: h) = some x)
    (hd : d = f (release a :: h) x) (dx : d ≤ x)
    (wit : ∃ b, b ∈ covers x (release a :: h) ∧ b ≤ d) :
    Inv j f (pay x d :: release a :: h) := by
  obtain ⟨high,least⟩ := cut_spec pos choice
  constructor
  · rw [hd]
    exact .spend (.rel inv.reached fresh) high
  · intro y
    have good : Bounded j (project y (erase (release a :: h))) := safe_input inv a y
    rw [erase, project]
    by_cases dy : d ≤ y
    · rw [if_pos dy]
      have ap := positive_before_pay inv high wit dy
      rw [depth_eq_run] at ap
      apply good.cons
      · simp [run]
      · simp [run, opposite_zero ap]
    · rw [if_neg dy]
      exact good
  · intro y
    by_cases dy : d ≤ y
    · simpa [depth, covers, dy] using pos
    · have low : depth (release a :: h) y < j := by
        apply Nat.lt_of_not_ge
        intro bad
        exact dy (Nat.le_trans dx (least y bad))
      simpa [depth, covers, dy] using low

theorem turn_correct {j : Nat} (pos : 0 < j) {f : Alloc} (ok : AllocatorOK j f)
    {h : List Op} (inv : Inv j f h) {a : Nat} (fresh : (A,a) ∉ erase h) :
    Legal (erase h) (turn j f h a).1 ∧
    erase (turn j f h a).2 = emit (turn j f h a).1 ((A,a) :: erase h) ∧
    Inv j f (turn j f h a).2 := by
  have rel := AllocPlay.rel inv.reached fresh
  cases eq : cut? j (release a :: h) with
  | none =>
    simp only [turn, eq]
    exact ⟨True.intro, rfl, ⟨rel, safe_input inv a, (pass_iff pos).mp eq⟩⟩
  | some x =>
    obtain ⟨legal,dx,wit⟩ := ok _ rel x (cut_spec pos eq).1
    simp only [turn, eq]
    refine ⟨?_, rfl, after_pay pos inv fresh eq rfl dx wit⟩
    simpa [erase, Legal] using legal

/-! ### Replaying a supplied finite history -/

/-- Inconsistent or repeated inputs invalidate a replay. We check input
freshness before consulting the allocator. -/
def replay (j : Nat) (f : Alloc) : List Round → Option (List Op)
  | [] => some []
  | (a,r) :: t =>
    match replay j f t with
    | none => none
    | some h =>
      if (A,a) ∈ erase h then none
      else if r = (turn j f h a).1 then some (turn j f h a).2 else none

def strategy (j : Nat) (f : Alloc) (rs : List Round) (a : Nat) : Option Nat :=
  match replay j f rs with
  | none => none
  | some h => if (A,a) ∈ erase h then none else (turn j f h a).1

theorem replay_step {j a : Nat} {f : Alloc} {rs : List Round} {h : List Op}
    (eq : replay j f rs = some h) (fresh : (A,a) ∉ erase h) :
    strategy j f rs a = (turn j f h a).1 ∧
    replay j f ((a,strategy j f rs a) :: rs) = some (turn j f h a).2 := by
  simp [strategy, replay, eq, fresh]

theorem replay_invariant {j : Nat} (pos : 0 < j) {f : Alloc} (ok : AllocatorOK j f)
    {rs : List Round} (plays : Follows (strategy j f) rs) :
    ∃ h, replay j f rs = some h ∧ erase h = events rs ∧ Inv j f h := by
  induction plays with
  | start => exact ⟨[], rfl, rfl, initial pos f⟩
  | @step rs a _ fresh ih =>
    obtain ⟨h,eq,ev,inv⟩ := ih
    rw [← ev] at fresh
    obtain ⟨ans,next⟩ := replay_step eq fresh
    obtain ⟨_,hist,good⟩ := turn_correct pos ok inv fresh
    exact ⟨_, next, by rw [hist, ev, events, ans], good⟩

/-- Successful replay characterizes consistency. In particular a malformed
round cannot cause a later call to the allocator on an inconsistent prefix. -/
theorem replay_sound {j : Nat} {f : Alloc} {rs : List Round} {h : List Op}
    (eq : replay j f rs = some h) :
    Follows (strategy j f) rs ∧ erase h = events rs := by
  induction rs generalizing h with
  | nil =>
    simp [replay] at eq
    exact ⟨.start, by rw [eq]; rfl⟩
  | cons r rs ih =>
    rcases r with ⟨a,d⟩
    cases er : replay j f rs with
    | none => simp [replay, er] at eq
    | some k =>
      obtain ⟨prev,ev⟩ := ih er
      by_cases ha : (A,a) ∈ erase k
      · simp [replay, er, ha] at eq
      · have ans := (replay_step er ha).1
        simp [replay, er, ha] at eq
        rcases eq with ⟨hd,rfl⟩
        constructor
        · rw [hd, ← ans]
          exact .step prev (by rw [← ev]; exact ha)
        · rw [events, hd, ← ev]
          cases e : cut? j (release a :: k) <;> simp [turn, e, emit, erase]

theorem pass_on_inconsistent {j : Nat} {f : Alloc} {rs : List Round}
    (bad : ¬ Follows (strategy j f) rs) (a : Nat) : strategy j f rs a = none := by
  cases er : replay j f rs with
  | none => simp [strategy, er]
  | some h => exact False.elim (bad (replay_sound er).1)

theorem pass_on_repeat {j : Nat} {f : Alloc} {rs : List Round} {a : Nat}
    (repeatInput : (A,a) ∈ events rs) : strategy j f rs a = none := by
  cases er : replay j f rs with
  | none => simp [strategy, er]
  | some h => simp [strategy, er, (replay_sound er).2, repeatInput]

theorem wins_of_allocator {j : Nat} (pos : 0 < j) {f : Alloc} (ok : AllocatorOK j f) :
    Wins j (strategy j f) := by
  intro rs plays
  obtain ⟨h,eq,ev,inv⟩ := replay_invariant pos ok plays
  refine ⟨by rw [← ev]; exact inv.safe, ?_⟩
  intro a fresh
  rw [← ev] at fresh
  obtain ⟨legal,hist,good⟩ := turn_correct pos ok inv fresh
  have ans := (replay_step eq fresh).1
  rw [events, ← ev, ans]
  exact ⟨safe_input inv a, legal, by rw [← hist]; exact good.safe⟩

def J : Nat := 2^305 + 2^152 + 1

set_option exponentiation.threshold 512 in
theorem J_pos : 0 < J := by decide

/-- Theorem D reduced to the infinite clipped allocation estimate. The
strategy is explicit and total in Lean as a function of the allocator.
The allocator is supplied by Balance_Game.Defense and compiled by Balance_Game.Executable. -/
theorem balance_of_allocator (f : Alloc) (ok : AllocatorOK J f) :
    Wins J (strategy J f) :=
  wins_of_allocator J_pos ok

#print axioms balance_of_allocator
#print axioms pass_on_inconsistent
#print axioms Bounded.excludes

end Balance_Game.Balance
