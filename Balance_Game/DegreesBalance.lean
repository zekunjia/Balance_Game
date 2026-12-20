import Balance_Game.Degrees
import Balance_Game.Balance

/-!
Link the concrete projected-run winning condition to the finite-prefix
machine interface in Degrees. Repeated inputs and idle stages are suppressed;
a strategy pass is distinct from an idle input stage.
-/
namespace Balance_Game.Degrees
open Balance_Game.Balance Balance_Game.Balance.Letter

abbrev Schedule := Nat → Option Nat

def history (σ : Strategy) (e : Schedule) : Nat → List Round
  | 0 => []
  | s+1 =>
    let h := history σ e s
    match e s with
    | none => h
    | some a => if (A,a) ∈ events h then h else (a, σ h a) :: h

def trace (σ : Strategy) (e : Schedule) (s : Nat) := events (history σ e s)
def sites (c : Letter) (es : List Event) : SetBits := fun a => decide ((c,a) ∈ es)
def played (σ : Strategy) (e : Schedule) (c : Letter) : Stream :=
  fun s => sites c (trace σ e s)

def reported (e : Schedule) (s : Nat) : SetBits :=
  fun a => (List.range s).any fun t => e t == some a

variable {σ : Strategy} {e : Schedule} {k : Nat}

theorem history_follows (σ : Strategy) (e : Schedule) (s : Nat) :
    Follows σ (history σ e s) := by
  induction s with
  | zero => exact .start
  | succ s ih =>
    rw [history]
    cases e s
    · exact ih
    · dsimp
      split
      · exact ih
      · exact .step ih (by assumption)

theorem inputs_eq (σ : Strategy) (e : Schedule) : played σ e A = reported e := by
  funext s a
  induction s with
  | zero => simp [played, sites, trace, history, events, reported]
  | succ s ih =>
    have entered : reported e (s+1) a = (reported e s a || (e s == some a)) := by
      simp [reported, List.range_succ]
    rw [entered, ← ih]
    unfold played sites trace
    rw [history]
    cases eq : e s with
    | none => simp
    | some b =>
      by_cases hb : (A,b) ∈ events (history σ e s)
      · by_cases ba : b = a
        · subst b; simp [hb]
        · simp [hb, ba]
      · apply Bool.eq_iff_iff.mpr
        cases ans : σ (history σ e s) b <;>
          simp [hb, events, ans, emit, or_comm, @eq_comm Nat a b]

/-- A completed stage extends the old history by a (possibly empty)
initial list of fresh events. Only events from D must be even. -/
theorem trace_step (hw : Wins k σ) (e : Schedule) (s : Nat) :
    ∃ es, trace σ e (s+1) = es ++ trace σ e s ∧
      (∀ x, x ∈ es → x ∉ trace σ e s) ∧
      (∀ a, (D,a) ∈ es → a % 2 = 0) := by
  unfold trace
  rw [history]
  cases h : e s with
  | none => exact ⟨[],rfl, by simp, by simp⟩
  | some b =>
    by_cases hb : (A,b) ∈ events (history σ e s)
    · simp only [hb, if_true]
      exact ⟨[],rfl,by simp,by simp⟩
    · simp only [hb, if_false, events]
      have legal := ((hw _ (history_follows σ e s)).2 b hb).2.1
      cases ans : σ (history σ e s) b with
      | none => exact ⟨[(A,b)], rfl, by simpa using hb, by simp⟩
      | some d =>
        rw [ans] at legal
        refine ⟨[(D,d),(A,b)], rfl, ?_, ?_⟩
        · intro x hx
          simp at hx
          rcases hx with rfl | rfl
          · exact legal.2
          · exact hb
        · intro a ha
          simp at ha
          subst a
          exact legal.1

theorem played_inc (hw : Wins k σ) (e : Schedule) (c : Letter) :
    inc (played σ e c) := by
  intro s t st a h
  induction st with
  | refl => exact h
  | @step t _ ih =>
    obtain ⟨es, he, _⟩ := trace_step hw e t
    simp [played, sites, he] at ih ⊢
    exact Or.inr ih

theorem played_even (hw : Wins k σ) (e : Schedule) {y : SetBits}
    (lim : limits (played σ e D) y) : column true y := by
  intro a ha
  have hodd : a % 2 ≠ 0 := by simpa [positive] using ha
  have forallS : ∀ s, (D,a) ∉ trace σ e s := by
    intro s
    induction s with
    | zero => simp [trace, history, events]
    | succ s ih =>
      obtain ⟨es, he, _, even⟩ := trace_step hw e s
      rw [he, List.mem_append]
      exact fun p => p.elim (fun x => hodd (even a x)) ih
  obtain ⟨t, ht⟩ := lim (a+1)
  rw [← pre_eq.mp (ht t (Nat.le_refl _)) a (by omega)]
  simp [played, sites, forallS]

theorem middleEq {Y : Stream} (h : inc Y) {s t u n} (st : s ≤ t) (tu : t ≤ u)
    (eq : pre (Y s) n = pre (Y u) n) : pre (Y s) n = pre (Y t) n := by
  apply pre_eq.mpr
  intro a ha
  have ex := pre_eq.mp eq a ha
  exact Bool.eq_iff_iff.mpr ⟨h _ _ st a, fun ht => ex.trans (h _ _ tu a ht)⟩

theorem noLetter {es past : List Event} {c : Letter} {n : Nat}
    (fresh : ∀ x, x ∈ es → x ∉ past)
    (eq : pre (sites c past) n = pre (sites c (es ++ past)) n) :
    ∀ a, a < n → (c,a) ∉ es := by
  intro a ha member
  have seen := pre_eq.mp eq a ha
  simp [sites, member, fresh _ member] at seen

theorem run_step {x y : Letter} (xy : x ≠ y) (n : Nat)
    (es past : List Event) (noY : ∀ a, a < n+1 → (y,a) ∉ es) :
    run x (project n past) +
      (if pre (sites x past) (n+1) = pre (sites x (es ++ past)) (n+1) then 0 else 1)
      ≤ run x (project n (es ++ past)) := by
  induction es with
  | nil => simp
  | cons z es ih =>
    rcases z with ⟨letter, b⟩
    have sub := ih (fun a ha hm => noY a ha (List.mem_cons_of_mem _ hm))
    rw [List.cons_append, project]
    by_cases hb : b ≤ n
    · have ly : letter ≠ y := by
        rintro rfl
        exact noY b (by omega) (by simp)
      have lx : letter = x := by cases letter <;> cases x <;> cases y <;> simp_all
      rw [if_pos hb, run, if_pos lx]
      split <;> omega
    · have eq : pre (sites x ((letter,b) :: es ++ past)) (n+1) =
          pre (sites x (es ++ past)) (n+1) := by
        apply pre_eq.mpr
        intro a ha
        have ab : a ≠ b := by omega
        simp [sites, ab]
      rw [List.cons_append] at eq
      rw [if_neg hb, eq]
      exact sub

theorem prefix_delay (hw : Wins k σ) (e : Schedule) {x y : Letter} (xy : x ≠ y)
    {n s t : Nat} (st : s ≤ t)
    (same : pre (played σ e y s) (n+1) = pre (played σ e y t) (n+1)) :
    changes (played σ e x) (n+1) t ≤
      changes (played σ e x) (n+1) s + run x (project n (trace σ e t)) := by
  induction st with
  | refl => omega
  | @step t st ih =>
    have mid := middleEq (played_inc hw e y) st (Nat.le_succ t) same
    have now := ih mid
    obtain ⟨es, he, fresh, _⟩ := trace_step hw e t
    have final := mid.symm.trans same
    unfold played at final
    rw [he] at final
    have next := run_step xy n es (trace σ e t) (noLetter fresh final)
    rw [changes]
    unfold played at now ⊢
    rw [he]
    omega

theorem empty_changes (X : Stream) (t : Nat) : changes X 0 t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [changes, ih, pre]

/-- All intervals of completed stages, including empty-prefix and idle cases. -/
theorem wins_delays (hw : Wins k σ) (e : Schedule) :
    Delay (played σ e A) (played σ e D) k ∧ Delay (played σ e D) (played σ e A) 1 := by
  constructor
  · intro n s t st he
    cases n with
    | zero => simp [empty_changes]
    | succ n =>
      have safe := (hw _ (history_follows σ e t)).1 n [] _ rfl
      exact Nat.le_trans (prefix_delay hw e (by decide : A ≠ D) st he)
        (Nat.add_le_add_left safe.1 _)
  · intro n s t st he
    cases n with
    | zero => simp [empty_changes]
    | succ n =>
      have safe := (hw _ (history_follows σ e t)).1 n [] _ rfl
      exact Nat.le_trans (prefix_delay hw e (by decide : D ≠ A) st he)
        (Nat.add_le_add_left safe.2 _)

/-- The only extra hypotheses for the game-to-synchronization step are
effective serialization and closure under simulation of the given strategy.
No safety, convergence or delay of the responses is presupposed. -/
structure Simulation (eff : Stream → Prop) (sched : Schedule → Prop)
    (σ : Strategy) : Prop where
  serialize : ∀ x, CE eff x → ∃ e, sched e ∧ limits (reported e) x
  inputStream : ∀ e, sched e → eff (reported e)
  outputStream : ∀ e, sched e → eff (played σ e D)

variable {eff : Stream → Prop} {sched : Schedule → Prop}

theorem synchronizes_of_wins (hw : Wins k σ) (sim : Simulation eff sched σ) :
    Synchronizes eff k := by
  intro x cx
  obtain ⟨e, he, hx⟩ := sim.serialize x cx
  have eA := sim.inputStream e he
  rw [← inputs_eq σ e] at hx eA
  obtain ⟨y, hy⟩ := existsLimit (played_inc hw e D)
  have zero : ∀ c, played σ e c 0 = bottom := by
    intro c
    funext a
    simp [played, sites, trace, history, events, bottom]
  exact ⟨_,_,y, eA, sim.outputStream e he, ⟨zero A, played_inc hw e A, hx⟩,
    ⟨zero D, played_inc hw e D, hy⟩, played_even hw e hy, wins_delays hw e⟩

theorem consequences_of_wins {K : Costs} {T : Trial} (h : Coding K eff)
    (l : LagCoding K eff) (q : PriorityCoding K eff T)
    (hw : Wins k σ) (sim : Simulation eff sched σ) :
    Universal K eff ∧
    (∀ x y, CE eff x → CE eff y → ∃ w, CE eff w ∧ ∀ r, Join K r x y w) ∧
    (∀ r x y, CE eff x → CE eff y → LtDeg K r x y →
      ∃ f, CE eff f ∧ LtDeg K r x f ∧ LtDeg K r f y) :=
  allThree h l q (synchronizes_of_wins hw sim)

theorem consequences_of_allocator {K : Costs} {T : Trial} (h : Coding K eff)
    (l : LagCoding K eff) (q : PriorityCoding K eff T)
    (f : Alloc) (ok : AllocatorOK J f) (sim : Simulation eff sched (strategy J f)) :
    Universal K eff ∧
    (∀ x y, CE eff x → CE eff y → ∃ w, CE eff w ∧ ∀ r, Join K r x y w) ∧
    (∀ r x y, CE eff x → CE eff y → LtDeg K r x y →
      ∃ g, CE eff g ∧ LtDeg K r x g ∧ LtDeg K r g y) :=
  consequences_of_wins h l q (balance_of_allocator f ok) sim

#print axioms wins_delays
#print axioms consequences_of_wins
#print axioms consequences_of_allocator

end Balance_Game.Degrees
