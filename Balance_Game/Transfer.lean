import Balance_Game.Blocks

/-! Generic persistent-batch calculus for §13. Counts are ghost variables;
    the state machine can use only the input batch and its own memory. -/
namespace Balance_Game.Transfer

abbrev Counts := Nat → Nat
def tick (u : Counts) (xs : List Nat) : Counts :=
  fun i => if i ∈ xs then u i + 1 else u i

def InSpan (ys xs : List Nat) := ∀ y ∈ ys, ∃ l ∈ xs, ∃ h ∈ xs, l ≤ y ∧ y ≤ h

structure Batch (a b p q : Nat) where
  State : Type
  init : State
  step : State → List Nat → List Nat × State
  Inv : State → Counts → Counts → Prop
  initial : Inv init (fun _ => 0) (fun _ => 0)
  valid : ∀ s u v xs, Inv s u v → xs.Pairwise (· < ·) → xs.length = a →
    (∀ x ∈ xs, u x < p) →
    let r := step s xs
    r.1.Pairwise (· < ·) ∧ r.1.length = b ∧ InSpan r.1 xs ∧
    (∀ y ∈ r.1, v y < q) ∧ Inv r.2 (tick u xs) (tick v r.1)

variable {a b c p q t w : Nat}
theorem span_trans {xs ys zs : List Nat} (h : InSpan zs ys) (g : InSpan ys xs) :
    InSpan zs xs := by
  intro z hz
  obtain ⟨l, hl, r, hr, lz, zr⟩ := h z hz
  obtain ⟨i, hi, _, _, il, _⟩ := g l hl
  obtain ⟨_, _, j, hj, _, rj⟩ := g r hr
  exact ⟨i, hi, j, hj, Nat.le_trans il lz, Nat.le_trans zr rj⟩

/-- Persistent serial composition; the intermediate counters are existential,
    not an oracle supplied to the transition function. -/
def chain (f : Batch a b p q) (g : Batch b c t w) (budget : q ≤ t) :
    Batch a c p w where
  State := f.State × g.State
  init := (f.init, g.init)
  step s xs := let (ys, l) := f.step s.1 xs
               let (zs, r) := g.step s.2 ys
               (zs, l, r)
  Inv s u v := ∃ mid, f.Inv s.1 u mid ∧ g.Inv s.2 mid v
  initial := ⟨_, f.initial, g.initial⟩
  valid := by
    intro s u v xs hi hs hl hu
    obtain ⟨mid, hf, hg⟩ := hi
    obtain ⟨ss, sl, sp, sb, si⟩ := f.valid _ _ _ _ hf hs hl hu
    obtain ⟨ts, tl, tp, tb, ti⟩ := g.valid _ _ _ _ hg ss sl
      (fun i h => Nat.lt_of_lt_of_le (sb i h) budget)
    exact ⟨ts, tl, span_trans tp sp, tb, _, si, ti⟩

theorem tick_append {l r : List Nat} (hs : (l ++ r).Pairwise (· < ·)) (u : Counts) :
    tick (tick u l) r = tick u (l ++ r) := by
  funext i
  by_cases h : i ∈ l
  · have h' : i ∉ r := fun hi => Nat.lt_irrefl _ ((List.pairwise_append.mp hs).2.2 i h i hi)
    simp [tick, h, h']
  · simp [tick, h]

theorem order_out {xs ys l r : List Nat} (hs : (xs ++ ys).Pairwise (· < ·))
    (hl : InSpan l xs) (hr : InSpan r ys) (i : Nat) (hi : i ∈ l) (j : Nat) (hj : j ∈ r) :
    i < j := by
  obtain ⟨_, _, a', ha, _, ia⟩ := hl i hi
  obtain ⟨b', hb, _, _, bj, _⟩ := hr j hj
  exact Nat.lt_of_le_of_lt ia (Nat.lt_of_lt_of_le
    ((List.pairwise_append.mp hs).2.2 _ ha _ hb) bj)

def groups (f : Batch a b p q) (s : f.State) (xs : List Nat) : Nat → List Nat × f.State
  | 0 => ([], s)
  | n + 1 =>
    let first := f.step s (xs.take a)
    let rest := groups f first.2 (xs.drop a) n
    (first.1 ++ rest.1, rest.2)

theorem groups_valid (f : Batch a b p q) (n : Nat)
    (s : f.State) (u v : Counts) (xs : List Nat)
    (hi : f.Inv s u v) (hs : xs.Pairwise (· < ·))
    (hl : xs.length = a * n) (hu : ∀ x ∈ xs, u x < p) :
    let r := groups f s xs n
    r.1.Pairwise (· < ·) ∧ r.1.length = b * n ∧ InSpan r.1 xs ∧
    (∀ y ∈ r.1, v y < q) ∧ f.Inv r.2 (tick u xs) (tick v r.1) := by
  induction n generalizing s u v xs with
  | zero =>
    have hx : xs = [] := by simpa using hl
    subst xs
    simpa [groups, InSpan, tick] using hi
  | succ n ih =>
    rw [Nat.mul_succ] at hl
    let l := xs.take a
    let r := xs.drop a
    have eq : l ++ r = xs := List.take_append_drop _ _
    have hsplit : (l ++ r).Pairwise (· < ·) := eq.symm ▸ hs
    obtain ⟨ls, rs, lr⟩ := List.pairwise_append.mp hsplit
    have llen : l.length = a := by simp [l, hl]
    have rlen : r.length = a * n := by simp [r, hl]
    have lu : ∀ x ∈ l, u x < p :=
      fun x hx => hu _ (eq ▸ List.mem_append_left r hx)
    obtain ⟨os, ol, op, ob, oi⟩ := f.valid s u v l hi ls llen lu
    have ru : ∀ x ∈ r, tick u l x < p := by
      intro x hx
      have h : x ∉ l := fun h => Nat.lt_irrefl _ (lr _ h _ hx)
      simp only [tick, if_neg h]
      exact hu x (eq ▸ List.mem_append_right l hx)
    obtain ⟨ts, tl, tp, tb, ti⟩ := ih _ _ _ r oi rs rlen ru
    let o := f.step s l
    let t' := groups f o.2 r n
    have sorted : (o.1 ++ t'.1).Pairwise (· < ·) :=
      List.pairwise_append.mpr ⟨os, ts, order_out hsplit op tp⟩
    refine ⟨sorted, ?_, ?_, ?_, ?_⟩
    · change (o.1 ++ t'.1).length = _
      rw [List.length_append, Nat.mul_succ]
      change o.1.length = b at ol
      change t'.1.length = b * n at tl
      rw [ol, tl, Nat.add_comm]
    · change InSpan (o.1 ++ t'.1) xs
      intro y hy
      rw [← eq]
      rcases List.mem_append.mp hy with h | h
      · obtain ⟨i, hi', j, hj, hy'⟩ := op y h
        exact ⟨_, List.mem_append_left _ hi', _, List.mem_append_left _ hj, hy'⟩
      · obtain ⟨i, hi', j, hj, hy'⟩ := tp y h
        exact ⟨_, List.mem_append_right _ hi', _, List.mem_append_right _ hj, hy'⟩
    · change ∀ y ∈ o.1 ++ t'.1, v y < q
      intro y hy
      rcases List.mem_append.mp hy with h | h
      · exact ob _ h
      · have hb := tb y h
        simp only [tick] at hb
        split at hb <;> omega
    · rw [tick_append hsplit, tick_append sorted, eq] at ti
      exact ti

def groupBatch (f : Batch a b p q) (n : Nat) : Batch (a*n) (b*n) p q where
  State := f.State
  init := f.init
  step s xs := groups f s xs n
  Inv := f.Inv
  initial := f.initial
  valid := groups_valid f n

/-- Sum of the counters of m consecutive rooms beginning at z. -/
def score (u : Counts) (z : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => score u z n + u (z+n)

def total (m : Nat) (u : Counts) : Counts := fun i => score u (i*m) m

theorem zero_total (m : Nat) : total m (fun _ => 0) = fun _ => 0 := by
  have hz : ∀ z n, score (fun _ => 0) z n = 0 := by
    intro z n
    induction n <;> simp_all [score]
  exact funext fun i => hz (i*m) m

theorem score_le (u : Counts) (z m : Nat) (h : ∀ i, u i ≤ p) : score u z m ≤ p*m := by
  induction m with
  | zero => simp [score]
  | succ m ih => rw [score, Nat.mul_succ]; exact Nat.add_le_add ih (h _)

def pick (u : Counts) (z p : Nat) : Nat → Nat
  | 0 => z
  | n+1 => if u (z+n) < p then z+n else pick u z p n

theorem pick_ok (u : Counts) (z m : Nat) (h : score u z m < p*m) :
    z ≤ pick u z p m ∧ pick u z p m < z+m ∧ u (pick u z p m) < p := by
  induction m with
  | zero => simp at h
  | succ m ih =>
    rw [score, Nat.mul_succ] at h
    rw [pick]
    split
    · omega
    · obtain ⟨_, _, _⟩ := ih (by omega)
      omega

def room (u : Counts) (m p i : Nat) := pick u (i*m) p m

theorem owner (u : Counts) (m i : Nat) (h : total m u i < p*m) :
    room u m p i / m = i := by
  have h' := pick_ok u (i*m) m h
  exact Nat.div_eq_of_lt_le h'.1 (by rw [Nat.succ_mul]; exact h'.2.1)

theorem mono_owner (m : Nat) (hm : 0 < m) (i j : Nat) (h : i ≤ j) :
    i / m ≤ j / m := by
  exact (Nat.le_div_iff_mul_le hm).mpr (Nat.le_trans (Nat.div_mul_le_self _ _) h)

theorem tick_le (u : Counts) (xs : List Nat) (h : ∀ i, u i ≤ p)
    (ht : ∀ i ∈ xs, u i < p) : ∀ i, tick u xs i ≤ p := by
  intro i
  simp only [tick]
  split
  · exact ht _ (by assumption)
  · exact h i

theorem score_tick_one (u : Counts) (z m i : Nat) :
    score (tick u [i]) z m =
      score u z m + (if z ≤ i ∧ i < z+m then 1 else 0) := by
  induction m with
  | zero => simp [score]
  | succ m ih =>
    rw [score, score, ih]
    simp only [tick, List.mem_singleton]
    split <;> split <;> split <;> omega

theorem total_tick_one (u : Counts) (i m : Nat) (hm : 0 < m) :
    total m (tick u [i]) = tick (total m u) [i/m] := by
  funext x
  change score _ _ _ = _
  rw [score_tick_one]
  have hh : (x*m ≤ i ∧ i < x*m+m) ↔ x = i/m := by
    rw [← Nat.succ_mul, ← Nat.div_lt_iff_lt_mul hm, ← Nat.le_div_iff_mul_le hm]
    omega
  simp only [hh, tick, total, List.mem_singleton]
  split <;> simp

theorem total_tick_many {xs : List Nat} {m : Nat} (u : Counts) (hm : 0 < m)
    (hs : xs.Pairwise (· < ·)) (h : (xs.map (· / m)).Pairwise (· < ·)) :
    total m (tick u xs) = tick (total m u) (xs.map (· / m)) := by
  induction xs generalizing u with
  | nil => rfl
  | cons i xs ih =>
    have h1 : ([i] ++ xs).Pairwise (· < ·) := hs
    have h2 : ([i/m] ++ xs.map (· / m)).Pairwise (· < ·) := h
    have h3 := ih (tick u [i]) (List.pairwise_cons.mp hs).2 (List.pairwise_cons.mp h2).2
    rw [tick_append h1, total_tick_one _ _ _ hm, tick_append h2] at h3
    exact h3

/-- Replace each physical block by m consecutive rooms, retaining the chosen
room machine forever. The arrays in State are the actual ticket and credit counts. -/
def bundle (f : Batch a 1 p q) (m : Nat) (hm : 0 < m) : Batch a 1 (p*m) (q*m) where
  State := f.State × Counts × Counts
  init := (f.init, fun _ => 0, fun _ => 0)
  step s xs :=
    let us := xs.map (room s.2.1 m p)
    let r := f.step s.1 us
    (r.1.map (· / m), r.2, tick s.2.1 us, tick s.2.2 r.1)
  Inv s u v := f.Inv s.1 s.2.1 s.2.2 ∧ u = total m s.2.1 ∧ v = total m s.2.2 ∧
      (∀ i, s.2.1 i ≤ p) ∧ (∀ i, s.2.2 i ≤ q)
  initial := ⟨f.initial, (zero_total m).symm, (zero_total m).symm,
    fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
  valid := by
    rintro ⟨s, d, c'⟩ u v xs ⟨hi, rfl, rfl, hd, hc⟩ hs hl hu
    let rooms := xs.map (room d m p)
    have own : ∀ i ∈ xs, room d m p i / m = i := fun i h => owner d m i (hu i h)
    have eq : rooms.map (· / m) = xs := by
      rw [show rooms = _ from rfl, List.map_map]
      exact List.map_congr_left (g := id) (fun i h => own i h) |>.trans (List.map_id _)
    have sort : rooms.Pairwise (· < ·) := by
      have h : (rooms.map (· / m)).Pairwise (· < ·) := eq.symm ▸ hs
      apply (List.pairwise_map.mp h).imp
      intro i j hlt
      exact Nat.lt_of_not_le fun hji => (Nat.not_le_of_lt hlt) (mono_owner _ hm _ _ hji)
    have bound : ∀ i ∈ rooms, d i < p := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact (pick_ok d (x*m) m (hu x hx)).2.2
    obtain ⟨_, len, span, cred, inv⟩ :=
      f.valid s d c' rooms hi sort (by simpa [rooms] using hl) bound
    let ys := (f.step s rooms).1
    have hy : ∃ y, ys = [y] := by
      change ys.length = 1 at len
      exact List.length_eq_one_iff.mp len
    obtain ⟨y, ey⟩ := hy
    have cy : c' y < q := cred y (show y ∈ ys by simp [ey])
    have sorty : (ys.map (· / m)).Pairwise (· < ·) := by simp [ey]
    have low : score c' (y/m*m) m < q*m := by
      have hb := score_le (tick c' [y]) (y/m*m) m
        (tick_le c' [y] hc (by simpa using cy))
      have h1 := Nat.div_mul_le_self y m
      have h2 : y < y/m*m + m := by
        rw [← Nat.succ_mul, ← Nat.div_lt_iff_lt_mul hm]; omega
      rw [score_tick_one, if_pos ⟨h1,h2⟩] at hb
      exact hb
    refine ⟨sorty, (List.length_map _).trans len, ?_, ?_, inv, ?_, ?_,
      tick_le _ _ hd bound, tick_le _ _ hc cred⟩
    · intro z hz
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
      obtain ⟨l, hL, r, hR, lj, jr⟩ := span j hj
      exact ⟨l/m, eq ▸ List.mem_map_of_mem hL, r/m, eq ▸ List.mem_map_of_mem hR,
        mono_owner _ hm _ _ lj, mono_owner _ hm _ _ jr⟩
    · change ∀ z ∈ ys.map (· / m), total m c' z < q*m
      simpa [ey] using low
    · have ht := total_tick_many d hm sort (eq.symm ▸ hs)
      rw [eq] at ht
      exact ht.symm
    · exact (total_tick_many c' hm (show ys.Pairwise (· < ·) by simp [ey]) sorty).symm

def asRule {C n : Nat} (f : Batch n 1 p q) (hp : C ≤ p) (hq : q ≤ C / 2) :
    Balance_Game.BlockRule C n where
  State := f.State
  init := f.init
  step s xs := let r := f.step s xs
               (r.1.headD 0, r.2)
  Inv := f.Inv
  initial := f.initial
  valid := by
    intro s u v xs hi hs hl hu
    obtain ⟨_, len, sp, hb, hi'⟩ := f.valid s u v xs hi hs hl
      (fun x hx => Nat.lt_of_lt_of_le (hu _ hx) hp)
    obtain ⟨y, h⟩ := List.length_eq_one_iff.mp len
    have hy : y ∈ (f.step s xs).1 := by simp [h]
    have hr := sp y hy
    have hv := Nat.lt_of_lt_of_le (hb _ hy) hq
    change (∃ l ∈ xs, ∃ r ∈ xs, l ≤ (f.step s xs).1.headD 0 ∧ (f.step s xs).1.headD 0 ≤ r) ∧
      v ((f.step s xs).1.headD 0) < C / 2 ∧
      f.Inv (f.step s xs).2 (tick u xs)
        (fun i => if i = (f.step s xs).1.headD 0 then v i + 1 else v i)
    rw [h] at hi' ⊢
    refine ⟨hr, hv, ?_⟩
    have hv' : tick v [y] = (fun i => if i = y then v i + 1 else v i) := by
      funext i; simp [tick]
    rw [hv'] at hi'
    exact hi'

def tickets : Nat := 2^100
def credits : Nat := 7 * tickets / 8
def blockSize : Nat := 25 * tickets
def threshold : Nat := blockSize * (5^6 + 1) + 1

/-- §13: the exact five-room estimate (Proposition 12.1), per finite prefix.
This is a hypothesis on a *single* persistent machine, not one per round. -/
abbrev FiveRooms := Batch 5 1 tickets credits

def six (f : FiveRooms) : BlockRule blockSize (5^6) :=
  let a₁ : Batch (5^6) (5^5) (tickets * 25) (credits * 25) :=
    groupBatch (bundle f 25 (by decide)) (5^5)
  let a₂ : Batch (5^5) (5^4) (tickets * 22) (credits * 22) :=
    groupBatch (bundle f 22 (by decide)) (5^4)
  let a₃ : Batch (5^4) (5^3) (tickets * 20) (credits * 20) :=
    groupBatch (bundle f 20 (by decide)) (5^3)
  let a₄ : Batch (5^3) (5^2) (tickets * 18) (credits * 18) :=
    groupBatch (bundle f 18 (by decide)) (5^2)
  let a₅ : Batch (5^2) 5 (tickets * 16) (credits * 16) :=
    groupBatch (bundle f 16 (by decide)) 5
  let a₆ := bundle f 14 (by decide)
  let f₂ := chain a₁ a₂ (by decide)
  let f₃ := chain f₂ a₃ (by decide)
  let f₄ := chain f₃ a₄ (by decide)
  let f₅ := chain f₄ a₅ (by decide)
  asRule (chain f₅ a₆ (by decide)) (by decide) (by decide)

theorem threshold_value :
    threshold = 495207706979157815694687107180134401 ∧ threshold < 2^119 := by decide

end Balance_Game.Transfer
