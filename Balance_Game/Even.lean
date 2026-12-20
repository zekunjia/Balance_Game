import Balance_Game.Blocks

/-!
# Ordinary even game: the physical-board transfer (Section 13)

An offer is an unordered set represented by a duplicate-free list; the rule
uses only the *set* of met blocks. Histories of offers and replies are separate.
The block rule has unrestricted persistent internal state and cannot look ahead.
-/

namespace Balance_Game.Even

structure Strategy where
  State : Type
  init : State
  step : State → List Nat → Nat × State

/-- Exactly k distinct positive sites, none previously used by the first player. -/
def Offer (k : Nat) (past xs : List Nat) : Prop :=
  xs.length = k ∧ xs.Nodup ∧ ∀ x ∈ xs, 0 < x ∧ x ∉ past

/-- Both interval endpoints may be used. The past offers do not bar a reply. -/
def Reply (played xs : List Nat) (d : Nat) : Prop :=
  0 < d ∧ d % 2 = 0 ∧ d ∉ played ∧ ∃ i ∈ xs, ∃ j ∈ xs, i ≤ d ∧ d ≤ j

/-- All histories built from fresh legal offers. No assumption that the
strategy gives legal replies (that is the conclusion of the safety proof). -/
inductive Reachable (k : Nat) (s : Strategy) : s.State → List Nat → List Nat → Prop
  | nil : Reachable k s s.init [] []
  | play {σ past played xs} : Reachable k s σ past played →
      Offer k past xs →
      Reachable k s (s.step σ xs).2 (xs ++ past) ((s.step σ xs).1 :: played)

def Winning (k : Nat) (s : Strategy) : Prop :=
  ∀ ⦃σ past played xs⦄, Reachable k s σ past played → Offer k past xs →
    Reply played xs (s.step σ xs).1

/-- Physical block b consists of b*C+1,...,(b+1)*C. -/
def block (C x : Nat) := (x - 1) / C

private theorem block_bounds {x C : Nat} (hC : 0 < C) (hx : 0 < x) :
    block C x * C < x ∧ x ≤ (block C x + 1) * C := by
  unfold block
  have hlo := Nat.mul_div_le (x - 1) C
  rw [Nat.mul_comm] at hlo
  have hup : x - 1 < ((x - 1) / C + 1) * C := (Nat.div_lt_iff_lt_mul hC).mp (Nat.lt_succ_self ((x - 1) / C))
  omega

private theorem block_of_bounds {x C b : Nat} (hC : 0 < C)
    (hlo : b * C < x) (hhi : x ≤ (b+1) * C) : block C x = b := by
  unfold block
  have upper : (x - 1) / C < b + 1 := (Nat.div_lt_iff_lt_mul hC).mpr (by omega)
  have lower : ¬(x - 1) / C < b := by rw [Nat.div_lt_iff_lt_mul hC]; omega
  omega

private def uniq : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ xs then uniq xs else x :: uniq xs

private theorem mem_uniq {x : Nat} {xs : List Nat} : x ∈ uniq xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [uniq]
  | cons y ys ih =>
    rw [uniq]
    split
    · rename_i h
      simp only [ih, List.mem_cons]
      exact ⟨Or.inr, fun h' => h'.elim (fun he => he.symm ▸ h) id⟩
    · simp [ih]

private theorem uniq_nodup (xs : List Nat) : (uniq xs).Nodup := by
  induction xs with
  | nil => simp [uniq]
  | cons x xs ih =>
    rw [uniq]
    split
    · exact ih
    · simp_all [mem_uniq]

/-- The strictly increasing list of *all* blocks met by the offer. -/
def met (C : Nat) (xs : List Nat) : List Nat :=
  (uniq (xs.map (block C))).mergeSort (fun a b => decide (a ≤ b))

theorem mem_met {C b : Nat} {xs : List Nat} :
    b ∈ met C xs ↔ ∃ x ∈ xs, block C x = b := by
  unfold met
  rw [(List.mergeSort_perm _ _).mem_iff, mem_uniq, List.mem_map]

theorem ordered_met (C : Nat) (xs : List Nat) :
    (met C xs).Pairwise (· < ·) := by
  let ys := uniq (xs.map (block C))
  let le := fun a b : Nat => decide (a ≤ b)
  have ord : (met C xs).Pairwise (· ≤ ·) := by
    have aux := List.sorted_mergeSort (le := le) (by simp [le]; omega)
      (by simp [le]; omega) ys
    exact aux.imp (fun h => of_decide_eq_true h)
  have nd : (met C xs).Pairwise (· ≠ ·) :=
    (List.mergeSort_perm ys le).symm.nodup (uniq_nodup _)
  exact (ord.and nd).imp (fun h => Nat.lt_of_le_of_ne h.1 h.2)

private theorem nodup_card {xs ys : List Nat} (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have ha : a ∈ ys := sub a (by simp)
    have h' : xs.length ≤ (ys.erase a).length := ih tail (by
      intro x hx
      have ne : x ≠ a := by intro eq; subst x; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub x (by simp [hx])))
    rw [List.length_erase_of_mem ha] at h'
    have hpos := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private def contents (C b : Nat) := (List.range C).map (fun j => b * C + 1 + j)

private theorem mem_contents {C x : Nat} (hC : 0 < C) (hx : 0 < x) :
    x ∈ contents C (block C x) := by
  obtain ⟨lo, hi⟩ := block_bounds hC hx
  rw [Nat.add_mul, Nat.one_mul] at hi
  exact List.mem_map.mpr ⟨x - (block C x * C + 1), List.mem_range.mpr (by omega), by omega⟩

private theorem all_length (C : Nat) (blocks : List Nat) :
    (blocks.flatMap (contents C)).length = C * blocks.length := by
  induction blocks with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ]
    simp [contents, Nat.add_comm]

theorem packing {C : Nat} {xs : List Nat} (hC : 0 < C)
    (nd : xs.Nodup) (pos : ∀ x ∈ xs, 0 < x) :
    xs.length ≤ C * (met C xs).length := by
  rw [← all_length]
  apply nodup_card nd
  intro x hx
  exact List.mem_flatMap.mpr ⟨block C x, mem_met.mpr ⟨x, hx, rfl⟩, mem_contents hC (pos x hx)⟩


/-- Use the n leftmost blocks strictly between the extreme met blocks. -/
def interior (C n : Nat) (xs : List Nat) : List Nat := (met C xs).tail.take n

theorem interior_spec {C n k : Nat} {past xs : List Nat} (hC : 0 < C)
    (hk : C * (n + 1) < k) (offer : Offer k past xs) :
    (interior C n xs).Pairwise (· < ·) ∧
    (interior C n xs).length = n ∧
    ∀ b ∈ interior C n xs, b ∈ met C xs ∧
      (∃ l ∈ met C xs, l < b) ∧ ∃ h ∈ met C xs, b < h := by
  have packed := packing hC offer.2.1 (fun x hx => (offer.2.2 x hx).1)
  rw [offer.1] at packed
  have many : n + 1 < (met C xs).length := by
    apply Nat.lt_of_not_ge
    intro small
    have := Nat.mul_le_mul_left C small
    omega
  have ord := ordered_met C xs
  unfold interior
  generalize met C xs = blocks at many ord ⊢
  cases blocks with
  | nil => simp at many
  | cons a bs =>
    rw [List.pairwise_cons] at ord
    rw [List.length_cons] at many
    rw [List.tail_cons]
    refine ⟨ord.2.take, ?_, ?_⟩
    · rw [List.length_take]; omega
    · intro b hb
      have hb' := List.mem_of_mem_take hb
      have rem : bs.drop n ≠ [] := List.length_pos_iff.mp (by rw [List.length_drop]; omega)
      have separation : (bs.take n ++ bs.drop n).Pairwise (· < ·) := by
        simpa using ord.2
      have hc := List.head_mem rem
      exact ⟨List.mem_cons_of_mem a hb',
        ⟨a, by simp, ord.1 b hb'⟩, (bs.drop n).head rem,
        List.mem_cons_of_mem a (List.mem_of_mem_drop hc),
        (List.pairwise_append.mp separation).2.2 b hb _ hc⟩

/-- Number of previously offered integers in block b (not the number of
previous rounds meeting it). -/
def used (C b : Nat) (past : List Nat) :=
  (past.filter fun x => decide (block C x = b)).length

private theorem used_bound {C b : Nat} {past : List Nat} (hC : 0 < C)
    (nd : past.Nodup) (pos : ∀ x ∈ past, 0 < x) :
    used C b past ≤ C := by
  have nd' : (past.filter (fun x => decide (block C x = b))).Nodup :=
    List.Pairwise.filter _ nd
  have us : used C b past ≤ (contents C b).length := by
    apply nodup_card nd'
    intro x hx
    obtain ⟨hx', he⟩ := List.mem_filter.mp hx
    have eq := of_decide_eq_true he
    rw [← eq]
    exact mem_contents hC (pos x hx')
  simpa [contents] using us

private theorem used_append (C b : Nat) (xs past : List Nat) :
    used C b (xs ++ past) = used C b xs + used C b past := by
  simp [used, List.filter_append]

private theorem used_met {C b : Nat} {xs : List Nat} (hb : b ∈ met C xs) :
    0 < used C b xs := by
  obtain ⟨x, hx, he⟩ := mem_met.mp hb
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hx, decide_eq_true he⟩)

/-- The next even site in block b after v b outputs there. -/
def site (C b : Nat) (v : Nat → Nat) := b * C + 2 * (v b + 1)

private theorem site_properties {C b : Nat} {v : Nat → Nat}
    (hC : 0 < C) (heven : C % 2 = 0) (hv : v b < C / 2) :
    0 < site C b v ∧ site C b v % 2 = 0 ∧ block C (site C b v) = b := by
  unfold site
  refine ⟨by omega, ?_, block_of_bounds hC (by omega) ?_⟩
  · rw [Nat.add_mod, Nat.mul_mod, heven, Nat.mul_mod 2 (v b + 1) 2]
    simp
  · rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem span {C n k b d : Nat} {past xs : List Nat} (hC : 0 < C)
    (hk : C * (n + 1) < k) (offer : Offer k past xs)
    (between : ∃ l ∈ interior C n xs, ∃ h ∈ interior C n xs, l ≤ b ∧ b ≤ h)
    (hd : 0 < d) (hdb : block C d = b) :
    ∃ i ∈ xs, ∃ j ∈ xs, i ≤ d ∧ d ≤ j := by
  obtain ⟨l, hl, h, hh, lb, bh⟩ := between
  have spec := (interior_spec hC hk offer).2.2
  obtain ⟨p, hp, pl⟩ := (spec l hl).2.1
  obtain ⟨q, hq, hq'⟩ := (spec h hh).2.2
  obtain ⟨i, hi, ip⟩ := mem_met.mp hp
  obtain ⟨j, hj, jq⟩ := mem_met.mp hq
  have hip := (block_bounds hC (offer.2.2 i hi).1).2
  have hjq := (block_bounds hC (offer.2.2 j hj).1).1
  have hdb' := block_bounds hC hd
  have lo : (block C i + 1) * C ≤ block C d * C :=
    Nat.mul_le_mul_right _ (by omega)
  have hi' : (block C d + 1) * C ≤ block C j * C :=
    Nat.mul_le_mul_right _ (by omega)
  exact ⟨i, hi, j, hj, by omega, by omega⟩


def strategy {C n : Nat} (R : BlockRule C n) : Strategy where
  State := R.State × (Nat → Nat)
  init := (R.init, fun _ => 0)
  step z xs :=
    let (b, σ') := R.step z.1 (interior C n xs)
    (site C b z.2, σ', fun a => if a = b then z.2 a + 1 else z.2 a)

private def Safe {C n : Nat} (R : BlockRule C n)
    (σ : R.State) (v : Nat → Nat) (past played : List Nat) : Prop :=
  past.Nodup ∧ (∀ i ∈ past, 0 < i) ∧
  (∃ u, R.Inv σ u v ∧ ∀ b, u b ≤ used C b past) ∧
  ∀ y ∈ played, y ≤ block C y * C + 2 * v (block C y)

private theorem advance {C n k : Nat} {R : BlockRule C n}
    (hC : 0 < C) (heven : C % 2 = 0) (hk : C * (n + 1) < k)
    {σ : R.State} {v : Nat → Nat} {past played xs : List Nat}
    (safe : Safe R σ v past played) (offer : Offer k past xs) :
    let r := (strategy R).step (σ, v) xs
    Reply played xs r.1 ∧ Safe R r.2.1 r.2.2 (xs ++ past) (r.1 :: played) := by
  obtain ⟨nd, pos, ⟨u, inv, charged⟩, spent⟩ := safe
  have nd' : (xs ++ past).Nodup := List.nodup_append.mpr
    ⟨offer.2.1, nd, fun i hi j hj eq => (offer.2.2 i hi).2 (eq.symm ▸ hj)⟩
  have pos' : ∀ i ∈ xs ++ past, 0 < i := fun i hi =>
    (List.mem_append.mp hi).elim (fun h => (offer.2.2 i h).1) (pos i)
  obtain ⟨ord, len, spec⟩ := interior_spec hC hk offer
  have cost : ∀ b ∈ interior C n xs, u b + 1 ≤ used C b (xs ++ past) := by
    intro b hb
    rw [used_append]
    have := charged b
    have := used_met (spec b hb).1
    omega
  have budget : ∀ b ∈ interior C n xs, u b < C := fun b hb =>
    Nat.le_trans (cost b hb) (used_bound hC nd' pos')
  have valid := R.valid σ u v _ inv ord len budget
  change Reply played xs (site C (R.step σ (interior C n xs)).1 v) ∧
    Safe R (R.step σ (interior C n xs)).2
      (fun a => if a = (R.step σ (interior C n xs)).1 then v a + 1 else v a)
      (xs ++ past) (site C (R.step σ (interior C n xs)).1 v :: played)
  generalize R.step σ (interior C n xs) = r at valid ⊢
  obtain ⟨b, σ'⟩ := r
  dsimp only at valid ⊢
  obtain ⟨between, hv, inv'⟩ := valid
  obtain ⟨hd, even, hdb⟩ := site_properties hC heven hv
  constructor
  · refine ⟨hd, even, ?_, span hC hk offer between hd hdb⟩
    intro h
    have := spent _ h
    rw [hdb] at this
    unfold site at this
    omega
  · refine ⟨nd', pos', ⟨_, inv', ?_⟩, ?_⟩
    · intro a
      split
      · exact cost a (by assumption)
      · rw [used_append]
        exact Nat.le_trans (charged a) (Nat.le_add_left _ _)
    · intro y hy
      cases List.mem_cons.mp hy with
      | inl eq =>
        subst y
        rw [hdb]
        simp [site]
      | inr h =>
        have := spent y h
        dsimp only
        split <;> omega

private theorem invariant {C n k : Nat} (R : BlockRule C n)
    (hC : 0 < C) (heven : C % 2 = 0) (hk : C * (n + 1) < k)
    {z : (strategy R).State} {past played : List Nat}
    (reach : Reachable k (strategy R) z past played) : Safe R z.1 z.2 past played := by
  induction reach with
  | nil => exact ⟨by simp, by simp, ⟨_, R.initial, fun _ => Nat.zero_le _⟩, by simp⟩
  | play _ offer ih => exact (advance hC heven hk ih offer).2

/-- Physical-board part of the six-stage transfer. This applies to *any*
persistent block rule with the specified input and output capacities. -/
theorem transfer {C n k : Nat} (R : BlockRule C n)
    (hC : 0 < C) (heven : C % 2 = 0) (hk : C * (n + 1) < k) :
    Winning k (strategy R) := by
  intro z past played xs reach offer
  exact (advance hC heven hk (invariant R hC heven hk reach) offer).1


private theorem ordered_unique {as bs : List Nat}
    (ha : as.Pairwise (· < ·)) (hb : bs.Pairwise (· < ·))
    (same : ∀ i, i ∈ as ↔ i ∈ bs) : as = bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons b bs => have := same b; simp at this
  | cons a as ih =>
    cases bs with
    | nil => have := same a; simp at this
    | cons b bs =>
      rw [List.pairwise_cons] at ha hb
      have eq : a = b := by
        apply Classical.byContradiction
        intro h
        have hat : a ∈ bs :=
          (List.mem_cons.mp ((same a).mp (by simp))).resolve_left h
        have hbt : b ∈ as :=
          (List.mem_cons.mp ((same b).mpr (by simp))).resolve_left (Ne.symm h)
        exact Nat.lt_asymm (ha.1 _ hbt) (hb.1 _ hat)
      subst b
      congr 1
      apply ih ha.2 hb.2
      intro i
      by_cases ai : i = a
      · subst i
        exact iff_of_false (fun h => Nat.lt_irrefl _ (ha.1 _ h))
          (fun h => Nat.lt_irrefl _ (hb.1 _ h))
      · simpa [ai] using same i

/-- Offers are sets: neither the reply nor the new state depends on
the order used to present an offer. -/
theorem unordered {C n : Nat} (R : BlockRule C n)
    (z : (strategy R).State) {xs ys : List Nat} (same : ∀ x, x ∈ xs ↔ x ∈ ys) :
    (strategy R).step z xs = (strategy R).step z ys := by
  have hm : met C xs = met C ys := by
    apply ordered_unique (ordered_met _ _) (ordered_met _ _)
    intro b
    simp only [mem_met, same]
  simp [strategy, interior, hm]

end Balance_Game.Even
