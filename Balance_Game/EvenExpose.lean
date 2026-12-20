import Balance_Game.EvenRoute

/-!
An executable version of the five-point exposure lemma. We scan heights
upwards from a possible final block. The parent of a block is unique, so
no backtracking or search over lists of blocks is needed.
-/
namespace Balance_Game.Forest

open Balance_Game.Bare

namespace Exposure

def atHeight (v : Block) (h : Nat) : Block :=
  ⟨h, if v.i % 2 = 1 then v.hi / 2^h else v.lo / 2^h - 1⟩

theorem atHeight_eq {u v : Block} (c : Child u v) : atHeight v u.h = u := by
  refine Block.ext rfl ?_
  have hp : 0 < 2 ^ u.h := Nat.pow_pos (by decide)
  rcases c.2 with ⟨_,hv,e⟩ | ⟨_,hv,e⟩
  · simp [atHeight, hv, e, Block.lo, Nat.mul_div_cancel _ hp]
  · simp [atHeight, hv, e, Block.hi, Nat.mul_div_cancel _ hp]

def edge (u v : Block) : Bool :=
  decide (v.h < u.h ∧ ((u.i % 2 = 1 ∧ v.i % 2 = 1 ∧ v.hi = u.lo) ∨
    (u.i % 2 = 0 ∧ v.i % 2 = 0 ∧ v.lo = u.hi)))

theorem edge_iff {u v : Block} : edge u v = true ↔ Child u v := by
  simp [edge, Child]

def climbStep (h : Nat) (p : Block × List Block) : Block × List Block :=
  let u := atHeight p.1 h
  if edge u p.1 then (u, p.1 :: p.2) else p

def climb (v : Block) := iter (v, ([] : List Block)) climbStep

theorem climb_succ (v : Block) (n : Nat) : climb v (n+1) = climbStep n (climb v n) := rfl

theorem climbs (v : Block) (n : Nat) : Route (climb v n).1 (climb v n).2 v := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [climb_succ]
    unfold climbStep
    dsimp only
    split
    · exact .down (edge_iff.mp ‹_›) ih
    · exact ih

theorem stays {v w : Block} {m n : Nat} (le : m ≤ n) (eq : (climb v m).1 = w)
    (blocked : ∀ b, Child b w → n ≤ b.h) : (climb v n).1 = w := by
  induction le with
  | refl => exact eq
  | @step n _ ih =>
    have top := ih (fun b c => Nat.le_of_succ_le (blocked b c))
    rw [climb_succ]
    unfold climbStep
    dsimp only
    split
    · rename_i he
      have child := edge_iff.mp he
      rw [top] at child
      exact False.elim (Nat.not_succ_le_self n (blocked _ child))
    · exact top

theorem reaches {u v : Block} (p : Path u v) : (climb v (u.h+1)).1 = u := by
  induction p with
  | refl u =>
    exact stays (Nat.zero_le _) (m := 0) rfl (fun _ c => c.1)
  | @down u w v c _ ih =>
    have top := stays c.1 ih (fun _ d => by rw [d.parent_unique c]; exact Nat.le_refl _)
    rw [climb_succ]
    simp [climbStep, top, atHeight_eq c, edge_iff.mpr c]

instance : Tr atHeight := by unfold atHeight; arithTrack
instance : Tr edge := by unfold edge; arithTrack
instance : Tr climbStep := by unfold climbStep; arithTrack
instance : Tr climb := by unfold climb; track

def heights (xs : List Nat) :=
  List.range (((xs.max?.getD 0) + 1).log2 + 1)

theorem height_mem {xs : List Nat} {h r : Nat} (mem : r ∈ xs) (hr : 2^h ≤ r+1) :
    h ∈ heights xs := by
  apply List.mem_range.mpr
  refine Nat.lt_succ_of_le ((Nat.le_log2 (Nat.succ_ne_zero _)).mpr ?_)
  cases ma : xs.max? with
  | none => simp [List.max?_eq_none_iff.mp ma] at mem
  | some x => exact Nat.le_trans hr (Nat.succ_le_succ ((List.max?_eq_some_iff.mp ma).2 _ mem))

/-- The bounded scan computes the logarithm on the positive inputs used here. -/
theorem heightBound (n : Nat) :
    (n+1).log2 = iter 0 (fun _ h => if 2^(h+1) ≤ n+1 then h+1 else h) n := by
  have scan (m : Nat) :
      iter 0 (fun _ h => if 2^(h+1) ≤ n+1 then h+1 else h) m = min m (n+1).log2 := by
    induction m with
    | zero => simp [iter]
    | succ m ih =>
      rw [iter, ih]
      simp only [← Nat.le_log2 (show n+1 ≠ 0 by omega)]
      split <;> omega
  rw [scan]
  have := Nat.log2_self_le (show n+1 ≠ 0 by omega)
  have := Nat.lt_two_pow_self (n := (n+1).log2)
  omega

instance : Tr heights := by
  unfold heights
  simp only [heightBound]
  arithTrack

abbrev Candidate := Block × List Block × Block

def candidates (xs : List Nat) : List Candidate :=
  let hs := heights xs
  xs.flatMap fun b => hs.flatMap fun i => hs.map fun j =>
    let v := Block.mk i (b / 2^i)
    let p := climb v (j+1)
    (p.1, p.2, v)

theorem valid {xs : List Nat} {c : Candidate} (m : c ∈ candidates xs) :
    Route c.1 c.2.1 c.2.2 := by
  obtain ⟨_, _, m⟩ := List.mem_flatMap.mp m
  obtain ⟨_, _, m⟩ := List.mem_flatMap.mp m
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp m
  exact climbs _ _

theorem captures {xs : List Nat} {u v : Block} {b : Nat} (mb : b ∈ xs)
    (vb : v.Has b) (p : Path u v) (hu : u.h ∈ heights xs) (hv : v.h ∈ heights xs) :
    ∃ ws, (u, ws, v) ∈ candidates xs := by
  have e : Block.mk v.h (b / 2^v.h) = v := Block.ext rfl (Nat.div_eq_of_lt_le vb.1 vb.2)
  refine ⟨(climb v (u.h+1)).2, List.mem_flatMap.mpr ⟨b, mb,
      List.mem_flatMap.mpr ⟨v.h, hv, List.mem_map.mpr ⟨u.h, hu, ?_⟩⟩⟩⟩
  simp only [e, reaches p]

def inside (xs : List Nat) (w : Block) : Bool :=
  (xs.any fun l => decide (l ≤ w.lo)) && (xs.any fun r => decide (w.hi - 1 ≤ r))

theorem inside_iff {xs : List Nat} {w : Block} :
    inside xs w = true ↔ (∃ l ∈ xs, l ≤ w.lo) ∧ (∃ r ∈ xs, w.hi - 1 ≤ r) := by
  simp [inside]

def test (xs : List Nat) (c : Candidate) : Bool :=
  (xs.any fun a => xs.any fun b => decide (a ≠ b ∧ c.1.lo ≤ a ∧ a < c.1.hi ∧
     c.2.2.lo ≤ b ∧ b < c.2.2.hi)) && inside xs c.1 && inside xs c.2.2

theorem test_iff {xs : List Nat} {c : Candidate} :
    test xs c = true ↔ (∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧ c.1.Has a ∧ c.2.2.Has b) ∧
      inside xs c.1 = true ∧ inside xs c.2.2 = true := by
  simp [test, Block.Has, and_assoc]

instance : Tr candidates := by unfold candidates; arithTrack
instance : Tr inside := by unfold inside; arithTrack
instance : Tr test := by unfold test; arithTrack

theorem endpoint {xs : List Nat} {w : Block}
    (span : ∀ y, w.Has y → ∃ l ∈ xs, ∃ r ∈ xs, l ≤ y ∧ y ≤ r) :
    inside xs w = true ∧ w.h ∈ heights xs := by
  have pos := w.pos
  obtain ⟨l, ml, _, _, hl, _⟩ := span w.lo ⟨Nat.le_refl _, pos⟩
  obtain ⟨_, _, r, mr, _, hr⟩ := span (w.hi - 1) (by unfold Block.Has; omega)
  exact ⟨inside_iff.mpr ⟨⟨l, ml, hl⟩, ⟨r, mr, hr⟩⟩, height_mem mr (by have := w.width; omega)⟩

theorem success {xs : List Nat} (ord : xs.Pairwise (· < ·)) (len : xs.length = 5) :
    ∃ c ∈ candidates xs, test xs c = true := by
  obtain ⟨a, ma, b, mb, ne, u, v, ua, vb, p, span⟩ := expose ord len
  obtain ⟨iu, hu⟩ := endpoint (span u (.refl u) p)
  obtain ⟨iv, hv⟩ := endpoint (span v p (.refl v))
  obtain ⟨ws, mem⟩ := captures mb vb p hu hv
  exact ⟨(u, ws, v), mem, test_iff.mpr ⟨⟨a, ma, b, mb, ne, ua, vb⟩, iu, iv⟩⟩

theorem between {xs : List Nat} {u v J : Block}
    (iu : inside xs u = true) (iv : inside xs v = true)
    (p : Path u J) (q : Path J v) {y : Nat} (hy : J.Has y) :
    ∃ l ∈ xs, ∃ r ∈ xs, l ≤ y ∧ y ≤ r := by
  obtain ⟨⟨l, ml, hl⟩, r, mr, hr⟩ := inside_iff.mp iu
  obtain ⟨⟨l', ml', hl'⟩, r', mr', hr'⟩ := inside_iff.mp iv
  unfold Block.Has at hy
  by_cases parity : u.i % 2 = 0
  · obtain ⟨even, left, _⟩ := p.minus parity
    have right := (q.minus even).2.2
    exact ⟨l, ml, r', mr', by omega⟩
  · obtain ⟨odd, _, right⟩ := p.plus (by omega)
    have left := (q.plus odd).2.1
    exact ⟨l', ml', r, mr, by omega⟩

end Exposure

open Exposure

/-- The endpoint blocks and intervening route exposed by five ordered points.
The default case is unreachable for inputs satisfying the hypotheses below. -/
def locateRoute (xs : List Nat) : Block × List Block × Block :=
  ((candidates xs).find? (test xs)).getD (⟨0,0⟩, [], ⟨0,0⟩)

instance : Tr locateRoute := by unfold locateRoute; track

theorem locateRoute_spec {xs : List Nat} (ord : xs.Pairwise (· < ·)) (len : xs.length = 5) :
    let (u, ws, v) := locateRoute xs
    ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧ u.Has a ∧ v.Has b ∧ Route u ws v ∧
      ∀ J : Block, Path u J → Path J v → ∀ y, J.Has y →
        ∃ l ∈ xs, ∃ r ∈ xs, l ≤ y ∧ y ≤ r := by
  unfold locateRoute
  cases e : (candidates xs).find? (test xs) with
  | none =>
    obtain ⟨c, mem, passes⟩ := success ord len
    exact False.elim (List.find?_eq_none.mp e c mem passes)
  | some c =>
    obtain ⟨⟨a, ma, b, mb, ne, ua, vb⟩, iu, iv⟩ := test_iff.mp (List.find?_some e)
    exact ⟨a, ma, b, mb, ne, ua, vb, valid (List.mem_of_find?_eq_some e),
      fun _ p q _ hy => between iu iv p q hy⟩

end Balance_Game.Forest
