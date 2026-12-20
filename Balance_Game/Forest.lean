import Balance_Game.Geometry

/-!
# Exposure of the two interior debits (Section 9)

Use the infinite implicit dyadic tree of zero-based rooms. A finite root
is chosen for each offer only for the splitting argument. The resulting
forest edges do not depend on an external choice of board height.
-/

namespace Balance_Game.Forest

def Block.left (b : Block) : Block := ⟨b.h - 1, b.i * 2⟩
def Block.right (b : Block) : Block := ⟨b.h - 1, b.i * 2 + 1⟩

theorem Block.sides {b : Block} (p : 0 < b.h) :
    b.left.lo = b.lo ∧ b.left.hi = b.right.lo ∧ b.right.hi = b.hi := by
  obtain ⟨h, i⟩ := b
  cases h with
  | zero => simp at p
  | succ h =>
    simp only [left, right, lo, hi, Nat.succ_sub_one, Nat.pow_succ]
    have eq : i*2+1+1 = (i+1)*2 := by omega
    rw [eq]
    simp [Nat.mul_assoc, Nat.mul_comm 2]

theorem Block.split {b : Block} {x : Nat} (p : 0 < b.h) (hx : b.Has x) :
    b.left.Has x ∨ b.right.Has x := by
  obtain ⟨lo, mid, hi⟩ := Block.sides p
  unfold Block.Has at *
  omega

private theorem common {b : Block} {a z : Nat} (az : a < z)
    (ha : b.Has a) (hz : b.Has z) :
    ∃ d : Block, 0 < d.h ∧ d.left.Has a ∧ d.right.Has z ∧
      b.lo ≤ d.lo ∧ d.hi ≤ b.hi := by
  induction b using WellFounded.induction (measure Block.h).wf with
  | h b ih =>
    have pos : 0 < b.h := by
      have w := b.width
      by_cases h : b.h = 0
      · rw [h, Nat.pow_zero] at w
        unfold Block.Has at *
        omega
      · omega
    obtain ⟨lo, mid, hi⟩ := Block.sides pos
    have r := b.right.pos
    have l := b.left.pos
    rcases Block.split pos ha with hla | hra <;>
      rcases Block.split pos hz with hlz | hrz
    · obtain ⟨d, p, da, dz, bd, db⟩ := ih b.left
        (show b.h - 1 < b.h by omega) hla hlz
      exact ⟨d, p, da, dz, by omega, by omega⟩
    · exact ⟨b, pos, hla, hrz, Nat.le_refl _, Nat.le_refl _⟩
    · unfold Block.Has at *
      omega
    · obtain ⟨d, p, da, dz, bd, db⟩ := ih b.right
        (show b.h - 1 < b.h by omega) hra hrz
      exact ⟨d, p, da, dz, by omega, by omega⟩

theorem Path.plus {u v : Block} (p : Path u v) (hu : u.i % 2 = 1) :
    v.i % 2 = 1 ∧ v.lo ≤ u.lo ∧ v.hi ≤ u.hi := by
  induction p with
  | refl => exact ⟨hu, Nat.le_refl _, Nat.le_refl _⟩
  | @down u w v c _ ih =>
    rcases c.2 with ⟨_, hw, adj⟩ | ⟨h, _, _⟩
    · obtain ⟨hv, lo, hi⟩ := ih hw
      have := w.pos
      have := u.pos
      exact ⟨hv, by omega, by omega⟩
    · omega

theorem Path.minus {u v : Block} (p : Path u v) (hu : u.i % 2 = 0) :
    v.i % 2 = 0 ∧ u.lo ≤ v.lo ∧ u.hi ≤ v.hi := by
  induction p with
  | refl => exact ⟨hu, Nat.le_refl _, Nat.le_refl _⟩
  | @down u w v c _ ih =>
    rcases c.2 with ⟨h, _, _⟩ | ⟨_, hw, adj⟩
    · omega
    · obtain ⟨hv, lo, hi⟩ := ih hw
      have := w.pos
      have := u.pos
      exact ⟨hv, by omega, by omega⟩

/-- Descend towards a left extreme a. The previously exposed block u
lies just to the right of the region b still being searched. -/
private theorem descend_plus {b u : Block} {a x : Nat} (hu : u.i % 2 = 1)
    (hh : b.h ≤ u.h) (adj : b.hi = u.lo) (ax : a < x)
    (ha : b.Has a) (hx : b.Has x) :
    ∃ v : Block, Path u v ∧ v.Has x ∧ a < v.lo := by
  induction b using WellFounded.induction (measure Block.h).wf generalizing u with
  | h b ih =>
    have pos : 0 < b.h := by
      have w := b.width
      by_cases h : b.h = 0
      · rw [h, Nat.pow_zero] at w
        unfold Block.Has at *
        omega
      · omega
    obtain ⟨lo, mid, hi⟩ := Block.sides pos
    have odd : b.right.i % 2 = 1 := by unfold Block.right; dsimp; omega
    have c : Child u b.right :=
      ⟨show b.h - 1 < u.h by omega, .inl ⟨hu, odd, hi.trans adj⟩⟩
    rcases Block.split pos ha with la | ra <;> rcases Block.split pos hx with lx | rx
    · obtain ⟨v, p, hv, av⟩ := ih b.left (show b.h-1 < b.h by omega) odd
        (Nat.le_refl _) mid la lx
      exact ⟨v, .down c p, hv, av⟩
    · exact ⟨b.right, .down c (.refl _), rx, mid ▸ la.2⟩
    · unfold Block.Has at *
      omega
    · exact ih b.right (show b.h-1 < b.h by omega) hu (show b.h-1 ≤ u.h by omega)
        (hi.trans adj) ra rx

/-- Complementary descent towards a right extreme z. -/
private theorem descend_minus {b u : Block} {x z : Nat} (hu : u.i % 2 = 0)
    (hh : b.h ≤ u.h) (adj : b.lo = u.hi) (xz : x < z)
    (hx : b.Has x) (hz : b.Has z) :
    ∃ v : Block, Path u v ∧ v.Has x ∧ v.hi ≤ z := by
  induction b using WellFounded.induction (measure Block.h).wf generalizing u with
  | h b ih =>
    have pos : 0 < b.h := by
      have w := b.width
      by_cases h : b.h = 0
      · rw [h, Nat.pow_zero] at w
        unfold Block.Has at *
        omega
      · omega
    obtain ⟨lo, mid, hi⟩ := Block.sides pos
    have even : b.left.i % 2 = 0 := by unfold Block.left; dsimp; omega
    have c : Child u b.left :=
      ⟨show b.h - 1 < u.h by omega, .inr ⟨hu, even, lo.trans adj⟩⟩
    rcases Block.split pos hx with lx | rx <;> rcases Block.split pos hz with lz | rz
    · exact ih b.left (show b.h-1 < b.h by omega) hu (show b.h-1 ≤ u.h by omega)
        (lo.trans adj) lx lz
    · exact ⟨b.left, .down c (.refl _), lx, mid.symm ▸ rz.1⟩
    · unfold Block.Has at *
      omega
    · obtain ⟨v, p, hv, vz⟩ := ih b.right (show b.h-1 < b.h by omega) even
        (Nat.le_refl _) mid.symm rx rz
      exact ⟨v, .down c p, hv, vz⟩


private theorem expose_plus {b : Block} {a x y : Nat}
    (ax : a < x) (xy : x < y) (ha : b.Has a) (hy : b.Has y) :
    ∃ u v : Block, u.Has y ∧ v.Has x ∧ Path u v ∧
      ∀ J, Path u J → Path J v → a < J.lo ∧ J.hi ≤ b.hi := by
  obtain ⟨d, h, la, ry, _, hi⟩ := common (Nat.lt_trans ax xy) ha hy
  obtain ⟨lo, mid, hi'⟩ := Block.sides h
  have odd : d.right.i % 2 = 1 := by unfold Block.right; dsimp; omega
  have dx : d.Has x := by unfold Block.Has at *; omega
  have aux : ∃ v, Path d.right v ∧ v.Has x ∧ a < v.lo := by
    rcases Block.split h dx with lx | rx
    · exact descend_plus (b := d.left) odd (Nat.le_refl _) mid ax la lx
    · exact ⟨d.right, .refl _, rx, mid ▸ la.2⟩
  obtain ⟨v, p, vx, av⟩ := aux
  refine ⟨d.right, v, ry, vx, p, ?_⟩
  intro J pj jv
  obtain ⟨jo, _, jhi⟩ := pj.plus odd
  have jlo := (jv.plus jo).2.1
  omega

private theorem expose_minus {b : Block} {x y z : Nat}
    (xy : x < y) (yz : y < z) (hx : b.Has x) (hz : b.Has z) :
    ∃ u v : Block, u.Has x ∧ v.Has y ∧ Path u v ∧
      ∀ J, Path u J → Path J v → b.lo ≤ J.lo ∧ J.hi ≤ z := by
  obtain ⟨d, h, lx, rz, lo, _⟩ := common (Nat.lt_trans xy yz) hx hz
  obtain ⟨lo', mid, hi⟩ := Block.sides h
  have even : d.left.i % 2 = 0 := by unfold Block.left; dsimp; omega
  have dy : d.Has y := by unfold Block.Has at *; omega
  have aux : ∃ v, Path d.left v ∧ v.Has y ∧ v.hi ≤ z := by
    rcases Block.split h dy with ly | ry
    · exact ⟨d.left, .refl _, ly, mid.symm ▸ rz.1⟩
    · exact descend_minus (b := d.right) even (Nat.le_refl _) mid.symm yz ry rz
  obtain ⟨v, p, vy, vz⟩ := aux
  refine ⟨d.left, v, lx, vy, p, ?_⟩
  intro J pj jv
  obtain ⟨je, jlo, _⟩ := pj.minus even
  have jhi := (jv.minus je).2.2
  omega

/-- Lemma 9.4, geometry of the two assigned debits. The proof uses the
side containing the median offer, choosing that median and one neighbor.
The separation here is strict even at both endpoints of the forest path. -/
theorem strict_expose {xs : List Nat} (ord : xs.Pairwise (· < ·))
    (len : xs.length = 5) :
    ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧ ∃ u v : Block, u.Has a ∧ v.Has b ∧ Path u v ∧
      ∀ J : Block, Path u J → Path J v → ∀ y, J.Has y →
        ∃ l ∈ xs, ∃ r ∈ xs, l < y ∧ y < r := by
  obtain ⟨a, x, m, y, z, rfl⟩ : ∃ a x m y z, xs = [a,x,m,y,z] := by
    cases xs with | nil => simp at len | cons a xs =>
    cases xs with | nil => simp at len | cons x xs =>
    cases xs with | nil => simp at len | cons m xs =>
    cases xs with | nil => simp at len | cons y xs =>
    cases xs with | nil => simp at len | cons z xs =>
    simp at len
    exact ⟨a,x,m,y,z, by rw [len]⟩
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at ord
  have ax := ord.1 x (by simp)
  have xm := ord.2.1 m (by simp)
  have my := ord.2.2.1 y (by simp)
  have yz := ord.2.2.2.1 z rfl
  let root : Block := ⟨z,0⟩
  have pz := Nat.lt_two_pow_self (n := z)
  have hz : root.Has z := by simp [Block.Has, Block.hi, Block.lo, root, pz]
  have ha : root.Has a := by unfold Block.Has at *; exact ⟨by simp [root, Block.lo], by omega⟩
  obtain ⟨d, h, la, rz, _, _⟩ := common (show a < z by omega) ha hz
  have mid := (Block.sides h).2.1
  by_cases hm : m < d.left.hi
  · have lm : d.left.Has m := ⟨Nat.le_trans la.1 (by omega), hm⟩
    obtain ⟨u, v, um, vx, path, bet⟩ := expose_plus ax xm la lm
    refine ⟨m, by simp, x, by simp, by omega, u, v, um, vx, path, ?_⟩
    intro J pj jv w hw
    have := bet J pj jv
    unfold Block.Has at hw rz
    exact ⟨a, by simp, z, by simp, by omega, by omega⟩
  · have rm : d.right.Has m := ⟨by omega, Nat.lt_trans (by omega) rz.2⟩
    obtain ⟨u, v, um, vy, path, bet⟩ := expose_minus my yz rm rz
    refine ⟨m, by simp, y, by simp, by omega, u, v, um, vy, path, ?_⟩
    intro J pj jv w hw
    have := bet J pj jv
    unfold Block.Has at hw la
    exact ⟨a, by simp, z, by simp, by omega, by omega⟩

theorem expose {xs : List Nat} (ord : xs.Pairwise (· < ·)) (len : xs.length = 5) :
    ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧ ∃ u v : Block, u.Has a ∧ v.Has b ∧ Path u v ∧
      ∀ J : Block, Path u J → Path J v → ∀ y, J.Has y →
        ∃ l ∈ xs, ∃ r ∈ xs, l ≤ y ∧ y ≤ r := by
  obtain ⟨a, ha, b, hb, ne, u, v, ua, vb, p, spec⟩ := strict_expose ord len
  refine ⟨a, ha, b, hb, ne, u, v, ua, vb, p, ?_⟩
  intro J pj jv y hy
  obtain ⟨l, hl, r, hr, ly, yr⟩ := spec J pj jv y hy
  exact ⟨l, hl, r, hr, Nat.le_of_lt ly, Nat.le_of_lt yr⟩

end Balance_Game.Forest
