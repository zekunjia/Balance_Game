import Std

/-!
# The two forests for the ordinary even game

Physical sites are zero-based. Every dyadic block is a proper block on
a sufficiently large board. Forest ancestry is distinct from inclusion.
-/

namespace Balance_Game.Forest

structure Block where
  h : Nat
  i : Nat
  deriving DecidableEq, Repr

def Block.lo (b : Block) := b.i * 2^b.h
def Block.hi (b : Block) := (b.i + 1) * 2^b.h
def Block.Has (b : Block) (x : Nat) := b.lo ≤ x ∧ x < b.hi
def Block.rank (b : Block) := b.h + 1

/-- A plus child is a right-aligned suffix of the parent's left sibling.
A minus child is a left-aligned prefix of the parent's right sibling. -/
def Child (u v : Block) : Prop :=
  v.h < u.h ∧ ((u.i % 2 = 1 ∧ v.i % 2 = 1 ∧ v.hi = u.lo) ∨
    (u.i % 2 = 0 ∧ v.i % 2 = 0 ∧ v.lo = u.hi))

/-- Inclusive forest path from the upper to the lower payer. -/
inductive Path : Block → Block → Prop
  | refl (u : Block) : Path u u
  | down {u w v : Block} : Child u w → Path w v → Path u v


theorem Block.ext {u v : Block} (h : u.h = v.h) (i : u.i = v.i) : u = v := by
  cases u; cases v; simp_all

theorem Block.width (u : Block) : u.hi = u.lo + 2^u.h := Nat.succ_mul _ _

theorem Block.pos (u : Block) : u.lo < u.hi := by
  rw [u.width]
  exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))

private theorem odd_height_le {i j h k : Nat} (ho : i % 2 = 1)
    (eq : i * 2^h = j * 2^k) : k ≤ h := by
  apply Nat.le_of_not_lt
  intro hk
  obtain ⟨d, hd⟩ : ∃ d, k = d+1+h := ⟨k - h - 1, by omega⟩
  rw [hd, Nat.pow_add, ← Nat.mul_assoc] at eq
  have := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) eq
  rw [Nat.pow_succ, ← Nat.mul_assoc] at this
  omega

theorem Child.parent_unique {u v w : Block} (f : Child u w) (g : Child v w) : u = v := by
  rcases f.2 with ⟨hu,hw,eu⟩ | ⟨hu,hw,eu⟩ <;>
    rcases g.2 with ⟨hv,hw',ev⟩ | ⟨hv,hw',ev⟩
  · have e := eu.symm.trans ev
    unfold Block.lo at e
    have eq := Nat.le_antisymm (odd_height_le hv e.symm) (odd_height_le hu e)
    rw [eq] at e
    exact Block.ext eq (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) e)
  · omega
  · omega
  · have e := eu.symm.trans ev
    unfold Block.hi at e
    have eq := Nat.le_antisymm (odd_height_le (by omega) e.symm) (odd_height_le (by omega) e)
    rw [eq] at e
    exact Block.ext eq (Nat.succ.inj (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) e))

theorem Child.same_height {u v w : Block} (f : Child u v) (g : Child u w)
    (eq : v.h = w.h) : v = w := by
  rcases f.2 with ⟨hu,_,ev⟩ | ⟨hu,_,ev⟩ <;>
    rcases g.2 with ⟨hu',_,ew⟩ | ⟨hu',_,ew⟩
  · have e := ev.trans ew.symm
    unfold Block.hi at e
    rw [eq] at e
    exact Block.ext eq (Nat.succ.inj (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) e))
  · omega
  · omega
  · have e := ev.trans ew.symm
    unfold Block.lo at e
    rw [eq] at e
    exact Block.ext eq (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) e)

theorem Path.height {u v : Block} (p : Path u v) : v.h ≤ u.h := by
  induction p with
  | refl => exact Nat.le_refl _
  | down c _ ih => exact Nat.le_trans ih (Nat.le_of_lt c.1)

theorem Path.trans {u v w : Block} (p : Path u v) (q : Path v w) : Path u w := by
  induction p with
  | refl => exact q
  | down c _ ih => exact .down c (ih q)

theorem Path.cases_bottom {u v : Block} (p : Path u v) :
    u = v ∨ ∃ w, Path u w ∧ Child w v := by
  induction p with
  | refl => exact Or.inl rfl
  | down c _ ih =>
    rcases ih with eq | ⟨w, q, last⟩
    · exact Or.inr ⟨_, .refl _, eq ▸ c⟩
    · exact Or.inr ⟨w, .down c q, last⟩

end Balance_Game.Forest
