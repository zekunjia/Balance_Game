import Balance_Game.FundingState
import Balance_Game.Window

/-! Root-independent path prices. Divide every path product by that of
leaf zero. This common positive factor cancels in price ratios, including
when the working board grows. -/
namespace Balance_Game.Price
set_option exponentiation.threshold 1024
open Balance_Game.Balance Balance_Game.Funding

def mult (s : State) (u : Node) := multiplier u (s u).S

theorem one (s : State) (v : Node) : 1 ≤ mult s v := by
  apply G_one
  exact (parameters v.ht).rate

private theorem pos_one {a : Rat} (h : 1 ≤ a) : 0 < a := by grind

theorem pos (s : State) (v : Node) : 0 < mult s v :=
  pos_one (one s v)

def spine (s : State) : Nat → Rat
  | 0 => 1
  | h+1 => spine s h / mult s ⟨h,0⟩

def parent (u : Node) : Node := ⟨u.ht+1,u.idx/2⟩
def product (s : State) (u : Node) : Rat :=
  if u.idx = 0 then spine s u.ht
  else product s (parent u) * mult s u
termination_by u.idx
decreasing_by unfold parent; dsimp; omega

theorem product_eq (s : State) (u : Node) :
    product s u = product s (parent u) * mult s u := by
  rw [product]
  split
  · rename_i e
    cases u with
    | mk h i =>
      change i = 0 at e
      subst i
      rw [product,if_pos (show (parent ⟨h,0⟩).idx = 0 by simp [parent])]
      change spine s h = spine s (h+1) * mult s ⟨h,0⟩
      rw [spine, Rat.div_mul_cancel (Rat.ne_of_gt (pos s ⟨h,0⟩))]
  · rfl


theorem spine_pos (s : State) (n : Nat) : 0 < spine s n := by
  induction n with
  | zero => exact (by decide : (0:Rat) < 1)
  | succ n ih =>
    rw [spine, Rat.lt_div_iff (pos s _), Rat.zero_mul]
    exact ih

theorem product_pos (s : State) (v : Node) : 0 < product s v := by
  rw [product]
  split
  · exact spine_pos s _
  · exact Rat.mul_pos (product_pos s (parent v)) (pos s v)
termination_by v.idx
decreasing_by unfold parent; dsimp; omega

theorem height {a b : Node} (e : a.within b) : a.ht ≤ b.ht := by
  unfold Node.within at e
  rw [Node.span,Node.span] at e
  have h : width a.ht ≤ width b.ht := by omega
  have h' := Nat.le_of_mul_le_mul_left h (show 0 < 2 * B by decide)
  apply Nat.le_of_not_lt
  intro bad
  exact Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) bad) h'

theorem up (a : Node) : a.within (parent a) := by
  rcases a with ⟨n,j⟩
  have e := halves n (j/2)
  unfold parent
  dsimp
  rcases (show j = 2*(j/2) ∨ j = 2*(j/2)+1 by omega) with l | r
  · exact (show (⟨n,j⟩ : Node) = L n (j/2) from congrArg (Node.mk n) l) ▸ e.1
  · exact (show (⟨n,j⟩ : Node) = R n (j/2) from congrArg (Node.mk n) r) ▸ e.2

theorem product_mono (s : State) {a b : Node} (h : a.within b) :
    product s b ≤ product s a := by
  have le := height h
  have hb := Node.enlarge a.at_lo h
  by_cases e : a.ht = b.ht
  · rw [Node.unique a.at_lo hb e]
    exact Rat.le_refl
  have h' : (parent a).within b :=
    Node.ancestor (by simp [parent]; omega) (Node.enlarge a.at_lo (up a)) hb
  refine Rat.le_trans (product_mono s h') ?_
  have t := Rat.mul_le_mul_of_nonneg_left (one s a) (Rat.le_of_lt (product_pos s (parent a)))
  rw [Rat.mul_one, ←product_eq] at t
  exact t
termination_by b.ht - a.ht
decreasing_by unfold parent; dsimp; omega

def price (s : State) (v : Node) : Rat := (C v.ht : Rat) * product s v

theorem price_pos (s : State) (v : Node) : 0 < price s v :=
  Rat.mul_pos (Rat.natCast_pos.mpr (Nat.mul_pos (by decide)
    (Nat.pow_pos (Nat.succ_pos v.ht)))) (product_pos s v)


end Balance_Game.Price
