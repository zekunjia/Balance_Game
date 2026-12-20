import Balance_Game.FlowDefs

/-! Direct conservation of the transfer list at every node (§5).
The internal term is a transfer inside a subtree whose two endpoints
do not lie in the same child. Repetitions in the list are counted. -/
namespace Balance_Game.Flow
open Balance_Game.Balance Balance_Game.Price Balance_Game.Funding
set_option exponentiation.threshold 1024

theorem amount_pos (s : State) (d : Node) : 0 < amount s d := by
  have hp : (0 : Rat) < Balance.B := Rat.natCast_pos.mpr (by decide)
  have := price_pos s d
  rw [amount, Rat.lt_div_iff hp]
  grind

private theorem rescale {a b g x : Rat} (hb : 0 < b) (hg : 0 < g) (h : a = b*g) :
    g*(x/a) = x/b := by
  have hp : 0 < a := h.symm ▸ Rat.mul_pos hb hg
  have eq := Rat.div_mul_cancel (a:=x) (Rat.ne_of_gt hp)
  have eq' := Rat.div_mul_cancel (a:=x) (Rat.ne_of_gt hb)
  have up : (g*(x/a))*b = x/b*b := by
    rw [show g*(x/a)*b = (x/a)*(b*g) by grind, ← h, eq, eq']
  exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (show (g*(x/a))*b ≤ (x/b)*b by rw [up]; exact Rat.le_refl) hb)
    (Rat.le_of_mul_le_mul_right (show (x/b)*b ≤ (g*(x/a))*b by rw [up]; exact Rat.le_refl) hb)

theorem scale (s : State) (d v : Node) :
    mult s v * (amount s d / product s v) = amount s d / product s (parent v) :=
  rescale (product_pos s _) (Price.pos s _) (product_eq s v)

theorem parent_L (h j : Nat) : parent (L h j) = ⟨h+1,j⟩ := by
  simp [parent,L]

theorem parent_R (h j : Nat) : parent (R h j) = ⟨h+1,j⟩ := by
  simp [parent,Balance.R]
  omega

theorem branches (x : Node) (h j : Nat) :
    x.within ⟨h+1,j⟩ ↔ x = ⟨h+1,j⟩ ∨ x.within (L h j) ∨ x.within (R h j) := by
  constructor
  · intro hx
    have ht : x.ht ≤ h+1 := height hx
    have has := Node.enlarge x.at_lo hx
    by_cases e : x.ht = h+1
    · exact Or.inl (Node.unique x.at_lo has e)
    rcases (split_has h j x.lo).mp has with l | r
    · exact Or.inr (Or.inl (Node.ancestor (show x.ht ≤ h by omega) x.at_lo l))
    · exact Or.inr (Or.inr (Node.ancestor (show x.ht ≤ h by omega) x.at_lo r))
  · rintro (rfl|l|r)
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · exact Node.trans l (halves h j).1
    · exact Node.trans r (halves h j).2

theorem no_both (x : Node) (h j : Nat) : ¬(x.within (L h j) ∧ x.within (R h j)) := by
  rintro ⟨l,r⟩
  have a := Node.enlarge x.at_lo l
  have b := Node.enlarge x.at_lo r
  have split := (split_geometry h j).2.1
  unfold Node.has at *
  omega

theorem no_child (x : Node) (h j : Nat) (e : x = ⟨h+1,j⟩) :
    ¬ x.within (L h j) ∧ ¬ x.within (R h j) := by
  subst x
  constructor <;> intro bad <;>
    have hi : h+1 ≤ h := height bad <;> omega

def exits (s : State) (d x y v : Node) : Rat :=
  if x.within v ∧ ¬ y.within v then amount s d / product s (parent v) else 0

def stays (s : State) (d x y v : Node) : Rat :=
  if x.within v ∧ y.within v ∧ common x y v = false then amount s d / product s (parent v) else 0

def own (s : State) (d x v : Node) : Rat :=
  if x = v then amount s d / product s v else 0

private theorem leaf_iff (x : Node) (j : Nat) :
    x.within ⟨0,j⟩ ↔ x = ⟨0,j⟩ := by
  constructor
  · intro h
    have hh : x.ht ≤ 0 := height h
    exact Node.unique x.at_lo (Node.enlarge x.at_lo h) (show x.ht = 0 by omega)
  · rintro rfl; exact ⟨Nat.le_refl _,Nat.le_refl _⟩

private theorem split_out (s : State) (d x y v : Node) :
    exits s d x y v + stays s d x y v =
      if x.within v ∧ common x y v = false then amount s d / product s (parent v) else 0 := by
  by_cases xv : x.within v
  · by_cases yv : y.within v
    · simp [exits, stays, xv, yv, Rat.zero_add]
    · have nope : common x y v = false := by
        rcases v with ⟨h,j⟩
        cases h with
        | zero => rfl
        | succ h =>
          rw [branches] at yv
          simp only [common, decide_eq_false_iff_not]
          grind
      simp [exits, stays, xv, yv, nope, Rat.add_zero]
  · simp [exits, stays, xv, Rat.add_zero]

private theorem split_node (s : State) (d x y v : Node) :
    mult s v * (own s d x v + children v (exits s d x y)) =
      exits s d x y v + stays s d x y v := by
  rw [split_out]
  rcases v with ⟨h,j⟩
  cases h with
  | zero =>
    by_cases xv : x = ⟨0,j⟩ <;>
      simp [own, children, xv, leaf_iff, common, Rat.add_zero, Rat.mul_zero, scale]
  | succ h =>
    simp only [own, children, exits, parent_L, parent_R, branches, common]
    by_cases xe : x = ⟨h+1,j⟩
    · obtain ⟨l,r⟩ := no_child _ _ _ xe
      simp [xe] at l r
      subst x
      simp [l,r, Rat.add_zero, scale]
    have apart := no_both x h j
    by_cases l : x.within (L h j)
    · have nr : ¬x.within (R h j) := fun r => apart ⟨l,r⟩
      by_cases yl : y.within (L h j) <;>
        simp [xe, l, nr, yl, Rat.zero_add, Rat.add_zero, Rat.mul_zero, scale]
    by_cases r : x.within (R h j)
    · by_cases yr : y.within (R h j) <;>
        simp [xe, r, l, yr, Rat.zero_add, Rat.add_zero, Rat.mul_zero, scale]
    simp [xe, r, l, Rat.add_zero, Rat.mul_zero]

private theorem swap_common (x y v : Node) : common x y v = common y x v := by
  cases v with
  | mk h j =>
    cases h
    · rfl
    · simp [common, and_comm]

theorem local_send (s : State) (d r v : Node) :
    mult s v * (own s d d v + children v (outflow s d r)) =
      outflow s d r v + internal s d r v :=
  split_node s d d r v

theorem local_receive (s : State) (d r v : Node) :
    mult s v * (own s d r v + children v (inflow s d r)) =
      inflow s d r v + internal s d r v := by
  have swap : stays s d r d v = internal s d r v := by
    rw [stays, internal, swap_common]
    simp [and_left_comm]
  have eq := split_node s d r d v
  rw [swap] at eq
  exact eq

theorem total_cons (x : Node) (xs : List Node) (f : Node → Rat) :
    total (x::xs) f = f x + total xs f := by simp [total]

private theorem total_children (u : Node) (rs : List Node) (v : Node)
    (f : Node → Node → Rat) :
    children v (fun x => total (u::rs) (fun r => f r x)) =
      children v (f u) + children v (fun x => total rs (fun r => f r x)) := by
  cases v with
  | mk h j =>
    cases h <;> simp only [children, total_cons] <;> grind

private theorem plus_flows {g a b c d e f p q : Rat}
    (h : g*(a+b) = c+d) (j : g*(e+f) = p+q) :
    g*(a+e+(b+f)) = c+p+(d+q) := by grind
private theorem factor (g x y : Rat) :
    g * (4*x+4*y) = 4*(g*(x+y)) := by grind

private theorem combine (s : State) (d v : Node) (xs : List Node)
    (f : Node → Node → Rat) (o : Node → Rat)
    (ok : ∀ r, mult s v * (o r + children v (f r)) =
      f r v + internal s d r v) :
    mult s v * (total xs o + children v (fun w => total xs (fun r => f r w))) =
      total xs (fun r => f r v) + total xs (fun r => internal s d r v) := by
  induction xs with
  | nil =>
    rcases v with ⟨h,j⟩
    cases h <;> simp only [total, List.map_nil, List.sum_nil, children, Rat.add_zero, Rat.mul_zero]
  | cons r xs ih =>
    rw [total_children r xs v f, total_cons, total_cons, total_cons]
    exact plus_flows (ok r) ih

private theorem total_const (q : Rat) (xs : List Node) :
    total xs (fun _ => q) = q * xs.length := by
  induction xs with
  | nil => exact (Rat.mul_zero _).symm
  | cons x xs ih =>
    rw [total_cons, ih, List.length_cons, Rat.natCast_add, Rat.natCast_ofNat]
    grind

private theorem total_scale (f : Node → Rat) (xs : List Node) :
    total xs (fun r => 4 * f r) = 4 * total xs f := by
  induction xs with
  | nil => exact (Rat.mul_zero _).symm
  | cons x xs ih =>
    rw [total_cons, ih, total_cons]
    grind

theorem received_eq (s : State) (d r v : Node) :
    received s d r v = 4 * own s d r v := by
  unfold received own
  split <;> grind

theorem receives (s : State) (d v : Node) (xs : List Node) :
    mult s v * (total xs (fun r => received s d r v) +
      4 * children v (fun w => total xs (fun r => inflow s d r w))) =
      4 * (total xs (fun r => inflow s d r v) + total xs (fun r => internal s d r v)) := by
  have e := combine s d v xs (inflow s d) (fun r => own s d r v)
    (fun r => local_receive s d r v)
  simp only [received_eq]
  rw [total_scale, ← e]
  exact factor _ _ _

private theorem pay_div {a b c : Rat} (hb : 0 < b) (hc : 0 < c) :
    (2*(a*b)/c/b)*c = 2*a := by
  have e := Rat.div_mul_cancel (a:=2*(a*b)) (Rat.ne_of_gt hc)
  have f := Rat.div_mul_cancel (a:=2*(a*b)/c) (Rat.ne_of_gt hb)
  have same : (2*(a*b)/c/b)*c*b = 2*a*b := by
    rw [show (2*(a*b)/c/b)*c*b = (2*(a*b)/c/b)*b*c by grind, f, e]
    grind
  exact Rat.le_antisymm
    (Rat.le_of_mul_le_mul_right (by rw [same]; exact Rat.le_refl) hb)
    (Rat.le_of_mul_le_mul_right (by rw [same]; exact Rat.le_refl) hb)

theorem sends (s : State) (d v : Node) (xs : List Node) (len : xs.length = Balance.B) :
    mult s v * (2 * ((C v.ht : Rat) * ((if d = v then 1 else 0 : Nat) : Rat)) +
      children v (fun w => total xs (fun r => outflow s d r w))) =
      total xs (fun r => outflow s d r v) + total xs (fun r => internal s d r v) := by
  have e := combine s d v xs (outflow s d) (fun _ => own s d d v)
    (fun r => local_send s d r v)
  have cost : total xs (fun _ => own s d d v) =
      2 * ((C v.ht : Rat) * ((if d = v then 1 else 0 : Nat) : Rat)) := by
    rw [total_const, len]
    by_cases dv : d = v
    · subst d
      simp only [own, if_true, amount, price, Rat.natCast_ofNat, Rat.mul_one]
      exact pay_div (product_pos s v) (Rat.natCast_pos.mpr (by decide))
    · simp only [own, if_neg dv, Rat.natCast_ofNat, Rat.zero_mul, Rat.mul_zero]
  rw [cost] at e
  exact e

theorem internalNonneg (s : State) (d v : Node) (xs : List Node) :
    0 ≤ total xs (fun r => internal s d r v) := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons r xs ih =>
    rw [total_cons]
    have localCost : 0 ≤ internal s d r v := by
      unfold internal
      split
      · apply Rat.le_of_lt
        rw [Rat.lt_div_iff (product_pos s _), Rat.zero_mul]
        exact amount_pos _ _
      · exact Rat.le_refl
    exact Rat.add_nonneg localCost ih

#print axioms sends
#print axioms receives
#print axioms internalNonneg

end Balance_Game.Flow
