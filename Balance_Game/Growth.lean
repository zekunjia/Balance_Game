import Balance_Game.Price
import Balance_Game.Variation

/-!
## Cancellation of the common price path

Only multipliers strictly below the least common ancestor survive in
a comparison of two prices. A path starts at the node itself; earlier
height slots are filled with the neutral factor 1, so that the variation
bound's inverse tolerances are indexed by the physical heights.
-/
namespace Balance_Game.Growth
open Balance_Game.Balance Balance_Game.Price Balance_Game.Funding Balance_Game.Variation

private theorem lca (n d : Node) :
    ∃ a : Node, n.within a ∧ d.within a ∧
      ∀ v : Node, n.within v → d.within v → a.ht ≤ v.ht := by
  have minimize : ∀ H : Nat, ∀ a : Node, a.ht = H → n.within a → d.within a →
      ∃ b : Node, n.within b ∧ d.within b ∧
        ∀ v : Node, n.within v → d.within v → b.ht ≤ v.ht := by
    intro H
    induction H using Nat.strongRecOn with
    | ind H ih =>
      intro a ha na da
      by_cases e : ∃ v : Node, n.within v ∧ d.within v ∧ v.ht < H
      · obtain ⟨v, nv, dv, lt⟩ := e
        exact ih v.ht lt v rfl nv dv
      · refine ⟨a, na, da, fun v nv dv => ?_⟩
        rw [ha]
        exact Nat.le_of_not_lt (fun lt => e ⟨v,nv,dv,lt⟩)
  let H := max n.hi d.hi
  have inside (u : Node) (h : u.hi ≤ H) : u.within ⟨H,0⟩ := by
    unfold Node.within Node.lo Node.hi at *
    simp only [Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.zero_le, true_and]
    exact Nat.le_trans h (Nat.le_of_lt (width_gt _))
  exact minimize H ⟨H,0⟩ rfl (inside n (Nat.le_max_left _ _)) (inside d (Nat.le_max_right _ _))

private def factors (s : State) (n : Node) (j : Nat) : Rat :=
  if n.ht ≤ j then mult s (atSite j n.lo) else 1

private theorem start (s : State) (n : Node) (h : Nat) (below : h ≤ n.ht) :
    prod (factors s n) h = 1 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [prod, ih (by omega), factors, if_neg (by omega), Rat.mul_one]

private theorem factorization (s : State) (n : Node) (h : Nat) (above : n.ht ≤ h) :
    product s n = product s (atSite h n.lo) * prod (factors s n) h := by
  induction h with
  | zero =>
    rw [start s n 0 (Nat.zero_le _), Rat.mul_one]
    exact congrArg _ (Node.unique n.at_lo (here 0 n.lo) (show n.ht = 0 by omega))
  | succ h ih =>
    by_cases le : n.ht ≤ h
    · have e : parent (atSite h n.lo) = atSite (h+1) n.lo :=
        Node.unique (Node.enlarge (here h n.lo) (up _)) (here (h+1) n.lo) rfl
      rw [ih le, product_eq s (atSite h n.lo), e, prod, factors, if_pos le]
      exact Rat.mul_assoc _ _ _ |>.trans (congrArg _ (Rat.mul_comm _ _))
    · rw [start s n (h+1) (by omega), Rat.mul_one]
      exact congrArg _ (Node.unique n.at_lo (here (h+1) n.lo) (show n.ht = h+1 by omega))

private theorem split_price (s : State) {n a : Node} (na : n.within a) :
    product s n = prod (factors s n) a.ht * product s a := by
  have h := factorization s n a.ht (height na)
  have e : atSite a.ht n.lo = a :=
    Node.unique (here _ _) (Node.enlarge n.at_lo na) rfl
  rw [e, Rat.mul_comm] at h
  exact h

private theorem stablePath (s s' : State) (n d : Node) (H : Nat)
    (least : ∀ v : Node, n.within v → d.within v → H ≤ v.ht)
    (near : ∀ v : Node, n.within v → ¬d.within v →
      Variation.scale v.ht * (mult s v - mult s' v) ≤ 1) :
    Stable (factors s n) (factors s' n) H := by
  constructor
  · intro j _
    unfold factors
    split
    · exact ⟨one _ _, one _ _⟩
    · exact ⟨Rat.le_refl, Rat.le_refl⟩
  · intro j jH
    unfold factors
    split
    · rename_i nj
      have h : n.within (atSite j n.lo) :=
        Node.ancestor nj n.at_lo (here _ _)
      have p := near (atSite j n.lo) h (fun q => Nat.not_le_of_lt jH (least _ h q))
      rw [show (atSite j n.lo).ht = j by rfl] at p
      exact p
    · rw [show (1:Rat) - 1 = 0 by grind, Rat.mul_zero]
      decide

private theorem cancel_ratio {p q c a b t : Rat} (ht : 0 < t) (hq : 0 < q)
    (hp : p = a*t) (hd : q = b*t) : c*a = (c*p/q)*b := by
  have e : c*p/q*q = c*p := Rat.div_mul_cancel (Rat.ne_of_gt hq)
  rw [hd, hp, ←Rat.mul_assoc, ←Rat.mul_assoc] at e
  rw [hd, hp, ←Rat.mul_assoc c a t]
  exact Rat.le_antisymm
    (Rat.le_of_mul_le_mul_right (by rw [e]; exact Rat.le_refl) ht)
    (Rat.le_of_mul_le_mul_right (by rw [e]; exact Rat.le_refl) ht)

private theorem prod_nn (s : State) {n a : Node} (na : n.within a) :
    0 ≤ prod (factors s n) a.ht := by
  apply Rat.le_of_mul_le_mul_right _ (product_pos s a)
  rw [Rat.zero_mul, ←split_price s na]
  exact Rat.le_of_lt (product_pos _ _)

/-- The later relative price is a stable update whenever its old relative
price was at least double the old minimum, and each node belonging to
exactly one path is unmarked in both multiplier directions. -/
theorem update (s s' : State) (n d : Node) (x : Rat)
    (old : 2*x ≤ price s n / product s d)
    (near : ∀ v : Node, ¬(n.within v ↔ d.within v) →
      Variation.scale v.ht * (mult s v - mult s' v) ≤ 1 ∧
      Variation.scale v.ht * (mult s' v - mult s v) ≤ 1) :
    Variation.PriceUpdate x (price s' n / product s' d) := by
  obtain ⟨a,na,da,least⟩ := lca n d
  refine ⟨a.ht, (C n.ht : Rat), factors s n, factors s' n, factors s d, factors s' d,
    Rat.natCast_nonneg, stablePath s s' n d a.ht least ?_,
    stablePath s' s d n a.ht (fun v dv nv => least v nv dv) ?_, ?_, ?_⟩
  · exact fun v nv ndv => (near v (fun h => ndv (h.mp nv))).1
  · exact fun v dv nnv => (near v (fun h => nnv (h.mpr dv))).2
  · rw [cancel_ratio (product_pos s a) (product_pos s d) (split_price s na) (split_price s da)]
    exact Rat.mul_le_mul_of_nonneg_right old (prod_nn s da)
  · exact cancel_ratio (product_pos s' a) (product_pos s' d) (split_price s' na) (split_price s' da)

#print axioms update

end Balance_Game.Growth
