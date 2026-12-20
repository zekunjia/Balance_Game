import Std

/-!
# Local cost inequalities for the path strategy (§10)

All computations take place over the rationals; in particular, the
comparison for a decrease and increase uses algebraic bounds for the
positive-part square, without an appeal to calculus or approximation.
-/

namespace Balance_Game.Costs

def U (b z : Rat) := b * (max z 0)^2
def F (B Q s : Rat) := s + (Q / B) * (max (s-B) 0)^2

private theorem positive (z : Rat) : max z 0 = if z ≤ 0 then 0 else z := rfl

private theorem sq_nonneg (z : Rat) : 0 ≤ z^2 := by
  by_cases h : 0 ≤ z
  · have := Rat.mul_nonneg h h
    grind
  · have := Rat.mul_nonneg (a := -z) (b := -z) (by grind) (by grind)
    grind

private theorem sq_mono {z w : Rat} (hz : 0 ≤ z) (zw : z ≤ w) : z^2 ≤ w^2 := by
  have := Rat.mul_le_mul_of_nonneg_left zw hz
  have := Rat.mul_le_mul_of_nonneg_right zw (show 0 ≤ w by grind)
  grind

private theorem positive_mono {z w : Rat} (zw : z ≤ w) :
    (max z 0)^2 ≤ (max w 0)^2 := by
  rw [positive, positive]
  split <;> split <;> apply sq_mono <;> grind

/-- Upper Taylor bound with exact quadratic remainder. -/
private theorem forward (z a : Rat) (ha : 0 ≤ a) :
    (max (z+a) 0)^2 - (max z 0)^2 ≤ (2*max z 0 + a) * a := by
  have bound : max (z+a) 0 ≤ max z 0 + a := by rw [positive, positive]; split <;> split <;> grind
  have nn : 0 ≤ max (z+a) 0 := by rw [positive]; grind
  have := sq_mono nn bound
  grind

/-- Lower Taylor bound, including the case where the interval crosses zero. -/
private theorem backward (z a : Rat) (ha : 0 ≤ a) :
    (2*max z 0 - a)*a ≤ (max z 0)^2 - (max (z-a) 0)^2 := by
  have h : (max (z-a) 0)^2 ≤ (max z 0 - a)^2 := by
    rw [positive, positive]
    split
    · have := sq_nonneg ((if z ≤ 0 then 0 else z)-a)
      grind
    · split <;> grind
  grind

theorem U_mono {b x y : Rat} (hb : 0 ≤ b) (hxy : x ≤ y) : U b x ≤ U b y :=
  Rat.mul_le_mul_of_nonneg_left (positive_mono hxy) hb

theorem U_nonneg {b z : Rat} (hb : 0 ≤ b) : 0 ≤ U b z :=
  Rat.mul_nonneg hb (sq_nonneg _)

/-- Lemma 10.2, endpoint inequalities. The estimate also works for rational z. -/
theorem increments {b A z : Rat} (hb : 0 ≤ b) (hb' : 16*b ≤ 1) (hA : 1 ≤ A) (hz : z ≤ A) :
    let r := U b (z+1)-U b z
    let l := U b z-U b (z-3)
    0 ≤ r ∧ 0 ≤ l ∧ r ≤ 3*b*A ∧ (1 < r → 2*r ≤ l) ∧ r-1 ≤ 1+l := by
  have rh := U_mono hb (show z ≤ z+1 by grind)
  have lh := U_mono hb (show z-3 ≤ z by grind)
  have ru := Rat.mul_le_mul_of_nonneg_left (forward z 1 (by decide)) hb
  have ll := Rat.mul_le_mul_of_nonneg_left (backward z 3 (by decide)) hb
  have upper : max z 0 ≤ A := by rw [positive]; grind
  have := Rat.mul_le_mul_of_nonneg_left upper hb
  have := Rat.mul_le_mul_of_nonneg_left hA hb
  dsimp only [U] at *
  grind

private theorem coefficient {B Q : Rat} (hQ : 1 ≤ Q) (hB : 8*Q ≤ B) :
    0 < Q/B := by
  rw [Rat.lt_div_iff (by grind : 0 < B)]
  grind

theorem F_mono {B Q x y : Rat} (hQ : 1 ≤ Q) (hB : 8*Q ≤ B) (hxy : x ≤ y) :
    F B Q x ≤ F B Q y := by
  have coef := coefficient hQ hB
  have order := positive_mono (show x-B ≤ y-B by grind)
  have := Rat.mul_le_mul_of_nonneg_left order (show 0 ≤ Q/B by grind)
  unfold F
  grind

theorem decrease {B Q s a : Rat} (hQ : 1 ≤ Q) (hB : 8*Q ≤ B) (ha : 0 ≤ a) :
    a ≤ F B Q s - F B Q (s-a) := by
  have coef := coefficient hQ hB
  have order := positive_mono (show s-a-B ≤ s-B by grind)
  have := Rat.mul_le_mul_of_nonneg_left order (show 0 ≤ Q/B by grind)
  unfold F
  grind


private theorem lower {B Q s a : Rat} (hk : 0 ≤ Q/B) (ha : 0 ≤ a) :
    a + Q/B * ((2*max (s-B) 0 - a) * a) ≤ F B Q s - F B Q (s-a) := by
  have h := Rat.mul_le_mul_of_nonneg_left (backward (s-B) a ha) hk
  rw [show s-B-a = s-a-B by grind] at h
  unfold F
  grind

private theorem upper {B Q s a : Rat} (hk : 0 ≤ Q/B) (ha : 0 ≤ a) :
    F B Q (s+a) - F B Q s ≤ a + Q/B * ((2*max (s-B) 0 + a) * a) := by
  have h := Rat.mul_le_mul_of_nonneg_left (forward (s-B) a ha) hk
  rw [show s-B+a = s+a-B by grind] at h
  unfold F
  grind

private theorem low_score {B Q s a : Rat}
    (hQ : 1 ≤ Q) (hB : 8*Q ≤ B) (ha : 1 ≤ a)
    (hd : F B Q s - F B Q (s-a) < Q) : 4*s < 7*B := by
  have small := decrease (s := s) hQ hB (a := a) (by grind)
  have hk : 0 ≤ Q/B := by have := coefficient hQ hB; grind
  have lo := lower (s := s) hk (a := a) (by grind)
  apply Classical.byContradiction
  intro hh
  have zle : s-B ≤ max (s-B) 0 := by rw [positive]; split <;> grind
  have bound : B ≤ 2*max (s-B) 0 - a := by grind
  have := Rat.mul_le_mul_of_nonneg_right bound (show 0 ≤ a by grind)
  have := Rat.mul_le_mul_of_nonneg_left ha (show 0 ≤ B by grind)
  have lw : B ≤ (2*max (s-B) 0 - a) * a := by grind
  have hl := Rat.mul_le_mul_of_nonneg_left lw hk
  rw [Rat.div_mul_cancel (by grind : B ≠ 0)] at hl
  grind

private theorem grow {k Q L R a D : Rat}
    (hk : 0 ≤ k) (hL : 1 ≤ L) (hL2 : L ≤ 2)
    (gap : 6*k*Q*L ≤ R-L)
    (ha : 1 ≤ a) (haD : a ≤ D) (hD : D < Q) :
    k * ((L*a)^2 + L*a^2) ≤ (R-L)*D := by
  have lp : 0 ≤ L := by grind
  have ap : 0 ≤ a := by grind
  have l2 := Rat.mul_le_mul_of_nonneg_right hL2 lp
  have l3 : (L^2 + L) ≤ 6*L := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_right l3 (sq_nonneg a)
  have h2 := Rat.mul_le_mul_of_nonneg_right (show a ≤ Q by grind) ap
  have h3 := Rat.mul_le_mul_of_nonneg_left haD (show 0 ≤ Q by grind)
  have h4 := Rat.mul_le_mul_of_nonneg_left (show a*a ≤ Q*D by grind) lp
  have h5 : (L*a)^2 + L*a^2 ≤ 6*Q*L*D := by grind
  have h6 := Rat.mul_le_mul_of_nonneg_left h5 hk
  have h7 := Rat.mul_le_mul_of_nonneg_right gap (show 0 ≤ D by grind)
  grind

/-- Lemma 10.3. L and R are the old and new transfer multipliers.
The stronger statement does not need an a priori upper bound on s,
a bound on a by s, or nonnegativity of t. -/
theorem comparison_strong {B Q L R s a t : Rat}
    (hQ : 1 ≤ Q) (hB : 8*Q ≤ B) (hL : 1 ≤ L) (hL2 : L ≤ 2)
    (gap : 6*Q^2*L ≤ (R-L)*B) (ha : 1 ≤ a)
    (hd : F B Q s - F B Q (s-a) < Q) (ht : t ≤ s + L*a) :
    t ≤ 2*B ∧ F B Q t - F B Q s ≤ R * (F B Q s - F B Q (s-a)) := by
  have da := decrease (s := s) (a := a) hQ hB (by grind)
  have hk : 0 ≤ Q/B := by have := coefficient hQ hB; grind
  have ap : 0 ≤ a := by grind
  have lp : 0 ≤ L := by grind
  constructor
  · have := low_score hQ hB ha hd
    have := Rat.mul_le_mul_of_nonneg_right hL2 ap
    grind
  · have hn : 0 < B := by grind
    have hgap : 6*(Q/B)*Q*L ≤ R-L := by
      have div : Q/B * B = Q := Rat.div_mul_cancel (by grind)
      have eq : 6*(Q/B)*Q*L * B = 6*Q^2*L := by
        rw [show 6*(Q/B)*Q*L*B = 6*((Q/B)*B)*Q*L by grind, div]
        grind
      apply Classical.byContradiction
      intro neg
      have := Rat.mul_lt_mul_of_pos_right (show R-L < 6*(Q/B)*Q*L by grind) hn
      grind
    have g := grow hk hL hL2 hgap ha da hd
    have tbound := F_mono hQ hB ht
    have hu := upper (s:=s) hk (Rat.mul_nonneg lp ap)
    have hl := Rat.mul_le_mul_of_nonneg_left (lower (s:=s) hk ap) lp
    grind

theorem comparison {B Q L R s a t : Rat}
    (hQ : 1 ≤ Q) (hB : 8*Q ≤ B) (hL : 1 ≤ L) (hL2 : L ≤ 2)
    (gap : 6*Q^2*L ≤ (R-L)*B) (ha : 1 ≤ a) (_has : a ≤ s) (_hs : s ≤ 2*B)
    (hd : F B Q s - F B Q (s-a) < Q) (ht : t ≤ s + L*a) :
    t ≤ 2*B ∧ F B Q t - F B Q s ≤ R * (F B Q s - F B Q (s-a)) :=
  comparison_strong hQ hB hL hL2 gap ha hd ht

end Balance_Game.Costs
