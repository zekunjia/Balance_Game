import Balance_Game.Parameters

/-!
# Numerical certificates at every height (§§10–11)

The powers of 2 are exact. Height h has rank h+1; all rational divisions
below have strictly positive denominator.
-/

namespace Balance_Game.Rank

private theorem le_mul_cancel {x y z : Rat} (hz : 0 < z)
    (h : x * z ≤ y * z) : x ≤ y := by
  apply Classical.byContradiction
  intro neg
  have := Rat.mul_lt_mul_of_pos_right (show y < x by grind) hz
  grind

private theorem pp (h : Nat) : 1 ≤ (h:Rat) + 1 := by
  have := Rat.natCast_nonneg (a := h)
  grind

private theorem sqpos {x : Rat} (h : 1 ≤ x) : 1 ≤ x^2 := by
  have := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ x by grind)
  grind

private theorem cube {x : Rat} (h : 1 ≤ x) : 1 ≤ x^3 := by
  have := sqpos h
  have := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ x^2 by grind)
  grind

private theorem growing {x : Rat} (h : 1 ≤ x) :
    1 ≤ x^2 ∧ x^2 ≤ x^5 ∧ x^5 ≤ x^7 := by
  have sq := sqpos h
  have cb := cube h
  have h5 := Rat.mul_le_mul_of_nonneg_left cb (show 0 ≤ x^2 by grind)
  have h7 := Rat.mul_le_mul_of_nonneg_left sq (show 0 ≤ x^5 by grind)
  grind

private theorem nat_P (h : Nat) : 2^72 * (h+1)^7 ≤ Transfer.tickets * 2^h := by
  unfold Transfer.tickets
  induction h with
  | zero => decide
  | succ h ih =>
    by_cases small : h+2 ≤ 16
    · have bat := Nat.pow_le_pow_left (show h+1+1 ≤ 16 from small) 7
      have pos : 0 < 2^(h+1) := Nat.pow_pos (by decide)
      omega
    · have scale : 16 * (h+1+1) ≤ 17 * (h+1) := by omega
      have step := Nat.pow_le_pow_left scale 7
      rw [Nat.mul_pow, Nat.mul_pow] at step
      have db : (h+1+1)^7 ≤ 2*(h+1)^7 := by omega
      rw [Nat.pow_succ 2 h]
      omega

theorem P_large (h : Nat) : 2^72 * ((h:Rat)+1)^7 ≤ P h := by
  have := Rat.natCast_le_natCast.mpr (nat_P h)
  simpa only [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_pow, Rat.natCast_ofNat, P] using this

theorem P_pos (h : Nat) : 0 < P h := by
  have := growing (pp h)
  have := P_large h
  grind

theorem B_nonneg (h : Nat) : 0 ≤ B h := by
  have := pp h
  have := P_pos h
  exact Rat.mul_nonneg (by grind) (by grind)

theorem c_nonneg (h : Nat) : 0 ≤ c h := by
  have := cube (pp h)
  unfold c
  grind

theorem Q_one (h : Nat) : 1 ≤ Q h := by
  have := cube (pp h)
  unfold Q
  grind

theorem B_large (h : Nat) : 24 * ((h:Rat)+1)^2 * Q h ^ 2 ≤ B h := by
  have n := pp h
  have g := growing n
  have low := Rat.mul_le_mul_of_nonneg_left (P_large h) (show 0 ≤ (h:Rat)+1 by grind)
  have p := Rat.mul_nonneg (show 0 ≤ (h:Rat)+1 by grind) (show 0 ≤ ((h:Rat)+1)^7 by grind)
  unfold B Q
  grind

theorem B_Q (h : Nat) : 8 * Q h ≤ B h := by
  have q := Q_one h
  have sq := sqpos (pp h)
  have := Rat.mul_le_mul_of_nonneg_right q (show 0 ≤ Q h by grind)
  have := Rat.mul_le_mul_of_nonneg_right sq (show 0 ≤ Q h ^ 2 by grind)
  have := B_large h
  grind

theorem A_rel (h : Nat) : A h * (16 * ((h:Rat)+1)^2) = P h := by
  have := sqpos (pp h)
  exact Rat.div_mul_cancel (by grind)

theorem A_one (h : Nat) : 1 ≤ A h := by
  have := growing (pp h)
  have := P_large h
  have := A_rel h
  exact le_mul_cancel (z := 16 * ((h:Rat)+1)^2) (by grind) (by grind)

theorem b_rel (h : Nat) : b h * (A h)^2 = 2 * B h := by
  have := sqpos (A_one h)
  exact Rat.div_mul_cancel (by grind)

theorem b_nonneg (h : Nat) : 0 ≤ b h := by
  have := B_nonneg h
  have := b_rel h
  have := sqpos (A_one h)
  exact le_mul_cancel (z := A h ^ 2) (by grind) (by grind)

theorem c_rel (h : Nat) : c h * A h = 8 * B h := by
  have := congrArg (fun x => 8*((h:Rat)+1)*x) (A_rel h)
  dsimp only at this
  unfold c B
  grind

theorem bA (h : Nat) : 4 * b h * A h = c h := by
  have := A_one h
  have := b_rel h
  have := c_rel h
  apply Rat.le_antisymm <;> exact le_mul_cancel (z := A h) (by grind) (by grind)

theorem b_bound (h : Nat) : 16 * b h ≤ 1 := by
  have := A_one h
  have := growing (pp h)
  have := P_large h
  have := A_rel h
  have le : 4 * c h ≤ A h := by
    apply le_mul_cancel (z := 16 * ((h:Rat)+1)^2) (by grind)
    unfold c
    grind
  have := bA h
  exact le_mul_cancel (z := A h) (by grind) (by grind)


theorem prior_bounds (h : Nat) : 1 ≤ Rprior h ∧ Rprior h ≤ 2 := by
  have hh := pp h
  have eq : 1 / ((h:Rat) + 1) * ((h:Rat) + 1) = 1 :=
    Rat.div_mul_cancel (by grind)
  unfold Rprior
  constructor <;> exact le_mul_cancel (z := ((h:Rat) + 1)) (by grind) (by grind)

theorem R_bounds (h : Nat) : 1 ≤ R h ∧ R h ≤ 2 := prior_bounds (h+1)

theorem R_mono {j h : Nat} (lt : j < h) : R j ≤ Rprior h := by
  have a := pp (j+1)
  have b := pp h
  have hle := Rat.natCast_le_natCast.mpr (show j+1 ≤ h from lt)
  have hn : (0:Rat) < ((h:Rat)+1) := by grind
  have he : (1:Rat) / ((h:Rat)+1) * ((h:Rat)+1) = 1 := Rat.div_mul_cancel (by grind)
  have he' : (1:Rat) / (((j+1:Nat):Rat)+1) * (((j+1:Nat):Rat)+1) = 1 :=
    Rat.div_mul_cancel (by grind)
  have hp : 0 < (1:Rat) / ((h:Rat)+1) := by rw [Rat.lt_div_iff hn]; grind
  have hm := Rat.mul_le_mul_of_nonneg_left
    (show ((j+1:Nat):Rat) + 1 ≤ (h:Rat) + 1 by grind)
    (show 0 ≤ (1:Rat)/((h:Rat)+1) by grind)
  unfold R Rprior
  exact le_mul_cancel (z := ((j+1:Nat):Rat)+1) (by grind) (by grind)

theorem gap (h : Nat) :
    6 * Q h ^ 2 * Rprior h ≤ (R h - Rprior h) * B h := by
  let n : Rat := (h:Rat)+1
  have n1 : 1 ≤ n := pp h
  have ne : n ≠ 0 := by grind
  have ne' : n+1 ≠ 0 := by grind
  have e := Rat.div_mul_cancel (a := 1) ne
  have e' := Rat.div_mul_cancel (a := 1) ne'
  have key : (R h - Rprior h) * (n*(n+1)) = 1 := by
    have eq : R h = 2 - 1 / (n+1) := by
      unfold R Rprior n
      rw [Rat.natCast_add, Rat.natCast_ofNat]
    rw [eq, show Rprior h = 2 - 1/n from rfl]
    have eq1 := congrArg (fun x => x * (n+1)) e
    have eq2 := congrArg (fun x => x * n) e'
    dsimp only at eq1 eq2
    grind
  have gapB := congrArg (fun x => x * B h) key
  dsimp only at gapB
  have qpos := sqpos (Q_one h)
  have R2 := (prior_bounds h).2
  have npos := sqpos n1
  have n2 := Rat.mul_le_mul_of_nonneg_left n1 (show 0 ≤ n by grind)
  have nn : 0 < n * (n+1) := by grind
  have hp := Rat.mul_le_mul_of_nonneg_right R2 (show 0 ≤ n*(n+1) by grind)
  have mult := Rat.mul_le_mul_of_nonneg_right (show Rprior h * (n*(n+1)) ≤ 4*n^2 by grind)
    (show 0 ≤ Q h ^ 2 by grind)
  have hb : 24 * n^2 * Q h ^ 2 ≤ B h := B_large h
  apply le_mul_cancel nn
  grind

theorem U_mono (h : Nat) {x y : Rat} (hxy : x ≤ y) : U h x ≤ U h y :=
  Costs.U_mono (b_nonneg h) hxy

theorem U_nonneg (h : Nat) {z : Rat} : 0 ≤ U h z := Costs.U_nonneg (b_nonneg h)

theorem U_zero (h : Nat) : U h 0 = 0 := by
  unfold U Costs.U
  rw [show max (0:Rat) 0 = 0 by decide]
  grind

theorem F_mono (h : Nat) {x y : Rat} (hxy : x ≤ y) : F h x ≤ F h y :=
  Costs.F_mono (Q_one h) (B_Q h) hxy

theorem F_id (h : Nat) {s : Rat} (hs : s ≤ B h) : F h s = s := by
  unfold F Costs.F
  have he : max (s - B h) 0 = 0 := if_pos (by grind : s-B h ≤ 0)
  rw [he]
  grind

theorem F_B (h : Nat) : F h (B h) = B h := F_id h (by grind)

theorem F_nonneg (h : Nat) {s : Rat} (hs : 0 ≤ s) : 0 ≤ F h s := by
  have := F_mono h hs
  rwa [F_id h (B_nonneg h)] at this

theorem decrease (h : Nat) {s a : Rat} (ha : 0 ≤ a) : a ≤ F h s - F h (s-a) :=
  Costs.decrease (Q_one h) (B_Q h) ha

theorem comparison (h : Nat) {s a t : Rat} (ha : 1 ≤ a)
    (hd : F h s - F h (s-a) < Q h) (ht : t ≤ s + Rprior h * a) :
    t ≤ 2 * B h ∧ F h t - F h s ≤ R h * (F h s - F h (s-a)) :=
  Costs.comparison_strong (Q_one h) (B_Q h) (prior_bounds h).1 (prior_bounds h).2
    (gap h) ha hd ht

theorem increments (h : Nat) {z : Rat} (hz : z ≤ A h) :
    let r := U h (z+1)-U h z
    let l := U h z-U h (z-3)
    0 ≤ r ∧ 0 ≤ l ∧ r ≤ c h ∧ (1 < r → 2*r ≤ l) ∧ r-1 ≤ 1+l := by
  obtain ⟨hr, hl, hu, hh, hr'⟩ :=
    Costs.increments (b_nonneg h) (b_bound h) (A_one h) hz
  refine ⟨hr, hl, ?_, hh, hr'⟩
  have := bA h
  have := c_nonneg h
  unfold U
  grind

theorem internal_bound {h : Nat} {i : Rat} (hi : c h * i ≤ 2*B h) :
    i ≤ A h / 4 := by
  have cp : 0 < c h := by have := cube (pp h); unfold c; grind
  have rel := c_rel h
  have eq : A h / 4 * 4 = A h := Rat.div_mul_cancel (by decide)
  have := congrArg (fun x => c h * x) eq
  dsimp only at this
  apply le_mul_cancel cp
  grind

theorem score_bound {h : Nat} {z : Rat} (hz : U h z ≤ 2*B h) : z ≤ A h := by
  have bp : 0 < b h := by
    have h1 := b_nonneg h
    have h2 := bA h
    have cp : 0 < c h := by have := cube (pp h); unfold c; grind
    by_cases eq : b h = 0
    · rw [eq] at h2; grind
    · grind
  have hA := A_one h
  have ba := b_rel h
  apply Classical.byContradiction
  intro neg
  have hi : A h < z := by grind
  have := Rat.mul_lt_mul_of_pos_left hi (show 0 < A h by grind)
  have := Rat.mul_lt_mul_of_pos_right hi (show 0 < z by grind)
  have := Rat.mul_lt_mul_of_pos_left (show (A h)^2 < z^2 by grind) bp
  unfold U Costs.U at hz
  rw [show max z 0 = z from if_neg (by grind : ¬z ≤ 0)] at hz
  grind


/-- Converting the rational service allowance into the integer wallet. -/
theorem floor_int (h : Nat) {z : Int} (hz : (z : Rat) ≤ 4 * A h) :
    z ≤ (Rounding.allowance h : Int) := by
  by_cases nn : 0 ≤ z
  · have hc : (z.toNat : Rat) ≤ 4*A h := by
      rw [← Rat.intCast_natCast, Int.toNat_of_nonneg nn]
      exact hz
    have sq := sqpos (pp h)
    have mul := Rat.mul_le_mul_of_nonneg_right hc
      (show 0 ≤ 4*((h:Rat)+1)^2 by grind)
    have rel := A_rel h
    have bound : z.toNat ≤ Rounding.allowance h := by
      unfold Rounding.allowance
      apply (Nat.le_div_iff_mul_le (by exact Nat.mul_pos (by omega) (by omega))).mpr
      apply Rat.natCast_le_natCast.mp
      change ((z.toNat * (4 * (h+1) * (h+1)) : Nat) : Rat) ≤ P h
      simp only [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat]
      grind
    omega
  · omega

theorem allowance_floor {h m d : Nat} (hm : (4:Rat)*m ≤ 3*d + 4*A h) :
    4*m ≤ 3*d + Rounding.allowance h := by
  have aux : (((4:Int)*m - 3*d : Int) : Rat) ≤ 4*A h := by
    simp only [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_ofNat, Rat.intCast_natCast]
    grind
  have := floor_int h aux
  omega

theorem nonsmall {h j : Nat} (hn : ¬ Small h j) : c h ≤ Q j := by
  unfold Small at hn
  have bound : h + 1 ≤ 64 * (j + 1) := by omega
  have pow := Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_left bound 3)
  simp only [Rat.natCast_pow, Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat] at pow
  have cb := cube (pp j)
  unfold c Q
  grind

theorem P_succ (h : Nat) : P (h+1) = 2*P h := by
  unfold P
  rw [Nat.pow_succ, ← Nat.mul_assoc, Rat.natCast_mul, Rat.natCast_ofNat]
  grind

/-- Lemma 10.5: one child of each smaller height. -/
theorem total_B (h : Nat) : P h + total B h ≤ B h := by
  induction h with
  | zero => unfold B; rw [total, Rat.natCast_ofNat]; grind
  | succ h ih =>
    rw [total]
    have p := P_pos h
    unfold B at *
    rw [Rat.natCast_add, Rat.natCast_ofNat, P_succ]
    grind

private theorem small_power (h : Nat) (hh : 63 ≤ h) :
    64 * (h+1)^3 * 2^(h/2) ≤ 2^h := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    by_cases base : h ≤ 64
    · have : h = 63 ∨ h = 64 := by omega
      rcases this with eq | eq <;> subst h <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k, h = k+2 := ⟨h-2, by omega⟩
      have ih' := ih k (by omega) (by omega)
      have ratio := Nat.pow_le_pow_left
        (show 64*(k+2+1) ≤ 66*(k+1) by omega) 3
      rw [Nat.mul_pow, Nat.mul_pow] at ratio
      have cube' : (k+2+1)^3 ≤ 2*(k+1)^3 := by omega
      have step := Nat.mul_le_mul_right (2^(k/2)) cube'
      rw [show (k+2)/2 = k/2 + 1 by omega, Nat.pow_succ 2 (k/2), Nat.pow_add 2 k 2]
      simp only [Nat.mul_assoc] at *
      rw [Nat.mul_comm (2^(k/2)) 2, ← Nat.mul_assoc ((k+2+1)^3) 2, Nat.mul_comm _ 2,
        Nat.mul_assoc]
      omega

private theorem small_total (h : Nat) (hh : 63 ≤ h) :
    B (h/2) ≤ A h / 4 := by
  have bound := Nat.mul_le_mul_right Transfer.tickets (small_power h hh)
  have rearrange : 64 * (h+1)^3 * (Transfer.tickets * 2^(h/2))
      ≤ Transfer.tickets * 2^h := by
    rw [Nat.mul_comm Transfer.tickets, ← Nat.mul_assoc, Nat.mul_comm _ (2^h)]
    exact bound
  have power : 64 * ((h:Rat)+1)^3 * P (h/2) ≤ P h := by
    have := Rat.natCast_le_natCast.mpr rearrange
    simpa only [P, Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat,
      Rat.natCast_pow] using this
  have hhalf := Rat.natCast_le_natCast.mpr (show h/2 ≤ h by omega)
  have p := P_pos (h/2)
  have sq := sqpos (pp h)
  have bnd : B (h/2) ≤ ((h:Rat)+1)*P (h/2) := by
    exact Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
  have scale := Rat.mul_le_mul_of_nonneg_right bnd
    (show 0 ≤ 64*((h:Rat)+1)^2 by grind)
  have rel := A_rel h
  have div : A h / 4 * 4 = A h := Rat.div_mul_cancel (by decide)
  have lift := congrArg (fun x => x * (16 * ((h:Rat)+1)^2)) div
  dsimp only at lift
  apply le_mul_cancel (z := 64*((h:Rat)+1)^2) (by grind)
  grind

private theorem partial_small (h m : Nat) :
    total (fun j => if Small h j then B j else 0) m =
      if 63 ≤ h then total B (min m (h/2)) else 0 := by
  by_cases hh : 63 ≤ h
  · rw [if_pos hh]
    induction m with
    | zero => simp [total]
    | succ m ih =>
      rw [total, ih]
      by_cases sm : m < h/2
      · rw [if_pos (by unfold Small; omega), Nat.min_eq_left (by omega),
          Nat.min_eq_left (by omega), total]
      · rw [if_neg (by unfold Small; omega), Nat.min_eq_right (by omega),
          Nat.min_eq_right (by omega)]
        grind
  · rw [if_neg hh]
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [total, ih, if_neg (by unfold Small; omega)]
      grind

theorem total_small (h : Nat) :
    total (fun j => if Small h j then B j else 0) h ≤ A h/4 := by
  rw [partial_small, Nat.min_eq_right (by omega)]
  split
  · rename_i hh
    have := total_B (h/2)
    have := P_pos (h/2)
    have := small_total h hh
    grind
  · have := A_one h
    have div : A h / 4 * 4 = A h := Rat.div_mul_cancel (by decide)
    grind

end Balance_Game.Rank
