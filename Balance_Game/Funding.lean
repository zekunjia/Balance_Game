import Balance_Game.FundingParameters

/-!
Funding sparse requests (§5).  The rate k = Q/P is represented by an exact
rational. Across-subtree amounts A,B are normalized by the old ancestor
multiplier (the product *excluding* this node).
-/
namespace Balance_Game.Funding

def absR (a : Rat) := if a ≤ 0 then -a else a
def pos (a : Rat) := if a ≤ 0 then 0 else a
def F (p k s : Rat) := s + k * pos (s-p)^2
def G (p k s : Rat) := 1 + 2*k*pos (s-p)
def bump (r z : Rat) := z + r*absR z

theorem absR_nonneg (a : Rat) : 0 ≤ absR a := by unfold absR; split <;> grind
theorem absR_lower (a : Rat) : -absR a ≤ a := by unfold absR; split <;> grind
theorem absR_upper (a : Rat) : a ≤ absR a := by unfold absR; split <;> grind
theorem pos_nonneg (a : Rat) : 0 ≤ pos a := by unfold pos; split <;> grind

theorem pos_lip (x y : Rat) : absR (pos x - pos y) ≤ absR (x-y) := by
  unfold absR pos
  repeat' split
  all_goals grind

theorem square (a : Rat) : 0 ≤ a^2 := by
  by_cases h : 0 ≤ a
  · have := Rat.mul_nonneg h h; grind
  · have := Rat.mul_nonneg (a := -a) (b := -a) (by grind) (by grind); grind

theorem sq_mono {a b : Rat} (ha : 0 ≤ a) (le : a ≤ b) : a^2 ≤ b^2 := by
  have := Rat.mul_le_mul_of_nonneg_left le ha
  have := Rat.mul_le_mul_of_nonneg_right le (show 0 ≤ b by grind)
  grind

variable {k p r z x y η κ t : Rat}

theorem G_one (hk : 0 ≤ k) : 1 ≤ G p k x := by
  have := Rat.mul_nonneg hk (pos_nonneg (x-p))
  unfold G
  grind

theorem G_lip (hk : 0 ≤ k) :
    absR (G p k x - G p k y) ≤ 2*k*absR (x-y) := by
  have le := pos_lip (x-p) (y-p)
  rw [show x-p-(y-p)=x-y by grind] at le
  have lp := absR_lower (pos (x-p) - pos (y-p))
  have up := absR_upper (pos (x-p) - pos (y-p))
  have := Rat.mul_le_mul_of_nonneg_left
    (show pos (x-p) - pos (y-p) ≤ absR (x-y) by grind) hk
  have := Rat.mul_le_mul_of_nonneg_left
    (show -(absR (x-y)) ≤ pos (x-p) - pos (y-p) by grind) hk
  unfold G
  rw [absR]
  split <;> grind

theorem F_mono (hk : 0 ≤ k) (le : x ≤ y) : F p k x ≤ F p k y := by
  have hl : pos (x-p) ≤ pos (y-p) := by
    unfold pos; split <;> split <;> grind
  have := Rat.mul_le_mul_of_nonneg_left (sq_mono (pos_nonneg _) hl) hk
  unfold F; grind

theorem taylor (hk : 0 ≤ k) :
    F p k (x+z) - F p k x ≤ G p k x*z + k*z^2 := by
  have e : pos (x+z-p)^2 ≤ pos (x-p)^2 + 2*pos (x-p)*z + z^2 := by
    unfold pos
    have := square z
    have := square (x-p+z)
    have := square (x-p)
    split <;> split
    · grind
    · grind
    · have := Rat.mul_nonneg (a:=p-x) (b:=x+z-p) (by grind) (by grind)
      grind
    · grind
  have := Rat.mul_le_mul_of_nonneg_left e hk
  unfold F G
  grind

theorem bumpMono (hr : 0 ≤ r) (hr1 : r ≤ 1) (le : x ≤ y) :
    bump r x ≤ bump r y := by
  have := Rat.mul_le_mul_of_nonneg_right hr1 (show 0 ≤ y-x by grind)
  have := Rat.mul_le_mul_of_nonneg_left le hr
  unfold bump absR
  split <;> split
  · grind
  · have := Rat.mul_nonneg hr (show 0 ≤ y by grind); grind
  · grind
  · grind

theorem bumpBound (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    absR (bump r z) ≤ 2 * absR z := by
  have := Rat.mul_nonneg hr (absR_nonneg z)
  have := Rat.mul_le_mul_of_nonneg_right hr1 (absR_nonneg z)
  have := absR_lower z
  have := absR_upper z
  unfold bump
  rw [absR]
  split <;> grind

theorem deposit (hk : 0 ≤ k) (ht : 0 ≤ t)
    (defr : r = 4*k*t) (hr1 : r ≤ 1) :
    t * absR (G p k (x + bump r z) - G p k x) ≤ r * absR z := by
  have hr : 0 ≤ r := by have := Rat.mul_nonneg hk ht; grind
  have lip := G_lip (p:=p) (x:=x+bump r z) (y:=x) hk
  rw [show x+bump r z-x=bump r z by grind] at lip
  have := Rat.mul_le_mul_of_nonneg_left (bumpBound (z:=z) hr hr1) hk
  have cost : absR (G p k (x+bump r z)-G p k x) ≤ 4*k*absR z := by grind
  have := Rat.mul_le_mul_of_nonneg_left cost ht
  rw [defr]
  grind

theorem bumpSquare (hr : 0 ≤ r) (hr1 : r ≤ 1) (bound : absR z ≤ 4*κ) :
    bump r z ^ 2 ≤ 16 * κ * absR z := by
  have b := sq_mono (absR_nonneg _) (bumpBound (z:=z) hr hr1)
  have := Rat.mul_le_mul_of_nonneg_right bound (absR_nonneg z)
  have eq : (absR (bump r z))^2 = bump r z ^ 2 := by
    rw [absR]
    split <;> grind
  grind

structure Small (p k t r η κ : Rat) : Prop where
  price : 0 < p
  rate : 0 ≤ k
  tariff : 0 ≤ t
  deposit : r = 4*k*t
  eps : 0 ≤ η
  eps1 : η ≤ 1
  reserve : 8*r ≤ η
  slope : 8*16*k*κ ≤ η
  cap : 16*κ ≤ p
  demand : 0 ≤ κ

theorem Small.r0 (h : Small p k t r η κ) : 0 ≤ r := by
  have := Rat.mul_nonneg h.rate h.tariff
  rw [h.deposit]; grind

theorem Small.r1 (h : Small p k t r η κ) : r ≤ 1 := by
  have := h.eps1
  have := h.reserve
  grind

/-- Equation (5.10) with the quadratic remainder absorbed. -/
theorem cost_bound (h : Small p k t r η κ) (bound : absR z ≤ 4*κ) :
    F p k (x+bump r z) - F p k x ≤
      G p k x*z + η*G p k x*absR z := by
  have tay := taylor (p:=p) (x:=x) (z:=bump r z) h.rate
  have g1 := G_one (x:=x) (p:=p) h.rate
  have bs := Rat.mul_le_mul_of_nonneg_left (bumpSquare h.r0 h.r1 bound) h.rate
  have sp := Rat.mul_le_mul_of_nonneg_right h.slope (absR_nonneg z)
  have gr := Rat.mul_le_mul_of_nonneg_right g1 (absR_nonneg z)
  have ur := Rat.mul_le_mul_of_nonneg_left gr h.eps
  have rsl := Rat.mul_le_mul_of_nonneg_right h.reserve
    (Rat.mul_nonneg (show 0 ≤ G p k x by grind) (absR_nonneg z))
  have := Rat.mul_nonneg h.eps (absR_nonneg z)
  unfold bump at *
  grind

theorem low_score (h : Small p k t r η κ) (small : G p k x < k*p) :
    2*x < 3*p := by
  apply Classical.byContradiction
  intro contra
  have big : p ≤ 2*pos (x-p) := by
    have := h.price
    unfold pos
    split <;> grind
  have := Rat.mul_le_mul_of_nonneg_left big h.rate
  unfold G at small
  grind

variable {a e A B : Rat}

structure Flow (p k x a e A B κ : Rat) : Prop where
  a0 : 1 ≤ 2*a
  a1 : a ≤ 1
  e0 : 1 ≤ e
  e1 : e ≤ 4
  out : 0 ≤ A
  input : 0 ≤ B
  bound : A+B ≤ κ
  high : k*p ≤ G p k x → A = 0

theorem Flow.boundCost (h : Flow p k x a e A B κ) :
    0 ≤ a*A ∧ 0 ≤ e*B ∧ a*A + e*B ≤ 4*κ := by
  have := h.a0
  have := h.e0
  have := Rat.mul_le_mul_of_nonneg_right h.a1 h.out
  have := Rat.mul_le_mul_of_nonneg_right h.e1 h.input
  have := h.bound
  have := h.out
  exact ⟨Rat.mul_nonneg (by grind) h.out, Rat.mul_nonneg (by grind) h.input, by grind⟩

theorem transfer (h : Small p k t r η κ)
    (flow : Flow p k x a e A B κ)
    (raw : G p k x*z ≤ a*A - e*B) (old : x ≤ 2*p) :
    x + bump r z ≤ 2*p ∧
    F p k (x+bump r z) - F p k x ≤ (1+η)*a*A - (1-η)*e*B := by
  obtain ⟨ao, ei, cost⟩ := flow.boundCost
  have g1 := G_one (x:=x) (p:=p) h.rate
  have g0 : 0 ≤ G p k x := by grind
  have kb := h.demand
  let y := if z ≤ -(4*κ) then -(4*κ) else z
  have zy : z ≤ y := by unfold y; split <;> grind
  have lo : -(4*κ) ≤ y := by unfold y; split <;> grind
  have ry : G p k x*y ≤ a*A - e*B := by
    have := Rat.mul_le_mul_of_nonneg_right g1 kb
    unfold y; split <;> grind
  have ab : absR y ≤ 4*κ := by
    rw [absR]
    split
    · grind
    · have := Rat.mul_le_mul_of_nonneg_right g1 (show 0 ≤ y by grind); grind
  have le := bumpMono h.r0 h.r1 zy
  constructor
  · by_cases low : G p k x < k*p
    · have := low_score h low
      have := h.cap
      have := bumpBound (z:=y) h.r0 h.r1
      have := absR_upper (bump r y)
      grind
    · have zero := flow.high (by grind)
      rw [zero, Rat.mul_zero] at raw
      have zn : z ≤ 0 := by
        apply Classical.byContradiction
        intro nope
        have := Rat.mul_le_mul_of_nonneg_right g1 (show 0 ≤ z by grind)
        grind
      have := bumpMono h.r0 h.r1 zn
      have none : bump r 0 = 0 := by unfold bump absR; split <;> grind
      grind
  · have monot := F_mono (p:=p) h.rate
      (show x+bump r z ≤ x+bump r y by grind)
    have upper := cost_bound (x:=x) h ab
    have err : G p k x*y + η*G p k x*absR y ≤ (1+η)*a*A - (1-η)*e*B := by
      have := Rat.mul_nonneg h.eps ao
      have := Rat.mul_nonneg h.eps ei
      rw [absR]
      split
      · have := Rat.mul_le_mul_of_nonneg_left ry (show 0 ≤ 1-η by have := h.eps1; grind)
        grind
      · have := Rat.mul_le_mul_of_nonneg_left ry h.eps
        grind
    grind

def R (h : Nat) := 32*(h+1)^2

/-- The numerical growth comparison in §5, for arbitrary tree height. -/
theorem ninth (h : Nat) : (h+1)^9 ≤ 2^36 * 2^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    change (h+2)^9 ≤ 2^36 * 2^(h+1)
    by_cases small : h+2 ≤ 16
    · have low := Nat.pow_le_pow_left small 9
      have high : 0 < 2^(h+1) := Nat.pow_pos (by decide)
      omega
    have step : 16*(h+2) ≤ 17*(h+1) := by omega
    have raised := Nat.pow_le_pow_left step 9
    rw [Nat.mul_pow, Nat.mul_pow] at raised
    rw [Nat.pow_succ 2 h]
    omega

set_option exponentiation.threshold 512 in
theorem estimate (h : Nat) :
    8*4*Q h*T h*R h ≤ P h ∧
    8*16*Q h*K h*R h ≤ P h ∧
    16*K h ≤ P h := by
  let N := h+1
  have pm : P h = 2^301 * 2^h := by unfold P Balance.B; rfl
  have big := ninth h
  have sq : (h+2)^2 ≤ (2*N)^2 := Nat.pow_le_pow_left (by omega) _
  have fourth : (h+2)^4 ≤ (2*N)^4 := Nat.pow_le_pow_left (by omega) _
  have small : (h+2)^2 ≤ 4*N^9 := by
    have le : N^2 ≤ N^9 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [Nat.mul_pow] at sq; omega
  have medium : N^2 * (h+2)^4 ≤ 16*N^9 := by
    have grow : N^6 ≤ N^9 := Nat.pow_le_pow_right (by omega) (by decide)
    have mul := Nat.mul_le_mul_left (N^2) fourth
    rw [Nat.mul_pow, show N^2 * (2^4 * N^4) = 16*N^6 by grind] at mul
    omega
  have large : N^5 * (h+2)^4 ≤ 16*N^9 := by
    have mul := Nat.mul_le_mul_left (N^5) fourth
    rw [Nat.mul_pow, show N^5 * (2^4 * N^4) = 16*N^9 by grind] at mul
    exact mul
  have term1 : 8*4*Q h*T h*R h = 2^81 * (N^5 * (h+2)^4) := by
    unfold Q T R C; dsimp [N]; grind
  have term2 : 8*16*Q h*K h*R h = 2^65 * (N^2 * (h+2)^4) := by
    unfold Q K R C; dsimp [N]; grind
  have term3 : 16*K h = 2^30 * (h+2)^2 := by
    unfold K C; grind
  rw [term1,term2,term3,pm]
  change N^9 ≤ 2^36 * 2^h at big
  omega

def rate (h : Nat) : Rat := (Q h : Rat) / P h
def eta (h : Nat) : Rat := 1 / R h
def reserve (h : Nat) : Rat := 4 * rate h * T h

set_option exponentiation.threshold 512 in
theorem P_pos (h : Nat) : 0 < (P h : Rat) :=
  Rat.natCast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
    (Nat.pow_pos (by decide)))

theorem R_pos (h : Nat) : 0 < (R h : Rat) :=
  Rat.natCast_pos.mpr (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))

theorem rate_spec (h : Nat) : rate h * (P h : Rat) = Q h :=
  Rat.div_mul_cancel (by have := P_pos h; grind)

theorem eta_spec (h : Nat) : eta h * (R h : Rat) = 1 :=
  Rat.div_mul_cancel (by have := R_pos h; grind)

theorem eta_pos (h : Nat) : 0 < eta h := by
  unfold eta
  rw [Rat.lt_div_iff (R_pos h)]
  grind

theorem parameters (h : Nat) :
    Small (P h) (rate h) (T h) (reserve h) (eta h) (K h) := by
  obtain ⟨h₁,h₂,h₃⟩ := estimate h
  have eq := rate_spec h
  have ep := eta_spec h
  have e0 := eta_pos h
  have p0 := P_pos h
  have r0 := R_pos h
  have prod := Rat.mul_pos p0 r0
  have er : eta h * ((P h : Rat) * R h) = P h := by
    rw [show eta h * ((P h : Rat)*R h) = eta h*R h*P h by grind, ep]
    grind
  constructor
  · exact p0
  · unfold rate
    apply Rat.le_of_mul_le_mul_right _ p0
    rw [Rat.div_mul_cancel (by grind)]
    have : 0 ≤ (Q h : Rat) := Rat.natCast_nonneg
    grind
  · exact Rat.natCast_nonneg
  · rfl
  · grind
  · apply Rat.le_of_mul_le_mul_right _ r0
    have one : (1 : Rat) ≤ R h :=
      Rat.natCast_le_natCast.mpr (show 1 ≤ R h from Rat.natCast_pos.mp r0)
    grind
  · apply Rat.le_of_mul_le_mul_right _ prod
    rw [er, reserve]
    have cc := Rat.natCast_le_natCast.mpr h₁
    simp only [Rat.natCast_mul, Rat.natCast_ofNat] at cc
    rw [show 8 * (4 * rate h * T h) * ((P h : Rat)*R h) =
      8 * 4 * (rate h*P h) * T h * R h by grind, eq]
    exact cc
  · apply Rat.le_of_mul_le_mul_right _ prod
    rw [er]
    have cc := Rat.natCast_le_natCast.mpr h₂
    simp only [Rat.natCast_mul, Rat.natCast_ofNat] at cc
    rw [show 8*16*rate h*K h*((P h : Rat)*R h) =
      8*16*(rate h*P h)*K h*R h by grind, eq]
    exact cc
  · have cc := Rat.natCast_le_natCast.mpr h₃
    simpa only [Rat.natCast_mul, Rat.natCast_ofNat] using cc
  · exact Rat.natCast_nonneg

def fee : Nat → Rat
  | 0 => 0
  | h+1 => fee h + eta h

theorem eta_denom (h : Nat) : eta h * 32 * (h+1 : Rat) * (h+1 : Rat) = 1 := by
  have eq := eta_spec h
  unfold R at eq
  simp only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_add, Rat.natCast_ofNat] at eq
  grind

theorem tail_bound {h : Nat} (hh : 0 < h) : (32*fee h - 2)*(h : Rat) ≤ -1 := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases case0 : h = 0
    · subst h; decide +kernel
    have hp := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero case0)
    have prev := ih (by omega)
    have ep := eta_pos h
    have denom := eta_denom h
    have extra := Rat.mul_nonneg (show 0 ≤ eta h by grind)
      (show 0 ≤ (h : Rat)+1 by grind)
    have step := Rat.mul_le_mul_of_nonneg_right prev (show 0 ≤ (h : Rat)+1 by grind)
    rw [fee, show ((h+1:Nat):Rat) = (h:Rat)+1 from Rat.natCast_add h 1]
    apply Rat.le_of_mul_le_mul_right _ hp
    grind

theorem fee_cap (h : Nat) : 32*fee h ≤ 2 := by
  by_cases zero : h = 0
  · subst h; decide +kernel
  have hp := Nat.pos_of_ne_zero zero
  have pos := Rat.natCast_pos.mpr hp
  have low := tail_bound hp
  apply Rat.le_of_mul_le_mul_right _ pos
  grind

/-- The coefficients *before* height h; these start at a_{-1}, e_{-1}. -/
def send : Nat → Rat
  | 0 => 1/2
  | h+1 => (1 + eta h) * send h
def recv : Nat → Rat
  | 0 => 4
  | h+1 => (1 - eta h) * recv h

theorem coefficients (h : Nat) :
    1 ≤ 2 * send h ∧ send h ≤ 1 ∧ 1 ≤ recv h ∧ recv h ≤ 4 ∧
    2*send h ≤ 1 + 2*fee h ∧ 4 - 4*fee h ≤ recv h := by
  induction h with
  | zero => decide +kernel
  | succ h ih =>
    have ep := eta_pos h
    have c := fee_cap (h+1)
    have s1 := Rat.mul_le_mul_of_nonneg_left ih.2.1 (show 0 ≤ eta h by grind)
    have e1 := Rat.mul_le_mul_of_nonneg_left ih.2.2.2.1 (show 0 ≤ eta h by grind)
    have s2 := Rat.mul_nonneg (show 0 ≤ eta h by grind) (show 0 ≤ send h by grind)
    have e2 := Rat.mul_nonneg (show 0 ≤ eta h by grind) (show 0 ≤ recv h by grind)
    rw [fee] at c
    rw [send, recv, fee]
    grind
