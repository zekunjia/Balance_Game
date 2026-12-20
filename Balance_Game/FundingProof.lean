import Balance_Game.FundingState

namespace Balance_Game.Funding
open Balance_Game.Balance (Node L)

variable {N : Nat} {b : Book} {m : Counts}

private theorem addSavings {a x y p z : Rat} (base : a*x ≤ p) (cost : a*y ≤ z) :
    a*(x+y) ≤ p+z := by grind

theorem Ledger.savings (h : Ledger b m N) (n : Nat) (bd : n ≤ N) (v : Node) :
    (T v.ht : Rat) * b.variation n v ≤ b.pot n v := by
  induction n with
  | zero =>
    rw [(h.empty v).1, (h.empty v).2.1]
    grind
  | succ n ih =>
    have pm := parameters v.ht
    have pay := Balance_Game.Funding.deposit (x:=b.S n v) (z:=b.Z n v) (p:=P v.ht)
      pm.rate pm.tariff pm.deposit pm.r1
    rw [h.variation n (by omega), h.deposit n (by omega)]
    unfold g multiplier
    rw [h.update n (by omega)]
    exact addSavings (ih (by omega)) pay

theorem Ledger.covered (h : Ledger b m N) (n : Nat) (bd : n < N) (v : Node) :
    b.spent (n+1) v ≤ b.pot n v := by
  have := h.savings n (by omega) v
  have := h.variationBound n bd v
  grind

theorem Ledger.solvent (h : Ledger b m N) (n : Nat) (bd : n ≤ N) (v : Node) :
    0 ≤ b.pot n v - b.spent n v := by
  cases n with
  | zero =>
    rw [(h.empty v).1, (h.empty v).2.2]
    grind
  | succ n =>
    have := h.covered n (by omega) v
    have := Rat.mul_nonneg (parameters v.ht).r0 (absR_nonneg (b.Z n v))
    rw [h.deposit n (by omega)]
    grind

private theorem cost_le {bill cash expense balance site kids : Rat}
    (solv : 0 ≤ cash - expense) (bound : site ≤ balance) (hkids : 0 ≤ kids) :
    bill ≤ bill + (cash-expense) + (balance-site) + kids := by grind

theorem Ledger.bill_le (h : Ledger b m N) (n : Nat) (bd : n ≤ N) (v : Node) :
    bill m n v ≤ b.S n v := by
  have nonneg : ∀ w, bill m n w ≤ b.S n w → 0 ≤ credit w (b.S n w) := by
    intro w le
    have cs : 0 ≤ bill m n w := Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
    have := Rat.mul_nonneg (parameters w.ht).rate (square (pos (b.S n w - P w.ht)))
    unfold credit F; grind
  suffices kids : 0 ≤ children v (fun w => credit w (b.S n w)) by
    rw [h.score n (by omega) v]
    exact cost_le (h.solvent n bd v) (h.siteBound n bd v) kids
  -- Bottom-up nonnegative score induction.
  have aux : ∀ l i, 0 ≤ children ⟨l,i⟩ (fun w => credit w (b.S n w)) := by
    intro l
    induction l with
    | zero => intro i; exact Rat.le_refl
    | succ l ih =>
      intro i
      have point (j : Nat) : 0 ≤ credit ⟨l,j⟩ (b.S n ⟨l,j⟩) := by
        apply nonneg
        rw [h.score n bd]
        exact cost_le (h.solvent n bd ⟨l,j⟩) (h.siteBound n bd ⟨l,j⟩) (ih j)
      change 0 ≤ credit ⟨l, 2*i⟩ (b.S n ⟨l,2*i⟩) + credit ⟨l,2*i+1⟩ (b.S n ⟨l,2*i+1⟩)
      have := point (2*i)
      have := point (2*i+1)
      grind
  exact aux v.ht v.idx

private theorem delta_eq {s₁ s₂ f₁ f₂ p₁ p₂ c₁ c₂ q r₁ r₂ k₁ k₂ u z : Rat}
    (h₁ : s₁ = f₁+(p₁-c₁)+(q-r₁)+k₁)
    (h₂ : s₂ = f₂+(p₂-c₂)+(q-r₂)+k₂)
    (dep : p₂ = p₁ + u) (chg : s₂ = s₁ + (z+u)) :
    z = (f₂-f₁) - (c₂-c₁ + (r₂-r₁)) + (k₂-k₁) := by grind

theorem children_sub (v : Node) (x y : Node → Rat) :
    children v (fun w => x w - y w) = children v x - children v y := by
  cases v with
  | mk h i =>
    cases h <;> simp only [children] <;> grind

theorem Ledger.raw (h : Ledger b m N) (n : Nat) (bd : n < N) (v : Node) :
    b.Z n v = added m n v - debit b n v + children v (change b n) := by
  have e := delta_eq (h.score n (by omega) v) (h.score (n+1) (by omega) v) (h.deposit n bd v)
    (z:=b.Z n v) (h.update n bd v)
  rw [← children_sub v] at e
  exact e

private theorem aggregate {a e f d g x y z kids A B internal : Rat}
    (ha : 1 ≤ 2*a) (ha' : a ≤ 1) (he : 1 ≤ e) (he' : e ≤ 4)
    (hg : 1 ≤ g) (hf : 0 ≤ f) (hd : 0 ≤ d) (hi : 0 ≤ internal)
    (raw : z = f - d + kids) (hchildren : kids ≤ a*x-e*y)
    (sent : g*(2*f+x) = A+internal) (paid : g*(d+4*y) = 4*(B+internal)) :
    g*z ≤ a*A - e*B := by
  have sin := Rat.mul_le_mul_of_nonneg_right ha hf
  have pin := Rat.mul_le_mul_of_nonneg_right he' hd
  have cap : 4*z ≤ 4*a*(2*f+x)-e*(d+4*y) := by grind
  have := Rat.mul_le_mul_of_nonneg_left cap (show 0 ≤ g by grind)
  have := Rat.mul_le_mul_of_nonneg_right (show a ≤ e by grind) hi
  have := congrArg (fun q => a*q) sent
  have := congrArg (fun q => e*q) paid
  grind

theorem Ledger.added_nonneg (h : Ledger b m N) (n : Nat) (bd : n < N) (v : Node) :
    0 ≤ added m n v := by
  have le := Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr (h.services n bd v)) (show 0 ≤ (C v.ht : Rat) from Rat.natCast_nonneg)
  unfold added bill
  grind

def Good (b : Book) (n : Nat) (v : Node) :=
  b.S (n+1) v ≤ 2*(P v.ht : Rat) ∧
  change b n v ≤ send (v.ht+1) * b.A n v - recv (v.ht+1) * b.B n v

theorem Ledger.localStep (h : Ledger b m N) (n : Nat) (bd : n < N) (v : Node)
    (old : b.S n v ≤ 2*(P v.ht : Rat))
    (kids : children v (change b n) ≤
      send v.ht * children v (b.A n) - recv v.ht * children v (b.B n)) :
    Good b n v := by
  have pm := parameters v.ht
  obtain ⟨a0,a1,e0,e1,_⟩ := coefficients v.ht
  have gh : 1 ≤ g b n v := G_one pm.rate
  have rwraw := aggregate a0 a1 e0 e1 gh (h.added_nonneg n bd v) (h.charged n bd v)
    (h.internalNonneg n bd v) (h.raw n bd v) kids (h.sends n bd v) (h.receives n bd v)
  have high : rate v.ht * ↑(P v.ht) ≤ g b n v → b.A n v = 0 := by
    rw [rate_spec]
    exact h.expensive n bd v
  have crossing : Flow (P v.ht) (rate v.ht) (b.S n v)
      (send v.ht) (recv v.ht) (b.A n v) (b.B n v) (K v.ht) :=
    ⟨a0, a1, e0, e1, h.outgoing n bd v, h.incoming n bd v, h.crossed n bd v, high⟩
  have res := transfer pm crossing rwraw old
  unfold Good change
  rw [h.update n bd, send, recv]
  exact res

private theorem addBound {a e x y p q u v : Rat}
    (hx : x ≤ a*p - e*u) (hy : y ≤ a*q - e*v) :
    x+y ≤ a*(p+q) - e*(u+v) := by grind

theorem Ledger.propagates (h : Ledger b m N) (n : Nat) (bd : n < N)
    (old : ∀ v : Node, b.S n v ≤ 2*(P v.ht : Rat)) : ∀ v, Good b n v := by
  rintro ⟨l,i⟩
  induction l generalizing i with
  | zero =>
    apply h.localStep n bd _ (old _)
    change (0 : Rat) ≤ send 0 * 0 - recv 0 * 0
    grind
  | succ l ih =>
    apply h.localStep n bd _ (old _)
    exact addBound (ih (2*i)).2 (ih (2*i+1)).2

theorem Ledger.upper (h : Ledger b m N) (n : Nat) (bd : n ≤ N) (v : Node) :
    b.S n v ≤ 2*(P v.ht : Rat) := by
  induction n generalizing v with
  | zero =>
    rw [h.initial v]
    have : 0 ≤ (P v.ht : Rat) := Rat.natCast_nonneg
    grind
  | succ n ih => exact (h.propagates n (by omega) (ih (by omega)) v).1

set_option exponentiation.threshold 512 in
theorem Ledger.count_bound (h : Ledger b m N) (n : Nat) (bd : n ≤ N) (v : Node) :
    m n v * (2^24 * (v.ht+1)^2) ≤ 4*Balance.B*2^v.ht := by
  have le := h.bill_le n bd v
  have u := h.upper n bd v
  have cap : (C v.ht : Rat) * m n v ≤ 2*(P v.ht : Rat) := Rat.le_trans le u
  have nat : C v.ht * m n v ≤ 2*P v.ht :=
    Rat.natCast_le_natCast.mp (by rw [Rat.natCast_mul, Rat.natCast_mul]; exact cap)
  rw [Nat.mul_comm]
  unfold P at nat
  rw [← Nat.mul_assoc, ← Nat.mul_assoc] at nat
  exact nat

theorem Ledger.funded (h : Ledger b m N) (n : Nat) (bd : n ≤ N)
    {s : Balance.Select} {o : Balance.Owner} {ops : List Balance.Op} {x : Nat}
    (eq : ∀ v, m n v = Balance.uses s o (.pay x 0 :: ops) v) :
    Balance.Funded s o ops x := by
  intro v
  rw [← eq v]
  exact h.count_bound n bd v

#print axioms Ledger.funded

variable (I : Nat → Input) (A B W : Entries)

def counts : Counts := fun n v => (process I n v).count

def payload (old : State) (i : Input) (v : Node) :=
  predeposit old i v (children v (fun w => credit w (step old i w).S)) - (old v).S

def book : Book where
  S := fun n v => (process I n v).S
  pot := fun n v => (process I n v).pot
  spent := fun n v => (process I n v).spent
  site := fun n v => (process I n v).site
  variation := fun n v => (process I n v).variation
  Z := fun n v => payload (process I n) (I n) v
  A := A
  B := B
  internal := W

structure Valid (N : Nat) : Prop where
  nonneg : ∀ n, n < N → ∀ v, 0 ≤ (I n).charge v + (I n).site v
  siteBound : ∀ n, n ≤ N → ∀ v, (process I n v).site ≤ principal v
  variationBound : ∀ n, n < N → ∀ v, (process I (n+1) v).spent ≤ (T v.ht : Rat) * (process I n v).variation
  internalNonneg : ∀ n, n < N → ∀ v, 0 ≤ W n v
  outgoing : ∀ n, n < N → ∀ v, 0 ≤ A n v
  incoming : ∀ n, n < N → ∀ v, 0 ≤ B n v
  crossed : ∀ n, n < N → ∀ v, A n v + B n v ≤ (K v.ht : Rat)
  expensive : ∀ n, n < N → ∀ v, (Q v.ht : Rat) ≤ multiplier v (process I n v).S → A n v = 0
  sends : ∀ n, n < N → ∀ v, multiplier v (process I n v).S *
    (2 * ((C v.ht : Rat) * (I n).delta v) + children v (A n)) = A n v + W n v
  receives : ∀ n, n < N → ∀ v, multiplier v (process I n v).S *
    (((I n).charge v + (I n).site v) + 4*children v (B n)) = 4*(B n v + W n v)

theorem debit_eq (n : Nat) (v : Node) :
    debit (book I A B W) n v = (I n).charge v + (I n).site v := by
  simp only [debit, book, process]
  rw [step_spec]
  simp only [adjust]
  grind

theorem added_eq (n : Nat) (v : Node) :
    added (counts I) n v = (C v.ht : Rat) * (I n).delta v := by
  simp only [added, bill, counts, process]
  rw [step_spec]
  simp only [adjust, Rat.natCast_add]
  grind

private theorem onLine {p k : Rat} : F p k p = p := by
  unfold F pos
  split <;> grind

set_option exponentiation.threshold 512 in
theorem init_value (v : Node) :
    principal v + children v (fun w => credit w (initial w).S) = (P v.ht : Rat) := by
  rcases v with ⟨h,j⟩
  cases h with
  | zero =>
    change (P 0 : Rat) + 0 = P 0
    grind
  | succ h =>
    change 0 + (F (P h) (rate h) (P h) + F (P h) (rate h) (P h)) = (P (h+1) : Rat)
    rw [onLine]
    have hh : P (h+1) = P h * 2 := by unfold P; rw [Nat.pow_succ]; simp only [Nat.mul_assoc]
    rw [hh, Rat.natCast_mul, Rat.natCast_ofNat]
    grind

private theorem adjust_eq {a b c d e f z : Rat}
    (hz : z = b+(c-d)+e+f-a) (ρ : Rat) :
    a+bump ρ z = b+(c+ρ*absR z-d)+e+f := by
  unfold bump
  grind

private theorem initAlgebra {p a b : Rat} (h : a+b = p) {c : Rat} :
    p = c*0 + (0-0) + (a-0) + b := by grind

theorem process_score (n : Nat) (v : Node) :
    (process I n v).S = bill (counts I) n v +
      ((process I n v).pot - (process I n v).spent) +
      (principal v - (process I n v).site) +
      children v (fun w => credit w (process I n w).S) := by
  cases n with
  | zero =>
    have init := init_value v
    change (P v.ht : Rat) = (C v.ht : Rat) * 0 + (0-0) + (principal v - 0) +
      children v (fun w => credit w (initial w).S)
    exact initAlgebra init
  | succ n =>
    simp only [process, bill, counts]
    rw [step_spec]
    exact adjust_eq rfl _

theorem Valid.ledger {I A B W} (vld : Valid I A B W N) :
    Ledger (book I A B W) (counts I) N := by
  refine ⟨fun v => rfl, fun v => ⟨rfl, rfl, rfl⟩, fun n _ v => process_score I n v,
    ?_, ?_, ?_, ?_, ?_, vld.siteBound, vld.variationBound,
    vld.internalNonneg, vld.outgoing, vld.incoming, vld.crossed,
    vld.expensive, ?_, ?_⟩
  · intro n _ v
    simp only [book, process]
    rw [step_spec]
    rfl
  · intro n _ v
    simp only [book, g, process]
    rw [step_spec]
    rfl
  · intro n _ v
    simp only [book, process]
    rw [step_spec]
    rfl
  · intro n _ v
    simp only [counts, process]
    rw [step_spec]
    exact Nat.le_add_right _ _
  · intro n bd v
    rw [debit_eq]
    exact vld.nonneg n bd v
  · intro n bd v
    rw [added_eq]
    exact vld.sends n bd v
  · intro n bd v
    rw [debit_eq]
    exact vld.receives n bd v

theorem Valid.funded {I A B W} (vld : Valid I A B W N)
    {s : Balance.Select} {o : Balance.Owner} {ops : List Balance.Op} {x : Nat}
    (eq : ∀ v, (process I N v).count = Balance.uses s o (.pay x 0 :: ops) v) :
    Balance.Funded s o ops x :=
  vld.ledger.funded N (Nat.le_refl _) eq

#print axioms Valid.funded

end Balance_Game.Funding
