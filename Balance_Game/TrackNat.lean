import Balance_Game.TrackIter
import Balance_Game.TrackTactic

/-! Natural arithmetic compiled through the tracked primitive recursor.
In particular division is a bounded quotient counter, including divisor zero. -/
namespace Balance_Game.Bare

instance tr_add : Tr Nat.add := by
  have e : Nat.add = fun a n => iter a (fun _ x => Nat.succ x) n := by
    funext a n
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg Nat.succ ih
  exact e.symm ▸ (show Tr (fun a n => iter a (fun _ x => Nat.succ x) n) from by track)

instance tr_sub : Tr Nat.sub := by
  have e : Nat.sub = fun a n => iter a (fun _ x => Nat.pred x) n := by
    funext a n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iter, ← ih]
      change a - (n+1) = Nat.pred (a-n)
      rw [Nat.pred_eq_sub_one, Nat.sub_sub]
  exact e.symm ▸ (show Tr (fun a n => iter a (fun _ x => Nat.pred x) n) from by track)

instance tr_mul : Tr Nat.mul := by
  have e : Nat.mul = fun a n => iter 0 (fun _ x => Nat.add x a) n := by
    funext a n
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (fun x => Nat.add x a) ih
  exact e.symm ▸ (show Tr (fun a n => iter 0 (fun _ x => Nat.add x a) n) from by track)

instance tr_pow : Tr Nat.pow := by
  have e : Nat.pow = fun a n => iter 1 (fun _ x => Nat.mul x a) n := by
    funext a n
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (fun x => Nat.mul x a) ih
  exact e.symm ▸ (show Tr (fun a n => iter 1 (fun _ x => Nat.mul x a) n) from by track)

instance tr_hadd : Tr (@HAdd.hAdd Nat Nat Nat _) := tr_add
instance tr_hsub : Tr (@HSub.hSub Nat Nat Nat _) := tr_sub
instance tr_hmul : Tr (@HMul.hMul Nat Nat Nat _) := tr_mul
instance tr_hpow : Tr (@HPow.hPow Nat Nat Nat _) := tr_pow

example : Tr (fun a b : Nat => a + b) := by track
example : Tr (fun a b : Nat => a - b) := by track
example : Tr (fun a b : Nat => a * b) := by track
example : Tr (fun a b : Nat => a ^ b) := by track

private def zeroTest (n : Nat) := decide (n = 0)

private instance tr_zeroTest : Tr zeroTest :=
  ⟨B (K (bit true)) (K (bit false)),by
    intro n u h
    change u = tag n at h
    subst u
    cases n with
    | zero => exact ⟨_,.left .k,rfl⟩
    | succ n =>
      refine ⟨_,.right .k,?_⟩
      change bit false = bit (zeroTest (n+1))
      simp [zeroTest]⟩

private theorem tr_eq {α : Type} [Rep α] {a b : α} (e : a = b) (h : Tr b) : Tr a :=
  e.symm ▸ h

instance tr_ble : Tr Nat.ble := by
  apply tr_eq (b:=fun a b : Nat => zeroTest (a-b))
  · funext a b
    apply Bool.eq_iff_iff.mpr
    simp [Nat.ble_eq,zeroTest]
    omega
  · track

instance tr_blt : Tr Nat.blt := by
  apply tr_eq (b:=fun a b : Nat => Nat.ble (a+1) b)
  · funext a b
    apply Bool.eq_iff_iff.mpr
    simp [Nat.blt_eq,Nat.ble_eq]
    omega
  · track

instance tr_beq : Tr Nat.beq := by
  apply tr_eq (b:=fun a b : Nat => zeroTest ((a-b) + (b-a)))
  · funext a b
    apply Bool.eq_iff_iff.mpr
    simp [Nat.beq_eq,zeroTest]
    omega
  · track

instance tr_beq_nat : Tr (@BEq.beq Nat _) := by
  apply tr_eq _ tr_beq
  funext a b
  apply Bool.eq_iff_iff.mpr
  simp [Nat.beq_eq]

instance tr_dec_lt : Tr (fun a b : Nat => decide (a < b)) := by
  apply tr_eq _ tr_blt
  funext a b
  apply Bool.eq_iff_iff.mpr
  simp [Nat.blt_eq]

instance tr_dec_le : Tr (fun a b : Nat => decide (a ≤ b)) := by
  apply tr_eq _ tr_ble
  funext a b
  apply Bool.eq_iff_iff.mpr
  simp [Nat.ble_eq]

instance tr_dec_eq : Tr (fun a b : Nat => decide (a = b)) := by
  apply tr_eq _ tr_beq
  funext a b
  apply Bool.eq_iff_iff.mpr
  simp [Nat.beq_eq]

instance tr_min : Tr Nat.min := by
  apply tr_eq (b:=fun a b : Nat => pick (Nat.ble a b) a b)
  · funext a b
    change min a b = _
    simp [pick,Nat.ble_eq]
    split <;> omega
  · track

instance tr_max : Tr Nat.max := by
  apply tr_eq (b:=fun a b : Nat => pick (Nat.ble a b) b a)
  · funext a b
    change max a b = _
    simp [pick,Nat.ble_eq]
    split <;> omega
  · track

instance tr_min_nat : Tr (@Min.min Nat _) := tr_min
instance tr_max_nat : Tr (@Max.max Nat _) := tr_max

private def divStep (d n q : Nat) :=
  pick (zeroTest d) 0 (pick (Nat.ble ((q+1)*d) (n+1)) (q+1) q)

private instance tr_divStep : Tr divStep := by unfold divStep; track

private theorem quotient (d n : Nat) : n / d = iter 0 (divStep d) n := by
  induction n with
  | zero => rw [Nat.zero_div,iter]
  | succ n ih =>
    rw [iter, ← ih]
    by_cases h : d = 0
    · simp [h,divStep,zeroTest,pick]
    have hd : 0 < d := by omega
    have lo := Nat.div_mul_le_self n d
    have hi : n < (n/d+1) * d :=
      (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    simp only [divStep,pick,zeroTest,h,decide_false,Bool.false_eq_true,if_false,Nat.ble_eq]
    split
    · apply Nat.div_eq_of_lt_le (by assumption)
      rw [Nat.succ_mul (n/d+1)]
      omega
    · exact Nat.div_eq_of_lt_le (by omega) (by omega)

instance tr_div : Tr Nat.div := by
  apply tr_eq (b:=fun n d : Nat => iter 0 (divStep d) n)
  · exact funext fun n => funext fun d => quotient d n
  · track

instance tr_hdiv : Tr (@HDiv.hDiv Nat Nat Nat _) := tr_div

instance tr_mod : Tr Nat.mod := by
  apply tr_eq (b:=fun n d : Nat => n - d * (n/d))
  · exact funext fun n => funext fun d => Nat.mod_def n d
  · track

instance tr_hmod : Tr (@HMod.hMod Nat Nat Nat _) := tr_mod

example : Tr (fun a b : Nat => a / b) := by track
example : Tr (fun a b : Nat => a % b) := by track
example : Tr (fun a b : Nat => a == b) := by track
example : Tr (fun a b : Nat => min a b) := by track
example : Tr (fun a b : Nat => max a b) := by track

#print axioms tr_div
#print axioms tr_mod

end Balance_Game.Bare
