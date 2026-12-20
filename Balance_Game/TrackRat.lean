import Balance_Game.TrackNat
import Balance_Game.TrackBool

/-!
## Computations with rational scores

A triple (a,b,d), d positive, denotes (a−b)/d. Neither lowest terms nor
a unique numerator representation is needed. The algorithms below use
only tracked natural arithmetic, and their proofs work for *every*
representation of each argument.
-/
namespace Balance_Game.Bare
namespace Fraction

abbrev Triple := Nat × Nat × Nat

def value (p : Triple) : Rat := Rat.divInt ((p.1 : Int) - p.2.1) p.2.2

def Good (p : Triple) := 0 < p.2.2

instance : Rep Rat :=
  ⟨fun x u => ∃ p : Triple, rel p u ∧ Good p ∧ x = value p⟩

private theorem unary {f : Rat → Rat} (g : Triple → Triple) (tr : Tr g)
    (ok : ∀ p, Good p → Good (g p) ∧ f (value p) = value (g p)) : Tr f := by
  obtain ⟨c,hc⟩ := tr.un
  refine ⟨c,?_⟩
  rintro _ u ⟨p,hp,gp,rfl⟩
  obtain ⟨v,run,hv⟩ := hc p u hp
  exact ⟨v,run,g p,hv,ok p gp⟩

private theorem binary {f : Rat → Rat → Rat} (g : Triple → Triple → Triple) (tr : Tr g)
    (ok : ∀ p q, Good p → Good q → Good (g p q) ∧ f (value p) (value q) = value (g p q)) :
    Tr f := by
  obtain ⟨c,hc⟩ := tr.un
  refine ⟨c,?_⟩
  rintro _ u ⟨p,hp,gp,rfl⟩
  obtain ⟨d,run,hd⟩ := hc p u hp
  refine ⟨d,run,?_⟩
  rintro _ v ⟨q,hq,gq,rfl⟩
  obtain ⟨w,e,hw⟩ := hd q v hq
  exact ⟨w,e,g p q,hw,ok p q gp gq⟩

instance trConstRat (x : Rat) : Tr x := by
  let p : Triple := (x.num.toNat,(-x.num).toNat,x.den)
  have h : Tr p := by unfold p; track
  obtain ⟨u,hu⟩ := h.compiled
  refine ⟨u,p,hu,Nat.pos_of_ne_zero x.den_nz,?_⟩
  simp only [p,value]
  rw [show ((x.num.toNat:Int) - (-x.num).toNat) = x.num by omega,Rat.num_divInt_den]

instance trNatCastRat : Tr (@NatCast.natCast Rat _) := by
  have e : Tr (fun n : Nat => ((n,0,1) : Triple)) := by track
  obtain ⟨c,hc⟩ := e.un
  refine ⟨c,fun n u hu => ?_⟩
  obtain ⟨v,a,b⟩ := hc n u hu
  refine ⟨v,a,(n,0,1),b,Nat.zero_lt_one,?_⟩
  simp only [value,Int.natCast_zero,Int.sub_zero]
  exact (Rat.num_divInt_den (n:Rat)).symm

def swap (p : Triple) : Triple := (p.2.1,p.1,p.2.2)

instance trNegRat : Tr (@Neg.neg Rat _) := by
  apply unary swap (by unfold swap; track)
  intro p hp
  refine ⟨hp,?_⟩
  simp only [swap,value,Rat.neg_divInt,Int.neg_sub]

def sum (p q : Triple) : Triple :=
  (p.1*q.2.2 + q.1*p.2.2, p.2.1*q.2.2 + q.2.1*p.2.2, p.2.2*q.2.2)

instance trAddRat : Tr (@HAdd.hAdd Rat Rat Rat _) := by
  apply binary sum (by unfold sum; track)
  intro p q hp hq
  refine ⟨Nat.mul_pos hp hq,?_⟩
  have tp := Int.ne_of_gt (Int.natCast_pos.mpr hp)
  have tq := Int.ne_of_gt (Int.natCast_pos.mpr hq)
  simp only [value,sum,Rat.divInt_add_divInt _ _ tp tq,Int.natCast_add,Int.natCast_mul]
  congr 1
  grind

def product (p q : Triple) : Triple :=
  (p.1*q.1 + p.2.1*q.2.1, p.1*q.2.1 + p.2.1*q.1, p.2.2*q.2.2)

instance trMulRat : Tr (@HMul.hMul Rat Rat Rat _) := by
  apply binary product (by unfold product; track)
  intro p q hp hq
  refine ⟨Nat.mul_pos hp hq,?_⟩
  simp only [value,product,Rat.divInt_mul_divInt,Int.natCast_add,Int.natCast_mul]
  congr 1
  grind

def reciprocal (p : Triple) : Triple :=
  pick (Nat.blt p.2.1 p.1) (p.2.2,0,p.1-p.2.1)
    (pick (Nat.blt p.1 p.2.1) (0,p.2.2,p.2.1-p.1) (0,0,1))

instance trInvRat : Tr (@Inv.inv Rat _) := by
  apply unary reciprocal (by unfold reciprocal; track)
  rintro ⟨a,b,d⟩ _
  simp only [reciprocal,pick,Nat.blt_eq,Good,value,Rat.inv_divInt]
  split
  · simp only [Int.natCast_zero,Int.sub_zero]
    refine ⟨by omega,?_⟩
    rw [show ((a-b:Nat):Int) = (a:Int)-b by omega]
  · split
    · simp only [Int.natCast_zero,Int.zero_sub]
      refine ⟨by omega,?_⟩
      rw [show (a:Int)-b = -((b-a:Nat):Int) by omega,Rat.divInt_neg']
    · simp only [Int.natCast_zero,Int.sub_zero]
      refine ⟨by omega,?_⟩
      rw [show (a:Int)-b = 0 by omega,Rat.divInt_zero,Rat.zero_divInt]

instance trSubRat : Tr (@HSub.hSub Rat Rat Rat _) := by
  have e : (@HSub.hSub Rat Rat Rat _) = fun x y : Rat => x + -y :=
    funext fun x => funext fun y => Rat.sub_eq_add_neg x y
  rw [e]
  track

instance trDivRat : Tr (@HDiv.hDiv Rat Rat Rat _) := by
  have e : (@HDiv.hDiv Rat Rat Rat _) = fun x y : Rat => x * y⁻¹ := rfl
  rw [e]
  track

instance trPowRat : Tr (@HPow.hPow Rat Nat Rat _) := by
  have e : (@HPow.hPow Rat Nat Rat _) = fun x : Rat => iter 1 (fun _ p => p*x) := by
    funext x n
    induction n with
    | zero => exact Rat.pow_zero _
    | succ n ih =>
      change x^(n+1) = _
      rw [Rat.pow_succ,iter]
      exact congrArg (fun y => y*x) ih
  rw [e]
  track

def nonneg (x : Rat) : Bool := decide (0 ≤ x)

instance trNonneg : Tr nonneg := by
  have tr : Tr (fun p : Triple => Nat.ble p.2.1 p.1) := by track
  obtain ⟨c,hc⟩ := tr.un
  refine ⟨c,?_⟩
  rintro _ u ⟨p,hp,gp,rfl⟩
  obtain ⟨v,a,b⟩ := hc p u hp
  have e : nonneg (value p) = Nat.ble p.2.1 p.1 := by
    apply Bool.eq_iff_iff.mpr
    simp only [nonneg,decide_eq_true_eq,value,Nat.ble_eq,
      Rat.divInt_nonneg_iff_of_pos_right (Int.natCast_pos.mpr gp)]
    omega
  exact ⟨v,a,by rw [e]; exact b⟩

def ble (x y : Rat) := decide (x ≤ y)
def blt (x y : Rat) := decide (x < y)

instance trBle : Tr ble := by
  have e : ble = fun x y : Rat => nonneg (y-x) := by
    funext x y
    simp only [ble,nonneg,Rat.le_iff_sub_nonneg x y]
  rw [e]
  track

instance trBlt : Tr blt := by
  have e : blt = fun x y : Rat => !(ble y x) := by
    funext x y
    apply Bool.eq_iff_iff.mpr
    simp only [blt,ble,decide_eq_true_eq]
    grind
  rw [e]
  track

def beq (x y : Rat) := decide (x = y)

instance trBeq : Tr beq := by
  have e : beq = fun x y : Rat => ble x y && ble y x := by
    funext x y
    apply Bool.eq_iff_iff.mpr
    simp only [beq,ble,decide_eq_true_eq,Bool.and_eq_true]
    exact ⟨fun h => by subst y; exact ⟨Rat.le_refl,Rat.le_refl⟩,fun h => Rat.le_antisymm h.1 h.2⟩
  rw [e]
  track

instance trLE : Tr (fun x y : Rat => decide (x ≤ y)) := trBle
instance trLT : Tr (fun x y : Rat => decide (x < y)) := trBlt
instance trEQ : Tr (fun x y : Rat => decide (x = y)) := trBeq

example : Tr (fun x y : Rat => x + -y - x / y * (x + 1) ^ (2:Nat)) := by track
example : Tr (fun n : Nat => (n : Rat) + (1 / 16)) := by track

instance trBEqRat : Tr (@BEq.beq Rat _) := by
  have e : (@BEq.beq Rat _) = beq := by
    funext x y
    apply Bool.eq_iff_iff.mpr
    simp [beq]
  rw [e]
  exact trBeq

instance trMinRat : Tr (@Min.min Rat _) := by
  have e : (@Min.min Rat _) = fun x y => pick (ble x y) x y := by
    funext x y
    simp [pick,ble]
    rfl
  rw [e]
  track

instance trMaxRat : Tr (@Max.max Rat _) := by
  have e : (@Max.max Rat _) = fun x y => pick (ble x y) y x := by
    funext x y
    simp [pick,ble]
    rfl
  rw [e]
  track

#print axioms trDivRat
#print axioms trLE
#print axioms trPowRat

end Fraction
end Balance_Game.Bare
