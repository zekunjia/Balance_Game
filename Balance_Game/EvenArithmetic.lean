import Balance_Game.EvenRoute

namespace Balance_Game.Bare
open Balance_Game.Forest

/-- An integer is represented using the existing exact rational implementation.
Only integer-valued operations are used on balances. -/
instance : Rep Int := ⟨fun a => rel (a : Rat)⟩

instance (n : Int) : Tr n :=
  ⟨(show Tr (n : Rat) by infer_instance).compiled⟩

instance : Tr (@NatCast.natCast Int _) := by
  obtain ⟨c,h⟩ := (show Tr (@NatCast.natCast Rat _) by infer_instance).un
  refine ⟨c,fun x u hx => ?_⟩
  obtain ⟨v,e,hv⟩ := h x u hx
  exact ⟨v,e,show rel ((x : Int) : Rat) v by rwa [Rat.intCast_natCast]⟩

private theorem viaRat {f : Int → Int → Int} (g : Rat → Rat → Rat) (hg : Tr g)
    (eq : ∀ x y, (f x y : Rat) = g x y) : Tr f := by
  obtain ⟨c,h⟩ := hg.un
  refine ⟨c,fun x u hx => ?_⟩
  obtain ⟨d,e,hd⟩ := h x u hx
  refine ⟨d,e,fun y v hy => ?_⟩
  obtain ⟨w,a,hw⟩ := hd y v hy
  exact ⟨w,a,show rel (f x y : Rat) w by rwa [eq]⟩

instance : Tr (@HAdd.hAdd Int Int Int _) :=
  viaRat _ Fraction.trAddRat Rat.intCast_add
instance : Tr (@HSub.hSub Int Int Int _) :=
  viaRat _ Fraction.trSubRat Rat.intCast_sub
instance : Tr (@HMul.hMul Int Int Int _) :=
  viaRat _ Fraction.trMulRat Rat.intCast_mul

def positiveInt (x : Int) := decide (0 < x)
instance : Tr positiveInt := by
  obtain ⟨c,h⟩ := (show Tr (fun x : Rat => Fraction.blt 0 x) by track).un
  refine ⟨c,fun x u hx => ?_⟩
  rw [show positiveInt x = Fraction.blt 0 x by
    apply Bool.eq_iff_iff.mpr
    simp only [positiveInt, Fraction.blt, decide_eq_true_eq]
    simpa using (Rat.intCast_lt_intCast (a:=0) (b:=x)).symm]
  exact h x u hx

instance : Tr (@eqb Block _) := by
  rw [show @eqb Block _ = fun a b => eqb a.h b.h && eqb a.i b.i by
    funext a b
    apply Bool.eq_iff_iff.mpr
    cases a; cases b; simp [eqb]]
  track

end Balance_Game.Bare
