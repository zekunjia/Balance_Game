import Balance_Game.Universal

/-! ## Independence of the choice of optimal machines

The relative complexity order needs one additive simulation constant.
In the two absolute orders the subtrahend varies as well, so we use
both directions of domination even for a one-way transfer of a bound.
Neither the target stream class nor the witnesses need to change.
-/

namespace Balance_Game.Machine
open Balance_Game.Degrees

def Dominates (K L : Costs) :=
  ∀ r : Order, ∃ c, ∀ x y, Compiler.cost K r x y ≤ Compiler.cost L r x y + c

variable {K L : Costs}

theorem moveBelow (kl : Dominates K L) (lk : Dominates L K)
    {r : Order} {X Y : Family} (bound : Below K r X Y) : Below L r X Y := by
  obtain ⟨a,ha⟩ := lk r
  obtain ⟨b,hb⟩ := kl r
  obtain ⟨d,hd⟩ := bound
  refine ⟨d+a+b, fun n => ?_⟩
  have up := ha (X n) (Y n)
  have down := hb (Y n) (X n)
  have old := hd n
  cases r <;> simp only [Compiler.cost,gap] at * <;> omega

theorem below_iff (kl : Dominates K L) (lk : Dominates L K)
    (r : Order) (X Y : Family) : Below K r X Y ↔ Below L r X Y :=
  ⟨moveBelow kl lk,moveBelow lk kl⟩

theorem strict_iff (kl : Dominates K L) (lk : Dominates L K)
    (r : Order) (x y : SetBits) : LtDeg K r x y ↔ LtDeg L r x y := by
  simp only [LtDeg,below_iff kl lk]

theorem join_iff (kl : Dominates K L) (lk : Dominates L K)
    (r : Order) (x y z : SetBits) : Join K r x y z ↔ Join L r x y z := by
  simp only [Join,below_iff kl lk]

theorem moveCompression (lk : Dominates L K) {x y : SetBits}
    (h : Compression K x y) : Compression L x y := by
  obtain ⟨c,hc⟩ := lk .rel
  obtain ⟨b,hb⟩ := h
  refine ⟨b+c,fun n => ?_⟩
  exact ⟨Nat.le_trans (hc _ _) (Nat.add_le_add_right (hb n).1 c),
    Nat.le_trans (hc _ _) (Nat.add_le_add_right (hb n).2 c)⟩

theorem transfer {K L : Costs} {ce : SetBits → Prop}
    (kl : Dominates K L) (lk : Dominates L K) (h : Claims K ce) : Claims L ce := by
  obtain ⟨compression,joins,density⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,c⟩ := compression x hx
    exact ⟨y,hy,moveCompression lk c⟩
  · intro x y hx hy
    obtain ⟨z,hz,j⟩ := joins x y hx hy
    exact ⟨z,hz,fun r => (join_iff kl lk r x y z).mp (j r)⟩
  · intro r x y hx hy lt
    obtain ⟨z,hz,a,b⟩ := density r x y hx hy ((strict_iff kl lk r x y).mpr lt)
    exact ⟨z,hz,(strict_iff kl lk _ _ _).mp a,(strict_iff kl lk _ _ _).mp b⟩

#print axioms transfer

end Balance_Game.Machine
