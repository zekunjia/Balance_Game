import Balance_Game.Geometry
import Balance_Game.Transfer

/-! An integral form of §12. Work in quarter-credits. Each node has a wallet
of unconsumed service allowance. Free space in a dyadic interval subtracts
the wallets of all its physical descendants (including itself), and reserves
three quarters for every unspent ticket. A service releases four quarters
at all its ancestors. This avoids an infinite fractional-withdrawal ledger. -/
namespace Balance_Game.Rounding
open Balance_Game.Forest Balance_Game.Transfer

instance (B : Block) (x : Nat) : Decidable (B.Has x) := by
  unfold Block.Has; infer_instance

def left (h i : Nat) : Block := ⟨h,2*i⟩
def right (h i : Nat) : Block := ⟨h,2*i+1⟩
def top (h i : Nat) : Block := ⟨h+1,i⟩

def hit (b : Block) (x : Nat) : Int := if b.Has x then 1 else 0

theorem split (h i : Nat) (x : Nat) :
    hit (left h i) x + hit (right h i) x = hit (top h i) x := by
  have hlo : (top h i).lo = (left h i).lo := by
    simp only [top, left, Block.lo, Nat.pow_succ]; grind
  have hhi : (top h i).hi = (right h i).hi := by
    simp only [top, right, Block.hi, Nat.pow_succ]; grind
  have mid : (left h i).hi = (right h i).lo := rfl
  have pos : ∀ b : Block, b.lo < b.hi := by
    intro b
    unfold Block.lo Block.hi
    rw [Nat.succ_mul]
    have := Nat.pow_pos (n:=b.h) (by decide : 0 < 2)
    omega
  have := pos (left h i)
  have := pos (right h i)
  unfold hit Block.Has
  split <;> split <;> split <;> omega

theorem locate {b : Block} {x : Nat} (hx : b.Has x) : x / 2^b.h = b.i :=
  Nat.div_eq_of_lt_le hx.1 hx.2

theorem same {b c : Block} {x : Nat} (h : b.h = c.h) (hx : b.Has x) (hx' : c.Has x) :
    b = c := by
  have hi : b.i = c.i := by rw [← locate hx, ← locate hx', h]
  cases b; cases c; simp_all

theorem anchor (b : Block) : b.Has b.lo := by
  refine ⟨Nat.le_refl _, ?_⟩
  unfold Block.lo Block.hi
  rw [Nat.succ_mul]
  have := Nat.pow_pos (n:=b.h) (by decide : 0 < 2)
  omega

theorem larger {b c : Block} {x y : Nat} (h : b.h ≤ c.h) (hx : b.Has x)
    (hy : b.Has y) (cx : c.Has x) : c.Has y := by
  have eq : y / 2^c.h = c.i := by
    rw [← locate cx]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        locate hx, locate hy]
  have hp : 0 < 2^c.h := Nat.pow_pos (by decide)
  exact ⟨(Nat.le_div_iff_mul_le hp).mp (by omega),
    (Nat.div_lt_iff_lt_mul hp).mp (by omega)⟩

abbrev Wallet := Block → Int

def allowance (h : Nat) : Nat := tickets * 2^h / (4*(h+1)*(h+1))
def seed (b : Block) : Int := allowance b.h

def free (W : Wallet) (u v : Counts) : Nat → Nat → Int
  | 0, i => 4*(credits : Int) - 3*tickets + 3*(u i : Int) - 4*v i - W ⟨0,i⟩
  | h+1, i => free W u v h (2*i) + free W u v h (2*i+1) - W ⟨h+1,i⟩

def space (W : Wallet) (u v : Counts) (b : Block) := free W u v b.h b.i

def safe (W : Wallet) (u v : Counts) := ∀ b, -4 < space W u v b

theorem quota (h : Nat) :
    ((4 : Int) * (h+1) * (h+1)) * (allowance h : Int) ≤ ((tickets * 2^h : Nat) : Int) := by
  have aux := Nat.mul_div_le (tickets * 2^h) (4*(h+1)*(h+1))
  have haux : (4*(h+1)*(h+1)) * allowance h ≤ tickets*2^h := aux
  have w := Int.ofNat_le.mpr haux
  simpa only [Int.natCast_mul, Int.natCast_add, Int.natCast_one] using w

private theorem reserve_step (s t a p n : Int) (hn : 1 ≤ n)
    (hs : p ≤ 4*n*s) (ht : p ≤ 4*n*t) (ha : 4*(n+1)*(n+1)*a ≤ 2*p) (hp : 0 ≤ p) :
    2*p ≤ 4*(n+1)*(s+t-a) := by
  apply Int.le_of_mul_le_mul_left (a := n*(n+1)) _ (by
    exact Int.mul_pos (by omega) (by omega))
  have h1 := Int.mul_le_mul_of_nonneg_left hs (Int.mul_nonneg (by omega : 0 ≤ n+1) (by omega : 0 ≤ n+1))
  have h2 := Int.mul_le_mul_of_nonneg_left ht (Int.mul_nonneg (by omega : 0 ≤ n+1) (by omega : 0 ≤ n+1))
  have h3 := Int.mul_le_mul_of_nonneg_left ha (by omega : 0 ≤ n)
  grind

theorem starting (h i : Nat) :
    ((tickets * 2^h : Nat) : Int) ≤
      4*((h : Int)+1)*free seed (fun _ => 0) (fun _ => 0) h i := by
  induction h generalizing i with
  | zero =>
    rw [free]
    unfold seed
    change ((tickets * 2^0 : Nat) : Int) ≤ 4*((0:Nat) + (1:Int)) *
      (4*(credits:Int) - 3*tickets + 3*↑(0:Nat) - 4*↑(0:Nat) - ↑(allowance 0))
    decide
  | succ h ih =>
    have eq : ((tickets * 2^(h+1) : Nat) : Int) = 2*((tickets * 2^h : Nat) : Int) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Int.natCast_mul, Int.mul_comm]; rfl
    have ha := quota (h+1)
    rw [eq, Int.natCast_add, Int.natCast_one] at ha
    rw [eq, free, Int.natCast_add, Int.natCast_one]
    exact reserve_step _ _ _ _ _ (by omega) (ih _) (ih _) ha (Int.natCast_nonneg _)

theorem initial_space : safe seed (fun _ => 0) (fun _ => 0) := by
  intro b
  have ha := starting b.h b.i
  have h0 := Int.natCast_nonneg (tickets * 2^b.h)
  apply Int.lt_of_le_of_lt (b := 0) (by decide : (-4:Int) ≤ 0)
  apply Int.lt_of_mul_lt_mul_left (a:=4*((b.h:Int)+1)) _ (by omega)
  rw [Int.mul_zero]
  have hpos : (0:Int) < ((tickets * 2^b.h : Nat) : Int) :=
    Int.ofNat_lt.mpr (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  exact Int.lt_of_lt_of_le hpos ha

def delta (B U : Block) : Int := if B = U then 1 else 0
def spill (B U : Block) (x : Nat) : Int :=
  if B.h < U.h then hit B x else 0

theorem spill_add {h i x : Nat} {U : Block} (hx : U.Has x) :
    spill (left h i) U x + spill (right h i) U x =
      spill (top h i) U x + delta (top h i) U := by
  have hh := split h i x
  simp only [spill, delta, show (left h i).h = h from rfl,
    show (right h i).h = h from rfl, show (top h i).h = h+1 from rfl]
  by_cases he : h+1 = U.h
  · have ht : (top h i).Has x ↔ top h i = U :=
      ⟨fun ht => same he ht hx, fun eq => eq.symm ▸ hx⟩
    rw [if_pos (by omega : h < U.h), if_pos (by omega : h < U.h),
      if_neg (by omega : ¬ h+1 < U.h), hh, Int.zero_add]
    simp only [hit, ht]
  · have ne : top h i ≠ U := fun eq => he (congrArg Block.h eq)
    rw [if_neg ne]
    split <;> split <;> omega

theorem bottom {i x : Nat} {U : Block} (hx : U.Has x) :
    spill ⟨0,i⟩ U x + delta ⟨0,i⟩ U = hit ⟨0,i⟩ x := by
  by_cases he : 0 = U.h
  · have ht : (Block.mk 0 i).Has x ↔ Block.mk 0 i = U :=
      ⟨fun ht => same he ht hx, fun eq => eq.symm ▸ hx⟩
    simp [spill, delta, hit, ht, ← he]
  · have ne : (Block.mk 0 i) ≠ U := fun eq => he (congrArg Block.h eq)
    simp [spill, delta, ne, Nat.pos_of_ne_zero (Ne.symm he)]

def pay (W : Wallet) (U V J B : Block) : Int :=
  W B + 3*delta B U + 3*delta B V - 4*delta B J

theorem space_node (W : Wallet) (u v : Counts) (h i : Nat) :
    space W u v (top h i) =
      space W u v (left h i) + space W u v (right h i) - W (top h i) := by
  exact free.eq_2 W u v i h

theorem hit_leaf (i x : Nat) : hit ⟨0,i⟩ x = if i = x then 1 else 0 := by
  simp only [hit, Block.Has, Block.lo, Block.hi, Nat.pow_zero, Nat.mul_one]
  split <;> split <;> omega

theorem before_credit {xs : List Nat} {x y : Nat} {U V : Block}
    (hx : x ∈ xs) (hy : y ∈ xs) (ne : x ≠ y) (hu : U.Has x) (hv : V.Has y)
    (J : Block) (W : Wallet) (u v : Counts) (B : Block) :
    space W u v B + 3*spill B U x + 3*spill B V y +
      4*(hit B J.lo - spill B J J.lo) ≤ space (pay W U V J) (tick u xs) v B := by
  rcases B with ⟨h,i⟩
  induction h generalizing i with
  | zero =>
    have h1 := bottom (i:=i) hu
    have h2 := bottom (i:=i) hv
    have h3 := bottom (i:=i) (anchor J)
    have hb : (u i : Int) + hit ⟨0,i⟩ x + hit ⟨0,i⟩ y ≤ tick u xs i := by
      rw [hit_leaf, hit_leaf]
      unfold tick
      split <;> split <;> split <;> first | omega | grind
    simp only [space, free, pay]
    omega
  | succ h ih =>
    have hl := ih (2*i)
    have hr := ih (2*i+1)
    change space W u v (top h i) + 3*spill (top h i) U x + 3*spill (top h i) V y +
      4*(hit (top h i) J.lo - spill (top h i) J J.lo) ≤
        space (pay W U V J) (tick u xs) v (top h i)
    rw [space_node, space_node]
    have h1 := spill_add (h:=h) (i:=i) hu
    have h2 := spill_add (h:=h) (i:=i) hv
    have h3 := spill_add (h:=h) (i:=i) (anchor J)
    have h4 := split h i J.lo
    unfold pay at *
    simp only [left, right, top] at *
    omega

theorem after_credit (W : Wallet) (u v : Counts) (B : Block) (x : Nat) :
    space W u (tick v [x]) B = space W u v B - 4*hit B x := by
  rcases B with ⟨h,i⟩
  induction h generalizing i with
  | zero =>
    rw [hit_leaf]
    simp only [space, free, tick, List.mem_singleton]
    split <;> omega
  | succ h ih =>
    change space _ _ _ (top h i) = space _ _ _ (top h i) - 4*hit (top h i) x
    rw [space_node, space_node, ← split]
    simp only [left, right, top]
    rw [ih, ih]
    omega

def descend (W : Wallet) (u v : Counts) : Nat → Nat → Nat
  | 0, i => i
  | h+1, i => if 0 < space W u v (left h i)
      then descend W u v h (2*i) else descend W u v h (2*i+1)

theorem child_mem {h i x : Nat} (hx : (left h i).Has x ∨ (right h i).Has x) :
    (top h i).Has x := by
  have eq := split h i x
  unfold hit at eq
  split at eq <;> split at eq <;> split at eq <;> first | assumption | omega | grind

theorem downward (W : Wallet) (u v : Counts) (hn : ∀ b, 0 ≤ W b) (J : Block)
    (hj : 0 < space W u v J) :
    let x := descend W u v J.h J.i
    J.Has x ∧ ∀ b : Block, b.h ≤ J.h → b.Has x → 0 < space W u v b := by
  rcases J with ⟨h,i⟩
  induction h generalizing i with
  | zero =>
    have hleaf : (Block.mk 0 i).Has i := by simp [Block.Has, Block.lo, Block.hi]
    exact ⟨hleaf, fun b hb hx => (same (Nat.eq_zero_of_le_zero hb) hx hleaf).symm ▸ hj⟩
  | succ h ih =>
    have liftChild (j : Nat) (hd : descend W u v (h+1) i = descend W u v h j)
        (hc : 0 < space W u v ⟨h,j⟩) (hside : j = 2*i ∨ j = 2*i+1) :
        (top h i).Has (descend W u v (h+1) i) ∧
        ∀ b : Block, b.h ≤ h+1 → b.Has (descend W u v (h+1) i) → 0 < space W u v b := by
      rw [hd]
      obtain ⟨hx, pos⟩ := ih j hc
      have hx' : (top h i).Has (descend W u v h j) := by
        apply child_mem
        rcases hside with rfl|rfl
        · exact Or.inl hx
        · exact Or.inr hx
      refine ⟨hx', ?_⟩
      intro b hb hy
      by_cases hh : b.h = h+1
      · have eq : b = top h i := same hh hy hx'
        rw [eq]
        exact hj
      · exact pos b (by simp; omega) hy
    by_cases h0 : 0 < space W u v (left h i)
    · exact liftChild (2*i) (by rw [descend, if_pos h0]) h0 (.inl rfl)
    · have hw := hn (top h i)
      change 0 < space W u v (top h i) at hj
      rw [space_node] at hj
      have hr : 0 < space W u v (right h i) := by omega
      exact liftChild (2*i+1) (by rw [descend, if_neg h0]) hr (.inr rfl)

theorem room_available {W : Wallet} {u v : Counts} {x : Nat}
    (hw : ∀ b, 0 ≤ W b) (hcap : u x ≤ tickets)
    (hs : 0 < space W u v ⟨0,x⟩) : v x < credits := by
  simp only [space, free] at hs
  have := hw ⟨0,x⟩
  omega

theorem spills {U : Block} {x : Nat} (B : Block) : 0 ≤ spill B U x ∧ spill B U x ≤ hit B x := by
  unfold spill hit
  split <;> split <;> omega

theorem place {xs : List Nat} {x y : Nat} {U V : Block}
    (hx : x ∈ xs) (hy : y ∈ xs) (ne : x ≠ y) (hu : U.Has x) (hv : V.Has y)
    (J : Block) (W : Wallet) (u v : Counts) (hs : safe W u v)
    (hw : ∀ b, 0 ≤ pay W U V J b) (hc : ∀ i, tick u xs i ≤ tickets) :
    let W' := pay W U V J
    let z := descend W' (tick u xs) v J.h J.i
    J.Has z ∧ v z < credits ∧ safe W' (tick u xs) (tick v [z]) := by
  let W' := pay W U V J
  let u' := tick u xs
  let z := descend W' u' v J.h J.i
  have up (B : Block) : -4 < space W' u' v B ∧
      (J.h ≤ B.h → B.Has J.lo → 0 < space W' u' v B) := by
    have base := hs B
    have hb := before_credit hx hy ne hu hv J W u v B
    have h1 := (spills (U:=U) (x:=x) B).1
    have h2 := (spills (U:=V) (x:=y) B).1
    have h3 := (spills (U:=J) (x:=J.lo) B).2
    dsimp only [W', u']
    refine ⟨by omega, ?_⟩
    intro he he'
    have h4 : spill B J J.lo = 0 := if_neg (by omega)
    have h5 : hit B J.lo = 1 := if_pos he'
    omega
  obtain ⟨hz, low⟩ := downward W' u' v hw J ((up J).2 (Nat.le_refl _) (anchor J))
  have all (B : Block) (h : B.Has z) : 0 < space W' u' v B := by
    rcases Nat.le_total B.h J.h with hh | hh
    · exact low B hh h
    · exact (up B).2 hh (larger hh hz (anchor J) h)
  refine ⟨hz, room_available hw (hc z) (all ⟨0,z⟩ (by simp [Block.Has, Block.lo, Block.hi])), ?_⟩
  intro B
  change -4 < space W' u' (tick v [z]) B
  rw [after_credit]
  unfold hit
  split
  · have := all B (by assumption)
    omega
  · have := (up B).1
    omega

end Balance_Game.Rounding
