import Balance_Game.Tree
import Balance_Game.Rank

namespace Balance_Game.Policy
open Balance_Game.Forest Balance_Game.Rooms Balance_Game.Tree Balance_Game.Rank Balance_Game.Rounding

/-- Upper/lower excess, intermediate count, upper bound on raw score,
number of endpoint payments, and funds in quarter credits. -/
structure Cell where
  x : Rat
  y : Rat
  i : Rat
  s : Rat
  d : Nat
  w : Int

abbrev Board := Block → Cell
def payments (f : Board) (v : Block) := (f v).d
def funds (f : Board) (v : Block) := (f v).w
def cost (f : Board) (v : Block) := F v.h (f v).s
noncomputable def sub (f : Board) (v : Block) := kidsum (cost f) v
noncomputable def sm (f : Board) (v : Block) := smallMass (payments f) v

def raw (h : Nat) (T : Rat) (z : Cell) :=
  P h - z.d + U h z.x + U h z.y + c h * z.i + T

structure Sound (h : Nat) (T M : Rat) (z : Cell) : Prop where
  cap : (z.d : Rat) ≤ P h
  intpos : 0 ≤ z.i
  enough : raw h T z ≤ z.s
  ceiling : z.s ≤ 2*B h
  budget : ((allowance h : Nat) : Rat) - (z.w : Rat) ≤ z.x + z.y + 4*z.i + 4*M

noncomputable def Ok (f : Board) (v : Block) :=
  Sound v.h (sub f v) (sm f v) (f v)

variable {h : Nat} {T M : Rat} {z : Cell}

theorem Sound.score (a : Sound h T M z) (ht : 0 ≤ T) : 0 ≤ z.s := by
  have hi := Rat.mul_nonneg (c_nonneg h) a.intpos
  have hd := a.cap
  have hs := a.enough
  have hx := U_nonneg h (z:=z.x)
  have hy := U_nonneg h (z:=z.y)
  unfold raw at hs
  grind

theorem Sound.parts (a : Sound h T M z) (ht : 0 ≤ T) :
    z.x ≤ A h ∧ z.y ≤ A h ∧ z.i ≤ A h / 4 := by
  have hi := Rat.mul_nonneg (c_nonneg h) a.intpos
  have hd := a.cap
  have hs := a.enough
  have he := a.ceiling
  have hx := U_nonneg h (z:=z.x)
  have hy := U_nonneg h (z:=z.y)
  unfold raw at hs
  exact ⟨score_bound (by grind),score_bound (by grind), internal_bound (by grind)⟩

theorem Sound.relax {T' M' : Rat} (v : Sound h T M z) (ht : T' ≤ T) (hm : M ≤ M') :
    Sound h T' M' z := by
  refine ⟨v.cap,v.intpos,?_,v.ceiling,?_⟩
  · have := v.enough; unfold raw at *; grind
  · have := v.budget; grind

theorem sub_pos {f : Board} {v : Block} (hv : ∀ w, Path v w → Ok f w) :
    0 ≤ sub f v := by
  generalize hh : v.h = n
  induction n using Nat.strongRecOn generalizing v with
  | ind n ih =>
    apply kids_nonneg
    intro w ch
    have lt := ch.1
    have hw : ∀ a, Path w a → Ok f a := fun a p => hv a (.down ch p)
    exact F_nonneg _ ((hw w (.refl _)).score (ih w.h (by omega) hw rfl))

theorem small_pos (d : Ledger) (v : Block) : 0 ≤ smallMass d v := by
  have pos (n : Nat) (w : Block) : 0 ≤ accum d n w := by
    induction n generalizing w with
    | zero => exact Rat.le_refl
    | succ n ih =>
      rw [accum]
      have h0 := Rat.natCast_nonneg (a:=d w)
      have h1 := kids_nonneg (v:=w) (f:=accum d n) (fun a _ => ih a)
      grind
  apply kids_nonneg
  intro w _
  split
  · exact pos _ _
  · exact Rat.le_refl

theorem mass_bound {d : Ledger} (hd : ∀ v, (d v : Rat) ≤ P v.h) (v : Block) :
    mass d v ≤ B v.h := by
  generalize hh : v.h = n
  induction n using Nat.strongRecOn generalizing v with
  | ind n ih =>
    rw [mass_eq]
    have hx : kidsum (mass d) v ≤ total B v.h := by
      apply tsum_mono
      intro j hj
      unfold item
      split
      · exact ih j (by omega) _ (kid_height _ _)
      · exact B_nonneg _
    have := hd v
    have := total_B v.h
    grind

theorem funded {f : Board} (ok : ∀ v, Ok f v) (v : Block) : 0 ≤ funds f v := by
  have hd : ∀ b, (payments f b : Rat) ≤ P b.h := fun b => (ok b).cap
  have smle : sm f v ≤ A v.h/4 := by
    apply Rat.le_trans _ (total_small _)
    apply tsum_mono
    intro j _
    unfold item
    split
    · dsimp only
      have bound := mass_bound hd (kid v j)
      rw [kid_height] at bound ⊢
      split; exact bound; exact Rat.le_refl
    · split; exact B_nonneg _; exact Rat.le_refl
  have a := ok v
  obtain ⟨hx,hy,hi⟩ := a.parts (sub_pos (fun w _ => ok w))
  have hw := a.budget
  have four : (4:Rat)*(A v.h/4) = A v.h := by
    rw [Rat.mul_comm, Rat.div_mul_cancel (by decide)]
  have he := floor_int v.h (z := (allowance v.h : Int) - (f v).w) (by
    rw [Rat.intCast_sub, Rat.intCast_natCast]
    grind)
  unfold funds
  omega

def zero (v : Block) : Cell := ⟨0,0,0,B v.h,0,seed v⟩

theorem zero_ok (v : Block) : Ok zero v := by
  have hs : sub zero v ≤ total B v.h := by
    apply tsum_mono
    intro j _
    unfold item
    split
    · simp only [cost,zero,kid_height,F_B]
      exact Rat.le_refl
    · exact B_nonneg _
  have ht := total_B v.h
  have hp : 0 < P v.h := P_pos _
  have hb := B_nonneg v.h
  have hm : 0 ≤ sm zero v := small_pos _ _
  unfold Ok
  simp only [zero]
  constructor
  · rw [Rat.natCast_ofNat]; grind
  · exact Rat.le_refl
  · simp only [raw, U_zero, Rat.natCast_ofNat]; grind
  · grind
  · unfold seed
    rw [Rat.intCast_natCast]; grind

end Balance_Game.Policy
