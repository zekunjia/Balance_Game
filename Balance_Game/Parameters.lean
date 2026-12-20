import Balance_Game.Costs
import Balance_Game.Rounding

/-! Paper §10 parameters. All indices h and j are physical heights, so
the corresponding ranks in the paper are h+1 and j+1. -/

namespace Balance_Game.Rank

def P (h : Nat) : Rat := ((Transfer.tickets * 2^h : Nat) : Rat)
def A (h : Nat) : Rat := P h / (16 * ((h:Rat)+1)^2)
def B (h : Nat) : Rat := ((h:Rat)+1) * P h
def Q (h : Nat) : Rat := 2^30 * ((h:Rat)+1)^3
def b (h : Nat) : Rat := 2 * B h / (A h)^2
def c (h : Nat) : Rat := 128 * ((h:Rat)+1)^3
def Rprior (h : Nat) : Rat := 2 - 1 / ((h:Rat) + 1)
def R (h : Nat) : Rat := Rprior (h+1)
def U (h : Nat) := Costs.U (b h)
def F (h : Nat) := Costs.F (B h) (Q h)
def Small (h j : Nat) : Prop := 64 ≤ h+1 ∧ 2*(j+1) < h+1
instance (h j : Nat) : Decidable (Small h j) := by unfold Small; infer_instance

def total (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | h+1 => total f h + f h

end Balance_Game.Rank
