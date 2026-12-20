import Balance_Game.Allocation

namespace Balance_Game.Funding

def P (h : Nat) : Nat := 2*Balance.B*2^h
def C (h : Nat) : Nat := 2^24*(h+1)^2
def T (h : Nat) : Nat := 2^20*(h+1)^3*C (h+1)
def K (h : Nat) : Nat := 4*C (h+1)
def Q (h : Nat) : Nat := 8*C (h+1)

end Balance_Game.Funding
