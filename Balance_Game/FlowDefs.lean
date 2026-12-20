import Balance_Game.Price

namespace Balance_Game.Flow
open Balance_Game.Balance Balance_Game.Price Balance_Game.Funding

instance (x y : Node) : Decidable (x.within y) := by
  unfold Node.within
  infer_instance

def amount (s : State) (d : Node) := 2 * price s d / (Balance.B : Rat)

def outflow (s : State) (d r v : Node) :=
  if d.within v ∧ ¬r.within v then amount s d / product s (parent v) else 0

def inflow (s : State) (d r v : Node) :=
  if r.within v ∧ ¬d.within v then amount s d / product s (parent v) else 0

def common (d r v : Node) : Bool :=
  match v.ht with
  | 0 => false
  | h+1 => decide ((d.within (L h v.idx) ∧ r.within (L h v.idx)) ∨
                    (d.within (R h v.idx) ∧ r.within (R h v.idx)))

def internal (s : State) (d r v : Node) :=
  if d.within v ∧ r.within v ∧ common d r v = false then amount s d / product s (parent v)
  else 0

def total (xs : List Node) (f : Node → Rat) := (xs.map f).sum
def received (s : State) (d r v : Node) :=
  if r = v then 4 * (amount s d / product s v) else 0

end Balance_Game.Flow
