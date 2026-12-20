import Balance_Game.FundingLedger

namespace Balance_Game.Funding
open Balance_Game.Balance (Node L)

structure Account where
  count : Nat
  pot : Rat
  spent : Rat
  site : Rat
  variation : Rat
  S : Rat

abbrev State := Node → Account

structure Input where
  delta : Node → Nat
  charge : Node → Rat
  site : Node → Rat

def initial : State := fun v => ⟨0, 0, 0, 0, 0, P v.ht⟩

def predeposit (old : State) (i : Input) (v : Node) (kids : Rat) : Rat :=
  (C v.ht : Rat) * (((old v).count + i.delta v : Nat) : Rat) +
  ((old v).pot - ((old v).spent + i.charge v)) +
  (principal v - ((old v).site + i.site v)) + kids

def adjust (old : State) (i : Input) (v : Node) (kids : Rat) : Account :=
  let z := predeposit old i v kids - (old v).S
  let pay := reserve v.ht * absR z
  let S := (old v).S + bump (reserve v.ht) z
  ⟨(old v).count + i.delta v, (old v).pot + pay,
    (old v).spent + i.charge v, (old v).site + i.site v,
    (old v).variation + absR (multiplier v S - multiplier v (old v).S), S⟩

def down (old : State) (i : Input) : Nat → Nat → Account
  | 0, j => adjust old i ⟨0,j⟩ 0
  | h+1, j => adjust old i ⟨h+1,j⟩
      (credit (L h j) (down old i h (2*j)).S +
       credit (Balance.R h j) (down old i h (2*j+1)).S)

def step (old : State) (i : Input) : State := fun v => down old i v.ht v.idx

def process (I : Nat → Input) : Nat → State
  | 0 => initial
  | n+1 => step (process I n) (I n)

theorem step_spec (old : State) (i : Input) (v : Node) :
    step old i v = adjust old i v (children v (fun w => credit w (step old i w).S)) := by
  cases v with
  | mk h j => cases h <;> rfl

end Balance_Game.Funding
