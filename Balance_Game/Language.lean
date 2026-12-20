import Balance_Game.DegreesCompiler

namespace Balance_Game.Machine
open Balance_Game.Degrees Balance_Game.Degrees.Compiler

def Agree (M N : Machines) (t : Nat) : Prop :=
  ∀ r p w s, s ≤ t → raw M r p w s = raw N r p w s

def Local (body : Machines → Order → Steps) :=
  ∀ M N t, Agree M N t → ∀ r p w, body M r p w t = body N r p w t

inductive Term where
  | source (n : Nat)
  | union (x y : Term)
  | pad (b : Bool) (x : Term)
  | strip (x : Term)
  | serial (x : Term)
  | reply (x : Term)
  | priority (r : Order) (x y : Term)

inductive Test where
  | always
  | record (r : Order) (x y : Term) (i : Nat)

inductive Header where
  | literal (x : Word)
  | base (i : Nat)
  | post (q : Word)
  | copy
  | project (b : Bool)
  | unpack (b : Bool)
  | pack (p a b : Bool)
  | simulate (x y : Term) (g : Test) (S j : Nat)

end Balance_Game.Machine
