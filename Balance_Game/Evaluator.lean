import Balance_Game.Language
namespace Balance_Game.Machine
open Balance_Game.Degrees Balance_Game.Degrees.Compiler

structure Basis where
  source : Nat → Stream
  machines : Nat → Order → Steps

def eval (B : Basis) (σ : Balance.Strategy) (M : Machines) : Term → Stream
  | .source i => B.source i
  | .union x y => cup (eval B σ M x) (eval B σ M y)
  | .pad p x => fun t => pad p (eval B σ M x t)
  | .strip x => fun t => strip (eval B σ M x t)
  | .serial x => reported (serial (eval B σ M x))
  | .reply x => played σ (serial (eval B σ M x)) Balance.Letter.D
  | .priority r x y => admitted (trial M) r (eval B σ M x) (eval B σ M y)

def test (B : Basis) (σ : Balance.Strategy) (M : Machines) :
    Test → Gate M (fun _ => True)
  | .always => .always
  | .record r x y i => .record r (eval B σ M x) (eval B σ M y) i trivial trivial

def execute (B : Basis) (σ : Balance.Strategy) (M : Machines) :
    Header → Order → Steps
  | .literal x, _ => fun p _ _ => if p = [] then some x else none
  | .base i, r => B.machines i r
  | .post q, r => post M r q
  | .copy, .rel => fun _ w _ => some w
  | .project p, .rel => fun _ w _ => some (mask p w)
  | .unpack p, .rel => fun _ w _ => some (unpack p w)
  | .pack p a b, .rel => fun _ w _ => some (pack p a b w)
  | .simulate x y g S j, .rel => search (eval B σ M x) (eval B σ M y) (test B σ M g) S j
  | _, _ => fun _ _ _ => none

end Balance_Game.Machine
