import Std
namespace Balance_Game.Bare

inductive V where
  | nil
  | pair (a b : V)
deriving DecidableEq, Repr

def bit : Bool → V
  | false => .nil
  | true => .pair .nil .nil

def word : List Bool → V
  | [] => .nil
  | x :: xs => .pair (bit x) (word xs)

inductive Code where
  | id
  | zero
  | fst
  | snd
  | seq (f g : Code)
  | pair (f g : Code)
  | branch (f g : Code)
  | loop (f : Code)

inductive Run : Code → V → V → Prop
  | id : Run .id x x
  | zero : Run .zero x .nil
  | fst : Run .fst (.pair x y) x
  | snd : Run .snd (.pair x y) y
  | seq : Run f x y → Run g y z → Run (.seq f g) x z
  | pair : Run f x y → Run g x z → Run (.pair f g) x (.pair y z)
  | left : Run f .nil z → Run (.branch f g) .nil z
  | right : Run g (.pair x y) z → Run (.branch f g) (.pair x y) z
  | done : Run f x (.pair (.pair a b) z) → Run (.loop f) x z
  | more : Run f x (.pair .nil y) → Run (.loop f) y z → Run (.loop f) x z

def Output (f : Code) (p w x : List Bool) := Run f (.pair (word p) (word w)) (word x)

end Balance_Game.Bare
