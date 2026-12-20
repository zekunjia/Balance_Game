import Balance_Game.Transducer

namespace Balance_Game.Bare
open V

def tag : Nat → V
  | 0 => nil
  | n+1 => pair nil (tag n)
def op (n : Nat) (args : V) := pair (tag n) args

def K (v : V) := op 0 v
def F := op 1 nil
def S := op 2 nil
def P (f g : V) := op 3 (pair f g)
def C (f g : V) := op 4 (pair f g)
def B (f g : V) := op 5 (pair f g)
def L (f : V) := op 6 f
def A := op 7 nil
def bindArg (f x : V) := op 8 (pair f x)

def I (f g : V) := op 9 (pair f g)

inductive App : V → V → V → Prop
  | k : App (K v) x v
  | fst : App F (pair x y) x
  | snd : App S (pair x y) y
  | pair : App f x y → App g x z → App (P f g) x (pair y z)
  | seq : App f x y → App g y z → App (C f g) x z
  | left : App f nil z → App (B f g) nil z
  | right : App g (pair x y) z → App (B f g) (pair x y) z
  | curry : App (L f) x (bindArg f x)
  | eval : App f x y → App A (pair f x) y
  | bind : App f (pair x y) z → App (bindArg f x) y z

  | ifNil : App f x z → App (I f g) (pair nil x) z
  | ifPair : App g x z → App (I f g) (pair (pair a b) x) z

end Balance_Game.Bare
