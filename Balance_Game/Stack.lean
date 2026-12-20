import Std
namespace Balance_Game.Stack

inductive Reg where | a | b | c | d
deriving DecidableEq, Repr

abbrev Word := List Bool

structure Store where
  a : Word
  b : Word
  c : Word
  d : Word
deriving DecidableEq, Repr

def get (s : Store) : Reg → Word
  | .a => s.a
  | .b => s.b
  | .c => s.c
  | .d => s.d

def put (s : Store) (i : Reg) (x : Word) : Store :=
  match i with
  | .a => {s with a := x}
  | .b => {s with b := x}
  | .c => {s with c := x}
  | .d => {s with d := x}

inductive Cmd where
  | skip
  | fail
  | push (r : Reg) (b : Bool)
  | pop (r : Reg) (empty no yes : Cmd)
  | seq (f g : Cmd)
  | loop (r : Reg) (body : Cmd)

inductive Run : Cmd → Store → Store → Prop
  | skip : Run .skip s s
  | push : Run (.push r b) s (put s r (b :: get s r))
  | empty : get s r = [] → Run e s t → Run (.pop r e f g) s t
  | no : get s r = false :: xs → Run f (put s r xs) t → Run (.pop r e f g) s t
  | yes : get s r = true :: xs → Run g (put s r xs) t → Run (.pop r e f g) s t
  | seq : Run f s t → Run g t u → Run (.seq f g) s u
  | done : get s r = false :: xs → Run (.loop r f) s (put s r xs)
  | more : get s r = true :: xs → Run f (put s r xs) t → Run (.loop r f) t u → Run (.loop r f) s u

def Output (f : Cmd) (p w x : Word) := ∃ s, Run f ⟨p,w,[],[]⟩ s ∧ s.a = x

end Balance_Game.Stack
