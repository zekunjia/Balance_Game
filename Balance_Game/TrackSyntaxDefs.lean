import Balance_Game.TrackEquality

/-! Compilable representations for the syntax of the self-interpreter.
A term is a prefix traversal of finitely tagged instructions; the
algebra on this traversal is evaluated by folding from the right. -/
namespace Balance_Game.Bare
open Balance_Game.Degrees Balance_Game.Machine

abbrev Token := Nat × Nat × Bool × Order

def asTerm : Term → List Token
  | .source n => [(0,n,false,.rel)]
  | .union x y => (1,0,false,.rel) :: (asTerm x ++ asTerm y)
  | .pad b x => (2,0,b,.rel) :: asTerm x
  | .strip x => (3,0,false,.rel) :: asTerm x
  | .serial x => (4,0,false,.rel) :: asTerm x
  | .reply x => (5,0,false,.rel) :: asTerm x
  | .priority r x y => (6,0,false,r) :: (asTerm x ++ asTerm y)

instance : Rep Term := ⟨fun t => rel (asTerm t)⟩

def foldTerm {α : Type} (source : Nat → α) (union : α → α → α) (pad : Bool → α → α)
    (strip serial reply : α → α) (priority : Order → α → α → α) : Term → α
  | .source n => source n
  | .union x y => union (foldTerm source union pad strip serial reply priority x)
      (foldTerm source union pad strip serial reply priority y)
  | .pad b x => pad b (foldTerm source union pad strip serial reply priority x)
  | .strip x => strip (foldTerm source union pad strip serial reply priority x)
  | .serial x => serial (foldTerm source union pad strip serial reply priority x)
  | .reply x => reply (foldTerm source union pad strip serial reply priority x)
  | .priority r x y => priority r (foldTerm source union pad strip serial reply priority x)
      (foldTerm source union pad strip serial reply priority y)

abbrev TestData := Option (Order × Term × Term × Nat)
def asTest : Test → TestData
  | .always => none
  | .record r x y i => some (r,x,y,i)

instance : Rep Test := ⟨fun t => rel (asTest t)⟩

def caseTest {α : Type} (always : α) (record : Order → Term → Term → Nat → α) : Test → α
  | .always => always
  | .record r x y i => record r x y i

abbrev HeaderData := Nat × (Word × Nat) × (Bool × Bool × Bool) × Term × Term × Test × Nat × Nat

def asHeader : Header → HeaderData
  | .literal x => (0,(x,0),(false,false,false),.source 0,.source 0,.always,0,0)
  | .base i => (1,([],i),(false,false,false),.source 0,.source 0,.always,0,0)
  | .post x => (2,(x,0),(false,false,false),.source 0,.source 0,.always,0,0)
  | .copy => (3,([],0),(false,false,false),.source 0,.source 0,.always,0,0)
  | .project b => (4,([],0),(b,false,false),.source 0,.source 0,.always,0,0)
  | .unpack b => (5,([],0),(b,false,false),.source 0,.source 0,.always,0,0)
  | .pack p a b => (6,([],0),(p,a,b),.source 0,.source 0,.always,0,0)
  | .simulate x y g s j => (7,([],0),(false,false,false),x,y,g,s,j)

instance : Rep Header := ⟨fun t => rel (asHeader t)⟩

def caseHeader {α : Type} (literal : Word → α) (base : Nat → α) (post : Word → α)
    (copy : α) (project unpack : Bool → α) (pack : Bool → Bool → Bool → α)
    (simulate : Term → Term → Test → Nat → Nat → α) : Header → α
  | .literal x => literal x
  | .base i => base i
  | .post x => post x
  | .copy => copy
  | .project b => project b
  | .unpack b => unpack b
  | .pack p a b => pack p a b
  | .simulate x y g s j => simulate x y g s j

end Balance_Game.Bare
