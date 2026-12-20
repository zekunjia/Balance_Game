import Balance_Game.Tracks
namespace Balance_Game.Bare
open V
variable {α β γ : Type} [Rep α] [Rep β] [Rep γ]

inductive ListRel {α : Type} [Rep α] : List α → V → Prop
  | nil : ListRel [] .nil
  | cons : rel x u → ListRel xs v → ListRel (x :: xs) (.pair u v)

inductive OptRel {α : Type} [Rep α] : Option α → V → Prop
  | none : OptRel none .nil
  | some : rel x u → OptRel (some x) (.pair u .nil)

instance : Rep (List α) := ⟨ListRel⟩
instance : Rep (Option α) := ⟨OptRel⟩

instance trNil : Tr ([] : List α) := ⟨nil,ListRel.nil⟩
instance trNone : Tr (none : Option α) := ⟨nil,OptRel.none⟩
instance trTrue : Tr true := ⟨_,show bit true = bit true from rfl⟩
instance trFalse : Tr false := ⟨_,show bit false = bit false from rfl⟩
instance trNat (n : Nat) : Tr n := ⟨tag n,rfl⟩

def D := B (K nil) (P F S)
theorem same {x} : App D x x := by
  cases x
  · exact .left .k
  · exact .right (.pair .fst .snd)

instance trSome : Tr (@some α) :=
  ⟨P D (K nil),fun _ _ h => ⟨_,.pair same .k,OptRel.some h⟩⟩

instance trCons : Tr (@List.cons α) := by
  apply Tr.cur (f:=fun p : α × List α => p.1 :: p.2)
  refine ⟨D,?_⟩
  rintro p _ ⟨_,_,rfl,h,k⟩
  exact ⟨_,same,ListRel.cons h k⟩

def pick (b : Bool) (x y : α) := if b then x else y

instance trPick : Tr (@pick α) := by
  apply Tr.cur (f:=fun p : Bool × α => pick p.1 p.2)
  apply Tr.cur (f:=fun p : (Bool × α) × α => pick p.1.1 p.1.2 p.2)
  refine ⟨C (P (C F F) D) (I S (C F S)),?_⟩
  rintro ⟨⟨b,x⟩,y⟩ _ ⟨_,_,rfl,⟨u,v,rfl,hb,hx⟩,hy⟩
  change u = bit b at hb
  subst u
  cases b
  · exact ⟨_,.seq (.pair (.seq .fst .fst) same) (.ifNil .snd),hy⟩
  · exact ⟨_,.seq (.pair (.seq .fst .fst) same) (.ifPair (.seq .fst .snd)),hx⟩

end Balance_Game.Bare
