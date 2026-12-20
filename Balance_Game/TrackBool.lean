import Balance_Game.TrackTactic
namespace Balance_Game.Bare

instance trNot : Tr Bool.not := by
  rw [show Bool.not = fun b => pick b false true by funext b; cases b <;> rfl]
  track
instance trAnd : Tr and := by
  rw [show and = fun a b => pick a b false by funext a b; cases a <;> rfl]
  track
instance trOr : Tr or := by
  rw [show or = fun a b => pick a true b by funext a b; cases a <;> rfl]
  track
instance trBEqBool : Tr (fun a b : Bool => a == b) := by
  rw [show (fun a b : Bool => a == b) = fun a b => pick a b (!b) by
        funext a b; cases a <;> cases b <;> rfl]
  track

variable {α β : Type} [Rep α] [Rep β]

def opt (n : β) (f : α → β) : Option α → β
  | none => n
  | some x => f x

instance trOpt : Tr (@opt α β) := by
  apply Tr.cur (f:=fun p : β × (α → β) => opt p.1 p.2)
  apply Tr.cur (f:=fun p : (β × (α → β)) × Option α => opt p.1.1 p.1.2 p.2)
  refine ⟨C (P S D) (I (C F F) (C (P (C F S) (C S F)) A)),?_⟩
  rintro ⟨⟨n,f⟩,o⟩ _ ⟨_,u,rfl,⟨a,b,rfl,hn,hf⟩,ho⟩
  change OptRel o u at ho
  cases ho with
  | none => exact ⟨a,.seq (.pair .snd same) (.ifNil (.seq .fst .fst)),hn⟩
  | some hx =>
    obtain ⟨v,hv,r⟩ := hf _ _ hx
    exact ⟨v,.seq (.pair .snd same) (.ifPair (.seq
      (.pair (.seq .fst .snd) (.seq .snd .fst)) (.eval hv))),r⟩
end Balance_Game.Bare
