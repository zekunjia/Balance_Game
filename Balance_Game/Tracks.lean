import Balance_Game.App
namespace Balance_Game.Bare
open V
class Rep (α : Type) where
  rel : α → V → Prop
export Rep (rel)

class Tr {α : Type} [Rep α] (x : α) : Prop where
  compiled : ∃ c : V, rel x c

variable {α β γ : Type} [Rep α] [Rep β] [Rep γ]

def Holds (f : α → β) (c : V) :=
  ∀ x u, rel x u → ∃ v, App c u v ∧ rel (f x) v

instance : Rep (α → β) := ⟨Holds⟩
instance : Rep (α × β) := ⟨fun p u => ∃ a b, u = pair a b ∧ rel p.1 a ∧ rel p.2 b⟩
instance : Rep Nat := ⟨fun n u => u = tag n⟩
instance : Rep Bool := ⟨fun b u => u = bit b⟩

theorem Tr.un {f : α → β} (h : Tr f) : ∃ c, Holds f c := h.compiled

theorem Tr.apply {f : α → β} {x : α} (h : Tr f) (k : Tr x) : Tr (f x) := by
  obtain ⟨_,hf⟩ := h.un
  obtain ⟨u,hu⟩ := k.compiled
  obtain ⟨v,_,hv⟩ := hf x u hu
  exact ⟨v,hv⟩

theorem Tr.id (α : Type) [Rep α] : Tr (fun x : α => x) :=
  ⟨B (K nil) (P F S),by
    intro x u hu
    cases u with
    | nil => exact ⟨_,.left .k,hu⟩
    | pair a b => exact ⟨_,.right (.pair .fst .snd),hu⟩⟩

theorem Tr.const (γ : Type) [Rep γ] {x : α} (k : Tr x) : Tr (fun _ : γ => x) := by
  obtain ⟨u,hu⟩ := k.compiled
  exact ⟨K u,fun _ _ _ => ⟨_,.k,hu⟩⟩

theorem Tr.cur {f : γ × α → β} (h : Tr f) : Tr (fun g x => f (g,x)) := by
  obtain ⟨c,hc⟩ := h.un
  refine ⟨L c,fun g u hg => ⟨_,.curry,?_⟩⟩
  intro x v hx
  obtain ⟨w,e,r⟩ := hc (g,x) (pair u v) ⟨_,_,rfl,hg,hx⟩
  exact ⟨w,.bind e,r⟩

theorem Tr.app {f : γ → α → β} {x : γ → α} (h : Tr f) (k : Tr x) :
    Tr (fun g => f g (x g)) := by
  obtain ⟨c,hc⟩ := h.un
  obtain ⟨d,hd⟩ := k.un
  refine ⟨C (P c d) A,?_⟩
  intro g a ha
  obtain ⟨u,hu,ru⟩ := hc g a ha
  obtain ⟨v,hv,rv⟩ := hd g a ha
  obtain ⟨w,hw,rw⟩ := ru (x g) v rv
  exact ⟨w,.seq (.pair hu hv) (.eval hw),rw⟩

instance first : Tr (@Prod.fst α β) := by
  refine ⟨F,?_⟩
  rintro p _ ⟨u,v,rfl,h,_⟩
  exact ⟨u,.fst,h⟩
instance second : Tr (@Prod.snd α β) := by
  refine ⟨S,?_⟩
  rintro p _ ⟨u,v,rfl,_,h⟩
  exact ⟨v,.snd,h⟩
instance mkProd : Tr (@Prod.mk α β) := by
  apply Tr.cur (f:=fun p => (p.1,p.2))
  exact Tr.id _
end Balance_Game.Bare
