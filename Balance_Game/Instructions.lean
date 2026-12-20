import Balance_Game.Evaluator
namespace Balance_Game.Machine
open Balance_Game.Degrees Balance_Game.Degrees.Compiler

def Effective (B : Basis) (σ : Balance.Strategy) (M : Machines) (X : Stream) :=
  ∃ e, eval B σ M e = X

variable {B : Basis} {σ : Balance.Strategy} {M : Machines}

theorem closed : Closed M σ (Effective B σ M) := by
  constructor
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨.union x y,rfl⟩
  · rintro p _ ⟨x,rfl⟩; exact ⟨.pad p x,rfl⟩
  · rintro _ ⟨x,rfl⟩; exact ⟨.strip x,rfl⟩
  · rintro _ ⟨x,rfl⟩; exact ⟨.serial x,rfl⟩
  · rintro _ ⟨x,rfl⟩; exact ⟨.reply x,rfl⟩
  · rintro r _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨.priority r x y,rfl⟩

theorem gate (g : Gate M (Effective B σ M)) :
    ∃ a, ∀ n t, allow g n t = allow (test B σ M a) n t := by
  cases g with
  | always => exact ⟨.always,fun _ _ => rfl⟩
  | record r X Y i hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨.record r x y i,fun _ _ => rfl⟩


/-- Each auxiliary decoder in the A–C proofs has a *fixed* header, chosen
before the program, condition or time bound. -/
theorem compile {r : Order} (c : Code M (Effective B σ M) r) :
    ∃ h : Header, execute B σ M h r = run c := by
  cases c with
  | postprocess r q => exact ⟨.post q,rfl⟩
  | copy => exact ⟨.copy,rfl⟩
  | project p => exact ⟨.project p,rfl⟩
  | unpackBits p => exact ⟨.unpack p,rfl⟩
  | packBits p a b => exact ⟨.pack p a b,rfl⟩
  | simulate X Y hx hy g S j =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    obtain ⟨a,e⟩ := gate g
    refine ⟨.simulate x y a S j,?_⟩
    have eq (w : Word) :
        matchTest (eval B σ M y) g S w = matchTest (eval B σ M y) (test B σ M a) S w := by
      funext s
      simp only [matchTest,e]
    funext p w b
    simp only [run,execute,search,eq]

structure Proper (B : Basis) : Prop where
  stable : ∀ i r, Persists (B.machines i r)
  prefixFree : ∀ i, PrefixFree (B.machines i .pf)

theorem keep {K} (m : Lengths M K) (h : Proper B) (cmd : Header) (r : Order) :
    Persists (execute B σ M cmd r) := by
  cases cmd with
  | base i => exact h.stable i r
  | post q => exact stable m (Code.postprocess (eff:=fun _ => True) r q)
  | simulate x y g S j =>
    cases r with
    | rel => exact stable m (Code.simulate (eval B σ M x) (eval B σ M y)
        trivial trivial (test B σ M g) S j)
    | plain | pf => intro _ _ _ _ h _ _; exact h
  | _ => cases r <;> intro _ _ _ _ h _ _ <;> exact h

/-- The empty base is useful for checking consistency and is not being
identified with the class of all effective procedures. -/
def empty : Basis :=
  ⟨fun _ _ _ => false,fun _ _ _ _ _ => none⟩

theorem proper_empty : Proper empty := by
  constructor
  · intro _ _ _ _ _ _ h _ _; exact h
  · intro _ _ _ _ _ _ _ h; contradiction


end Balance_Game.Machine
