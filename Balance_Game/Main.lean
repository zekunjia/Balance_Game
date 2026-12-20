import Balance_Game.Results
import Balance_Game.Invariance
import Balance_Game.Turing
import Balance_Game.Filter

namespace Balance_Game.Main
open Balance_Game.Degrees Balance_Game.Machine Balance_Game.Degrees.Compiler

def basis : Basis where
  source := Turing.source
  machines := fun i r =>
    match r with
    | .pf => filtered (Turing.table i)
    | _ => Turing.table i

theorem proper : Proper basis := by
  constructor
  · intro i r
    cases r with
    | pf => exact filtered_stable _ (Turing.stable i)
    | _ => exact Turing.stable i
  · exact fun i => filtered_pf _ (Turing.stable i)

def machines := U basis Balance.defense
def Enumerable := CE (FamilyOf basis Balance.defense)

theorem includes_tm {x : SetBits} (h : Turing.Enumerable x) : Enumerable x :=
  source_supported (B:=basis) ((Turing.enumerable_iff x).mp h)

theorem optimal {K : Costs} (m : Lengths machines K) (r : Order) (P : Turing.Program)
    (hp : r = .pf → PrefixFree (Turing.run P)) :
    ∃ c, ∀ p w s x, Turing.run P p (aux r w) s = some x →
      cost K r x w ≤ p.length + c := by
  obtain ⟨c,bound⟩ := base_overhead proper m r (Turing.index P)
  refine ⟨c,fun p w s x e => ?_⟩
  cases r with
  | rel =>
    apply bound p w s x
    simp only [basis,Turing.table_index]
    exact e
  | plain =>
    apply bound p w s x
    simp only [basis,Turing.table_index]
    exact e
  | pf =>
    obtain ⟨t,ht⟩ := filtered_hit (Turing.persist P) (hp rfl) e
    apply bound p w t x
    simp only [basis,Turing.table_index]
    exact ht

theorem abc {K : Costs} (m : Lengths machines K) : Claims K Enumerable :=
  derived proper m Balance.theoremD

theorem realized : ∃ K, Lengths machines K ∧ Claims K Enumerable := by
  obtain ⟨K,h⟩ := hasLengths basis Balance.defense
  exact ⟨K,h,abc h⟩

end Balance_Game.Main
