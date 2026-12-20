import Balance_Game.Instructions

/-!
An effective prefix-free filter. Test each candidate once, at the first
clock at which both the program and its success are visible. Reject the
candidate if *any* distinct comparable success is already visible then.
This can discard both sides of a tie, which is harmless: on prefix-free
tables no comparable pair occurs, so every success is retained.
-/
namespace Balance_Game.Machine
open Balance_Game.Degrees Balance_Game.Degrees.Compiler

private def visible (m : Steps) (p : Word) (t : Nat) : Bool :=
  decide (p.length ≤ t) && (m p [] t).isSome

private def conflict (m : Steps) (p : Word) (t : Nat) : Bool :=
  (programs t).any fun q =>
    decide (q ≠ p ∧ (List.IsPrefix p q ∨ List.IsPrefix q p)) && (m q [] t).isSome

/-- Intended for the unconditional prefix-free mode, so both the
source and filtered tables are always queried at empty auxiliary input. -/
def filtered (m : Steps) : Steps :=
  fun p _ s => do
    let t ← scan (visible m p) s
    if conflict m p t then none else m p [] t

private theorem filtered_spec {m : Steps} {p w s x} :
    filtered m p w s = some x ↔
      ∃ t, scan (visible m p) s = some t ∧ conflict m p t = false ∧ m p [] t = some x := by
  unfold filtered
  cases e : scan (visible m p) s with
  | none => simp
  | some t => cases h : conflict m p t <;> simp [h]

/-- Reading the output at the first observation makes this independent of later clocks. -/
theorem filtered_stable (m : Steps) (_hm : Persists m) : Persists (filtered m) := by
  intro p w s x e t st
  obtain ⟨i, h, c, v⟩ := filtered_spec.mp e
  exact filtered_spec.mpr ⟨i,scan_more h st,c,v⟩

private theorem conflict_iff {m : Steps} {p : Word} {t : Nat} :
    conflict m p t = true ↔
      ∃ q, q.length ≤ t ∧ (q ≠ p ∧ (List.IsPrefix p q ∨ List.IsPrefix q p)) ∧
        ∃ y, m q [] t = some y := by
  simp only [conflict,List.any_eq_true,programs_spec,Bool.and_eq_true,
    decide_eq_true_eq,Option.isSome_iff_exists]

private theorem visible_length {m : Steps} {p : Word} {s t : Nat}
    (h : scan (visible m p) s = some t) : p.length ≤ t := by
  have hit := (scan_spec.mp h).2.1
  simp only [visible,Bool.and_eq_true,decide_eq_true_eq] at hit
  exact hit.1

theorem filtered_pf (m : Steps) (hm : Persists m) : PrefixFree (filtered m) := by
  intro p z s t x y hx hy
  obtain ⟨a,h₁,c₁,u⟩ := filtered_spec.mp hx
  obtain ⟨b,h₂,c₂,v⟩ := filtered_spec.mp hy
  by_cases e : p = p ++ z
  · have := congrArg List.length e
    simp at this
    exact this
  have pre : List.IsPrefix p (p ++ z) := ⟨z,rfl⟩
  rcases Nat.le_total a b with ab|ba
  · have conflictB := (conflict_iff (m:=m) (p:=p ++ z) (t:=b)).mpr
      ⟨p,Nat.le_trans (visible_length h₁) ab,⟨e,.inr pre⟩,x,hm _ _ _ _ u _ ab⟩
    simp [c₂] at conflictB
  · have conflictA := (conflict_iff (m:=m) (p:=p) (t:=a)).mpr
      ⟨p ++ z,Nat.le_trans (visible_length h₂) ba,⟨Ne.symm e,.inl pre⟩,y,hm _ _ _ _ v _ ba⟩
    simp [c₁] at conflictA

private theorem no_conflict {m : Steps} (hp : PrefixFree m) {p x t}
    (h : m p [] t = some x) : conflict m p t = false := by
  apply Bool.eq_false_iff.mpr
  intro c
  obtain ⟨q,_,⟨ne,pre⟩,y,v⟩ := conflict_iff.mp c
  rcases pre with ⟨z,rfl⟩|⟨z,rfl⟩
  · have e := hp _ _ _ _ _ _ h v
    simp [e] at ne
  · have e := hp _ _ _ _ _ _ v h
    simp [e] at ne

theorem filtered_hit {m : Steps} (hm : Persists m) (hp : PrefixFree m) {p s x}
    (e : m p [] s = some x) : ∃ t, filtered m p [] t = some x := by
  let t := max s p.length
  have v : visible m p t = true := by
    simp [visible,t,hm _ _ _ _ e _ (Nat.le_max_left s p.length),Nat.le_max_right]
  obtain ⟨a,ha,first⟩ := leastNat (P:=fun i => visible m p i = true) ⟨t,v⟩
  have atime : scan (visible m p) a = some a := scan_spec.mpr ⟨Nat.le_refl _,ha,first⟩
  have le := first t v
  simp only [visible,Bool.and_eq_true,Option.isSome_iff_exists] at ha
  obtain ⟨y,f⟩ := ha.2
  have same := (hm _ _ _ _ f _ le).symm.trans (hm _ _ _ _ e t (Nat.le_max_left _ _))
  exact ⟨a,filtered_spec.mpr ⟨a,atime,no_conflict hp f,f.trans same⟩⟩

#print axioms filtered_stable
#print axioms filtered_pf
#print axioms filtered_hit

end Balance_Game.Machine
