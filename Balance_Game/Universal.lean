import Balance_Game.Instructions
import Balance_Game.Steps
import Balance_Game.Encoding
import Balance_Game.Locality

namespace Balance_Game.Machine
open Balance_Game.Degrees Balance_Game.Degrees.Compiler

def body (B : Basis) (σ : Balance.Strategy) (M : Machines) (r : Order) : Steps :=
  fun p w t => match parse p with
  | none => none
  | some (h,q) => execute B σ M h r q w t

def U (B : Basis) (σ : Balance.Strategy) := fixed (body B σ)
variable {B : Basis} {σ : Balance.Strategy} {K : Costs}

theorem causal (B : Basis) (σ : Balance.Strategy) : Local (body B σ) := by
  intro M N t e r p w
  unfold body
  cases parse p with
  | none => rfl
  | some pair =>
    obtain ⟨h,q⟩ := pair
    exact execute_local B σ h M N t e r q w

theorem hasLengths (B : Basis) (σ : Balance.Strategy) :
    ∃ K, Lengths (U B σ) K := by
  apply lengths_exist (causal B σ)
  intro r x y
  refine ⟨encode (.literal x) ++ [],1,?_⟩
  rw [step (causal B σ),zero]
  simp only [Option.orElse,body,parse_ok,execute,if_true]


theorem prefix_domain (ok : Proper B) : PrefixFree (U B σ).pf := by
  intro p suffix s
  induction s using Nat.strongRecOn generalizing p with
  | ind s ih =>
    intro t x y hit longer
    obtain ⟨a,lt,ha⟩ := first_hit (causal B σ) (r:=.pf) (w:=[]) (p:=p) (t:=s) hit
    obtain ⟨b,_,hb⟩ := first_hit (causal B σ) (r:=.pf) (w:=[]) (p:=p ++ suffix) (t:=t) longer
    simp only [body,aux] at ha hb
    cases eq : parse p with
    | none => simp [eq] at ha
    | some pair =>
      obtain ⟨h,q⟩ := pair
      rw [parse_sound eq,List.append_assoc,parse_ok] at hb
      rw [eq] at ha
      cases h with
      | literal z =>
        simp only [execute] at hb
        split at hb
        · rename_i e; exact (List.append_eq_nil_iff.mp e).2
        · contradiction
      | base i => exact ok.prefixFree i q suffix a b x y ha hb
      | post z =>
        have unPost {p : Word} {s : Nat} {u : Word}
            (e : execute B σ (fixed (body B σ)) (.post z) .pf p [] s = some u) :
            ∃ v, (U B σ).pf p [] s = some v := by
          simp only [execute,post,raw] at e
          cases k : (fixed (body B σ)).pf p [] s with
          | none => simp [k] at e
          | some v => exact ⟨v,k⟩
        obtain ⟨i,hi⟩ := unPost ha
        obtain ⟨j,hj⟩ := unPost hb
        exact ih a lt q b i j hi hj
      | _ => simp [execute] at ha

theorem body_keeps (ok : Proper B) (m : Lengths (U B σ) K) (r : Order) :
    Persists (body B σ (U B σ) r) := by
  intro p w s x he t le
  unfold body at *
  cases e : parse p with
  | none => simp [e] at he
  | some pair =>
    obtain ⟨h,q⟩ := pair
    rw [e] at he
    exact keep m ok h r q w s x he t le

theorem call (ok : Proper B) (m : Lengths (U B σ) K) {r : Order} {h : Header}
    {p w : Word} {s : Nat} {x : Word}
    (hit : execute B σ (U B σ) h r p (aux r w) s = some x) :
    raw (U B σ) r (encode h ++ p) w (s+1) = some x := by
  apply next_hit (causal B σ) (body_keeps ok m r)
  unfold body
  rw [parse_ok]
  exact hit

theorem noAux {eff : Stream → Prop} {M : Machines} {r : Order}
    (d : Code M eff r) (p w : Word) (s : Nat) :
    run d p (aux r w) s = run d p w s := by
  cases d with
  | postprocess r q => cases r <;> rfl
  | _ => rfl

theorem universal (ok : Proper B) (m : Lengths (U B σ) K) :
    UniversalMachines (U B σ) K (Effective B σ (U B σ)) := by
  refine ⟨m,prefix_domain ok,?_⟩
  intro r c _ _
  obtain ⟨h,e⟩ := compile c
  refine ⟨(encode h).length,?_⟩
  intro p w s x hit
  have heard := call ok m (h:=h) (r:=r) (p:=p) (w:=w) (s:=s) (x:=x)
    (by rw [e,noAux]; exact hit)
  simpa [Nat.add_comm] using (raw_shortest m r).lower _ _ _ _ heard



abbrev FamilyOf (B : Basis) (σ : Balance.Strategy) := Effective B σ (U B σ)

theorem source_supported {x : SetBits} (h : CE (fun X => ∃ i, B.source i = X) x) :
    CE (FamilyOf B σ) x := by
  obtain ⟨X,⟨i,rfl⟩,approx⟩ := h
  exact ⟨_,⟨.source i,rfl⟩,approx⟩

theorem base_overhead (ok : Proper B) (m : Lengths (U B σ) K) (r : Order) (i : Nat) :
    ∃ c, ∀ p w s x, B.machines i r p (aux r w) s = some x →
      cost K r x w ≤ p.length + c := by
  refine ⟨(encode (.base i)).length,?_⟩
  intro p w s x h
  have e := call ok m (h:=.base i) (p:=p) (w:=w) (s:=s) (r:=r) (x:=x) h
  simpa [Nat.add_comm] using (raw_shortest m r).lower _ _ _ _ e

def Claims (K : Costs) (ce : SetBits → Prop) :=
  (∀ x, ce x → ∃ y, ce y ∧ Compression K x y) ∧
  (∀ x y, ce x → ce y → ∃ w, ce w ∧ ∀ r, Join K r x y w) ∧
  (∀ r x y, ce x → ce y → LtDeg K r x y →
    ∃ z, ce z ∧ LtDeg K r x z ∧ LtDeg K r z y)

theorem derived (ok : Proper B) (m : Lengths (U B σ) K)
    {j : Nat} (win : Balance.Wins j σ) : Claims K (CE (FamilyOf B σ)) :=
  Compiler.main win (universal ok m) closed


end Balance_Game.Machine
