import Balance_Game.Language

/-! Clocked self-reference for the three simulation tables.

The transition at step t+1 can consult previous answers only through t.
Iterating the transition from the everywhere-empty machine, then reading
its diagonal, gives executable tables. First successes are retained,
even for a transition that is not itself persistent.
-/
namespace Balance_Game.Machine
open Balance_Game.Degrees Balance_Game.Degrees.Compiler

def aux : Order → Word → Word
  | .rel, w => w
  | .plain, _ => []
  | .pf, _ => []

private def assemble (f : Order → Steps) : Machines where
  rel := f .rel
  plain := fun p _ => f .plain p []
  pf := fun p _ => f .pf p []

private theorem query (f : Order → Steps) (r : Order) (p w : Word) (t : Nat) :
    raw (assemble f) r p w t = f r p (aux r w) t := by cases r <;> rfl

theorem raw_aux (M : Machines) (r : Order) (p w : Word) (t : Nat) :
    raw M r p (aux r w) t = raw M r p w t := by cases r <;> rfl

variable (body : Machines → Order → Steps)

private def extend (M : Machines) : Machines :=
  assemble fun r p w t => match t with
    | 0 => none
    | s+1 => (raw M r p w s).orElse (fun _ => body M r p w s)

def approx : Nat → Machines
  | 0 => assemble fun _ _ _ _ => none
  | n+1 => extend body (approx n)

theorem approx_zero (n : Nat) (r : Order) (p w : Word) :
    raw (approx body n) r p w 0 = none := by
  cases n <;> cases r <;> rfl

theorem approx_step (n : Nat) (r : Order) (p w : Word) (t : Nat) :
    raw (approx body (n+1)) r p w (t+1) =
      (raw (approx body n) r p w t).orElse (fun _ => body (approx body n) r p (aux r w) t) := by
  cases r <;> rfl

def fixed : Machines :=
  assemble fun r p w t => raw (approx body t) r p w t

theorem diagonal (r : Order) (p w : Word) (t : Nat) :
    raw (fixed body) r p w t = raw (approx body t) r p w t := by
  unfold fixed
  rw [query]
  exact raw_aux _ _ _ _ _

theorem zero (r : Order) (p w : Word) : raw (fixed body) r p w 0 = none := by
  rw [diagonal,approx_zero]

variable {body}

theorem agrees (h : Local body) (t n : Nat) (le : t ≤ n) :
    Agree (approx body n) (fixed body) t := by
  induction t generalizing n with
  | zero =>
    intro r p w s hs
    have e : s = 0 := by omega
    rw [e,zero,approx_zero]
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      intro r p w s hs
      cases Nat.lt_or_eq_of_le hs with
      | inl lt => exact ih _ (by omega) _ _ _ _ (by omega)
      | inr eq =>
        have left := ih n (by omega)
        have right := ih t (by omega)
        rw [eq,diagonal,approx_step,approx_step,
          left r p w t (Nat.le_refl _),right r p w t (Nat.le_refl _)]
        rw [h _ _ _ left, h _ _ _ right]

theorem step (h : Local body) (r : Order) (p w : Word) (t : Nat) :
    raw (fixed body) r p w (t+1) =
      (raw (fixed body) r p w t).orElse (fun _ => body (fixed body) r p (aux r w) t) := by
  rw [diagonal,approx_step,← diagonal,h _ _ _ (agrees h t t (Nat.le_refl _))]

theorem persists (h : Local body) (r : Order) : Persists (raw (fixed body) r) := by
  intro p w s x hit t le
  induction le with
  | refl => exact hit
  | step _ ih => rw [step h,ih]; rfl

theorem first_hit (h : Local body) {r : Order} {p w : Word} {t : Nat} {x : Word}
    (suc : raw (fixed body) r p w t = some x) :
    ∃ s < t, body (fixed body) r p (aux r w) s = some x := by
  induction t with
  | zero => rw [zero] at suc; contradiction
  | succ t ih =>
    rw [step h] at suc
    cases eq : raw (fixed body) r p w t with
    | none => rw [eq] at suc; exact ⟨t,by omega,suc⟩
    | some y =>
      rw [eq] at suc
      obtain ⟨s,lt,hs⟩ := ih (eq.trans suc)
      exact ⟨s,by omega,hs⟩

theorem next_hit (h : Local body) {r : Order} {p w : Word} {t : Nat} {x : Word}
    (keep : Persists (body (fixed body) r))
    (hit : body (fixed body) r p (aux r w) t = some x) :
    raw (fixed body) r p w (t+1) = some x := by
  rw [step h,hit]
  cases eq : raw (fixed body) r p w t with
  | none => rfl
  | some y =>
    obtain ⟨s,lt,hs⟩ := first_hit h eq
    exact (keep p (aux r w) s y hs t (Nat.le_of_lt lt)).symm.trans hit


/-- The absolute outputs are independent of the extra argument, even if
the supplied functional would have used it. -/
theorem plain_ignore (body : Machines → Order → Steps) (p w : Word) :
    (fixed body).plain p w = (fixed body).plain p [] := rfl

theorem pf_ignore (body : Machines → Order → Steps) (p w : Word) :
    (fixed body).pf p w = (fixed body).pf p [] := rfl

/-! Exact costs. Step-bounded simulation is executable. Taking the
minimum over all successful programs, without a bound on their running
time, is a mathematical definition, not an effective operation. -/

private theorem shortest_exists (m : Steps) (keep : Persists m)
    (all : ∀ x y, ∃ p t, m p y t = some x) :
    ∃ c, Shortest m c := by
  let Success (x y : Word) (n : Nat) :=
    ∃ p t, m p y t = some x ∧ p.length = n
  have has (x y : Word) : ∃ n, Success x y n := by
    obtain ⟨p,t,h⟩ := all x y
    exact ⟨_,p,t,h,rfl⟩
  have ex (x y : Word) : ∃ n, Success x y n ∧ ∀ k, Success x y k → n ≤ k :=
    leastNat (has x y)
  let c := fun x y => Classical.choose (ex x y)
  refine ⟨c,keep,?_,fun x y => (Classical.choose_spec (ex x y)).1⟩
  intro p y t x h
  exact (Classical.choose_spec (ex x y)).2 _ ⟨p,t,h,rfl⟩

private theorem discard_aux {m : Steps} {c}
    (h : Shortest m c) (eq : ∀ p w, m p w = m p []) :
    Shortest m (fun x _ => c x []) := by
  refine ⟨h.keep,?_,?_⟩
  · intro p y t x h₁
    rw [eq p y] at h₁
    exact h.lower p [] t x h₁
  · intro x y
    obtain ⟨p,t,s,l⟩ := h.attain x []
    exact ⟨p,t,by rw [eq p y]; exact s,l⟩

theorem lengths_exist (h : Local body)
    (all : ∀ r x y, ∃ p t, raw (fixed body) r p y t = some x) :
    ∃ K, Lengths (fixed body) K := by
  obtain ⟨rel,hrel⟩ := shortest_exists _ (persists h .rel) (all .rel)
  obtain ⟨plain,hplain⟩ := shortest_exists _ (persists h .plain) (all .plain)
  obtain ⟨pf,hpf⟩ := shortest_exists _ (persists h .pf) (all .pf)
  exact ⟨⟨rel, (plain · []), (pf · [])⟩, hrel,
    discard_aux hplain (fun _ _ => rfl),discard_aux hpf (fun _ _ => rfl)⟩

end Balance_Game.Machine
