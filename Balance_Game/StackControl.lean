import Balance_Game.Stack

/-! Continuation-passing control for the four-stack language. An address
is the current list of commands. The set of possible addresses is finite
even in the presence of nested loops. A loop reuses its own address. -/
namespace Balance_Game.Stack.Tape

deriving instance DecidableEq for Cmd
abbrev Address := List Cmd

inductive Op where
  | jump (next : Address)
  | add (r : Reg) (b : Bool) (next : Address)
  | take (r : Reg) (empty no yes : Address)
deriving DecidableEq

def decode : Address → Op
  | [] => .jump []
  | .skip :: k => .jump k
  | .fail :: k => .jump (.fail :: k)
  | .seq f g :: k => .jump (f :: g :: k)
  | .push r b :: k => .add r b k
  | .pop r e f g :: k => .take r (e :: k) (f :: k) (g :: k)
  | .loop r f :: k => .take r (.loop r f :: k) k (f :: .loop r f :: k)

def exec (o : Op) (s : Store) : Address × Store :=
  match o with
  | .jump k => (k,s)
  | .add r b k => (k,put s r (b :: get s r))
  | .take r e f g =>
    match get s r with
    | [] => (e,s)
    | false :: xs => (f,put s r xs)
    | true :: xs => (g,put s r xs)

def next (q : Address) (s : Store) := exec (decode q) s

def region : Cmd → Address → List Address
  | .seq f g, k => (.seq f g :: k) :: (region f (g::k) ++ region g k)
  | .pop r e f g, k => (.pop r e f g :: k) :: (region e k ++ region f k ++ region g k)
  | .loop r f, k => (.loop r f :: k) :: region f (.loop r f :: k)
  | c, k => [c :: k]

def labels : Address → List Address
  | [] => [[]]
  | f :: k => region f k ++ labels k

def Safe (Q : List Address) (q : Address) := ∀ a ∈ labels q, a ∈ Q

theorem Safe.here {Q : List Address} {q : Address} (h : Safe Q q) : q ∈ Q := by
  apply h
  cases q with
  | nil => simp [labels]
  | cons c _ => cases c <;> simp [labels,region]

theorem Safe.next {Q : List Address} {q : Address} (h : Safe Q q) (s : Store) :
    Safe Q (Tape.next q s).1 := by
  intro a ha
  apply h
  cases q with
  | nil => exact ha
  | cons c k =>
    cases c <;> simp only [Tape.next,decode,exec] at ha
    all_goals try split at ha
    all_goals simp only [labels,region,List.mem_append,List.mem_cons] at ha ⊢ <;> grind

inductive Walk : Address → Store → Address → Store → Prop where
  | refl : Walk q s q s
  | step : Walk (next q s).1 (next q s).2 k t → Walk q s k t

theorem Walk.trans {q k u : Address} {s t v : Store}
    (h : Walk q s k t) (g : Walk k t u v) : Walk q s u v := by
  induction h with
  | refl => exact g
  | step _ ih => exact .step (ih g)

theorem walk_of_run {f : Cmd} {s t : Store} (h : Run f s t) (k : Address) :
    Walk (f::k) s k t := by
  induction h generalizing k with
  | skip => exact .step .refl
  | push => exact .step .refl
  | empty he _ ih => apply Walk.step; simpa only [next,decode,exec,he] using ih k
  | no he _ ih => apply Walk.step; simpa only [next,decode,exec,he] using ih k
  | yes he _ ih => apply Walk.step; simpa only [next,decode,exec,he] using ih k
  | seq _ _ ih ig => exact .step ((ih _).trans (ig _))
  | done he => apply Walk.step; simp only [next,decode,exec,he]; exact .refl
  | more he _ _ ih ig =>
    apply Walk.step
    simp only [next,decode,exec,he]
    exact (ih _).trans (ig _)

inductive Finishes : Address → Store → Store → Prop where
  | nil : Finishes [] s s
  | cons : Run f s t → Finishes k t u → Finishes (f::k) s u

theorem before {q : Address} {s t : Store}
    (h : Finishes (next q s).1 (next q s).2 t) : Finishes q s t := by
  cases q with
  | nil => exact h
  | cons c k =>
    cases c with
    | fail => exact h
    | skip => exact .cons .skip h
    | push => exact .cons .push h
    | seq f g =>
      change Finishes (f::g::k) s t at h
      cases h with
      | cons hf h =>
        cases h with
        | cons hg h => exact .cons (.seq hf hg) h
    | pop r e f g =>
      simp only [next,decode,exec] at h
      split at h
      · cases h with | cons hc h => exact .cons (.empty (by assumption) hc) h
      · cases h with | cons hc h => exact .cons (.no (by assumption) hc) h
      · cases h with | cons hc h => exact .cons (.yes (by assumption) hc) h
    | loop r f =>
      simp only [next,decode,exec] at h
      split at h
      · exact h
      · exact .cons (.done (by assumption)) h
      · cases h with
        | cons hf h =>
          cases h with
          | cons hl h => exact .cons (.more (by assumption) hf hl) h

theorem Walk.finishes {q k : Address} {s t u : Store}
    (h : Walk q s k t) (g : Finishes k t u) : Finishes q s u := by
  induction h with
  | refl => exact g
  | step _ ih => exact before (ih g)

theorem run_of_walk {f : Cmd} {s t : Store} (h : Walk [f] s [] t) : Run f s t := by
  cases h.finishes .nil with
  | cons hf rest => cases rest; exact hf

end Balance_Game.Stack.Tape
