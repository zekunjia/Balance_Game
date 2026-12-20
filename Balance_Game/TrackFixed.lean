import Balance_Game.TrackStreams

/-! Every finite approximation of the clocked interpreter, uniformly in
the functional and bound, followed by diagonalization. No appeal to
unbounded minimum lengths or the halting predicate. -/
namespace Balance_Game.Bare
open Balance_Game.Degrees Balance_Game.Degrees.Compiler Balance_Game.Machine

instance trAux : Tr aux := by
  rw [show aux = fun r w => byOrder w [] [] r by funext r w; cases r <;> rfl]
  track

private def columns (g : Order → Steps) : Machines :=
  ⟨g .rel, fun p _ => g .plain p [], fun p _ => g .pf p []⟩

instance trColumns : Tr columns := by unfold columns; track

private def transition (f : Machines → Order → Steps) (M : Machines)
    (r : Order) (p w : Word) : Nat → Option Word :=
  iter none (fun s _ => opt (f M r p w s) some (raw M r p w s))

instance trTransition : Tr transition := by unfold transition; track

private theorem transition_eq (f : Machines → Order → Steps) (M : Machines)
    (r : Order) (p w : Word) :
    (fun t => match t with
      | 0 => none
      | s+1 => (raw M r p w s).orElse (fun _ => f M r p w s)) = transition f M r p w := by
  funext t
  cases t with
  | zero => rfl
  | succ t =>
    simp only [transition,iter]
    cases raw M r p w t <;> rfl

instance trApprox : Tr approx := by
  have e : approx = fun f => iter (columns (fun _ _ _ _ => none))
      (fun _ M => columns (transition f M)) := by
    funext f n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iter,← ih]
      have t := funext (fun r => funext fun p => funext fun w =>
        transition_eq f (approx f n) r p w)
      rw [← t]
      rfl
  rw [e]
  track

instance trFixed : Tr fixed := by
  rw [show fixed = fun f => columns (fun r p w t => raw (approx f t) r p w t) from rfl]
  track

end Balance_Game.Bare
