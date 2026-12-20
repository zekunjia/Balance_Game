import Balance_Game.TrackTurn

/-! Compilation of the complete balance defense, including the price
journal, the last-payment cut, both receiver paths and the assignment
of charges to variation and site accounts. -/

namespace Balance_Game.Bare
open Balance_Game.Balance Balance_Game.Funding Balance_Game.Decision

instance trVariationScale : Tr Variation.scale := by unfold Variation.scale; track
instance trCommonPath : Tr Decision.common := by unfold Decision.common; track
instance trDecisionPath : Tr Decision.path := by unfold Decision.path; track

instance trDecisionLeft : Tr left? := by
  unfold left? onM Node.within Node.has marked
  ratTrack

instance trDecisionRight : Tr right? := by
  unfold right? onX Node.within Node.has marked
  ratTrack

instance trDecisionTarget : Tr target := by
  have eq : target = fun s cut m u =>
      let site := (atSite 0 u,false)
      let node := fun v : Node => (v,true)
      if u < m.support.hi then
        opt (opt site node (right? s cut m.owner u)) node (left? s cut m.owner u)
      else site := by
    funext s cut m u
    unfold target
    cases left? s cut m.owner u <;> cases right? s cut m.owner u <;> rfl
  rw [eq]
  arithTrack

instance trFlowAmount : Tr Balance_Game.Flow.amount := by unfold Balance_Game.Flow.amount; track
instance trFlowReceived : Tr Balance_Game.Flow.received := by unfold Balance_Game.Flow.received; ratTrack

instance trTurnMin : Tr Turn.m := by unfold Turn.m; track
instance trTurnD : Tr Turn.d := by unfold Turn.d; track
instance trTurnDispatch : Tr Turn.dispatch := by unfold Turn.dispatch; track
instance trTurnReceiver : Tr Turn.receiver := by unfold Turn.receiver; track
instance trTurnCharges : Tr Turn.charges := by unfold Turn.charges; ratTrack
instance trTurnInput : Tr Turn.input := by unfold Turn.input; ratTrack

instance trTrim : Tr Replay.trim := by
  have eq : Replay.trim = fun y => fld [] (fun o h old =>
      onOp (fun _ => old) (fun _ d => if d ≤ y then o::h else old) o) := by
    funext y xs
    induction xs with
    | nil => rfl
    | cons o xs ih => cases o <;> rw [Replay.trim,fld,ih] <;> rfl
  rw [eq]
  arithTrack

/-- A clocked reconstruction of the account state. Both recursive inputs,
including the trimmed history, are strictly shorter than the current list. -/
private def journal : Nat → List Op → State :=
  iter (fun _ => Funding.initial)
    (fun _ prev => fld Funding.initial (fun o p _ =>
      onOp (fun _ => prev p)
        (fun x _ =>
          if (dense? p x).isSome then prev p else
            Funding.step (prev p) (Turn.mk p x (prev p) (prev (Replay.trim x p))).input) o))

private instance trJournal : Tr journal := by unfold journal; arithTrack

private theorem journal_correct (n : Nat) (h : List Op) (fit : h.length ≤ n) :
    Replay.now h = journal n h := by
  induction n generalizing h with
  | zero =>
    cases h with
    | nil => rw [Replay.now]; rfl
    | cons _ _ => simp at fit
  | succ n ih =>
    cases h with
    | nil => rw [Replay.now]; rfl
    | cons o h =>
      have le : h.length ≤ n := by simpa using fit
      cases o with
      | release a =>
        rw [Replay.now,ih _ le]
        rfl
      | pay x d =>
        have fitCut := Nat.le_trans (Replay.length_trim x h) le
        rw [Replay.now,ih _ le,ih _ fitCut]
        rfl

instance trNow : Tr Replay.now := by
  have eq : Replay.now = fun h => journal h.length h :=
    funext fun h => journal_correct _ _ (Nat.le_refl _)
  rw [eq]
  track

instance trPlan : Tr Replay.plan := by unfold Replay.plan; track
instance trRoute : Tr Replay.route := by unfold Replay.route; track
instance trSelection : Tr Replay.pick := by unfold Replay.pick; track
instance trAllocator : Tr Balance.allocator := by unfold Balance.allocator; track
instance trDefense : Tr Balance.defense := by unfold Balance.defense; track

/-- A single combinator covers every represented input to the defense,
not only those lying on legal plays. The response at each input is
unique by determinism of combinator application. -/
theorem defense_program : ∃ c : V, Holds Balance.defense c := trDefense.un

#print axioms defense_program

end Balance_Game.Bare
