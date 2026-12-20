import Balance_Game.TrackEquality

/-!
# Tracking the finite transition-table evaluator

Every operation on a numbered single tape, including its program
decoder, is realized by bare combinators. The division-by-two
recursion for the number decoder is bounded by the input index itself.
-/

namespace Balance_Game.Bare
open Balance_Game.Machine.Turing

instance trSymbol : Tr symbol := by unfold symbol; arithTrack
instance trTapeStart : Tr start := by unfold start; track

instance trTapeTransition : Tr transition := by
  have eq : transition = fun c r =>
      pick (asMove r.move).1
        ⟨r.next, c.left, r.write, c.right⟩
        (pick (asMove r.move).2
          ⟨r.next, r.write :: c.left, c.right.headD 0, c.right.tail⟩
          ⟨r.next, c.left.tail, c.left.headD 0, r.write :: c.right⟩) := by
    funext c r
    unfold transition
    cases r.move <;> rfl
  rw [eq]
  track

instance trRule : Tr rule := by unfold rule; arithTrack

instance trTick : Tr tick := by
  have eq : tick = fun p c =>
      if c.state = 0 then c else opt c (transition c) (rule p c) := by
    funext p c
    unfold tick
    cases rule p c <;> rfl
  rw [eq]
  arithTrack

instance trClock : Tr clock := by
  have eq : clock = fun p x y => iter (start x y) (fun _ => tick p) := by
    funext p x y t
    induction t with
    | zero => rfl
    | succ t ih => rw [clock,iter,ih]
  rw [eq]
  track

instance trBits : Tr bits := by
  have eq : bits = fld [] (fun x _ xs =>
      if x = 1 then false :: xs else if x = 2 then true :: xs else []) := by
    funext xs
    induction xs with
    | nil => rfl
    | cons n xs ih =>
      match n with
      | 0 => rfl
      | 1 => rw [bits,fld,ih]; rfl
      | 2 => rw [bits,fld,ih]; rfl
      | _+3 => rfl
  rw [eq]
  arithTrack

instance trTapeRun : Tr Balance_Game.Machine.Turing.run := by unfold Balance_Game.Machine.Turing.run; arithTrack

private def boundedUnpair :=
  iter (fun _ : Nat => (0,0))
    (fun _ recu z =>
      if 0 < z ∧ z%2 = 0 then ((recu (z/2)).1+1,(recu (z/2)).2)
      else (0,z/2))

private theorem bounded_ok (n z : Nat) (h : z ≤ n) : unpair z = boundedUnpair n z := by
  induction n generalizing z with
  | zero =>
    have : z = 0 := by omega
    subst z
    rw [unpair,dif_neg (by omega)]
    rfl
  | succ n ih =>
    rw [unpair]
    unfold boundedUnpair
    rw [iter]
    by_cases e : 0 < z ∧ z%2 = 0
    · rw [dif_pos e,if_pos e,ih (z/2) (by omega)]
      rfl
    · rw [dif_neg e,if_neg e]

instance trUnpair : Tr unpair := by
  rw [show unpair = fun z => boundedUnpair z z by funext z; exact bounded_ok z z (Nat.le_refl z)]
  unfold boundedUnpair
  arithTrack

instance trFromDir : Tr fromDir := by
  have eq : fromDir = fun n => if n = 0 then Move.left else if n = 1 then Move.stay else Move.right := by
    funext n
    match n with
    | 0 | 1 | _+2 => rfl
  rw [eq]
  arithTrack

instance trDecode : Tr decode := by
  have eq : decode = iter (fun _ : Nat => ([] : Program))
      (fun _ recu z =>
        let s := unpair z
        let a := unpair s.2
        let b := unpair a.2
        let d := unpair b.2
        let q := unpair d.2
        Row.mk s.1 a.1 b.1 (fromDir d.1) q.1 :: recu q.2) := by
    funext n
    induction n with
    | zero => funext; rfl
    | succ n ih => funext z; rw [decode,iter,ih]
  rw [eq]
  track

instance trProgram : Tr program := by unfold program; track
instance trTable : Tr table := by unfold table; track
instance trTapeUnary : Tr unary := by unfold unary; track
instance trSource : Tr source := by unfold source; track

end Balance_Game.Bare
