import Balance_Game.StackMotion

/-!
# Compiling a four-stack command to one ordinary Turing machine

The same finite table works for all inputs. One instruction simulates in
a strictly positive finite number of ticks, so infinite internal loops
cannot create spurious successes. No decoding machine is assumed.
-/
namespace Balance_Game.Stack.Tape
open Balance_Game.Machine Balance_Game.Machine.Turing

variable {c : Cmd} {q k : Address} {z : List Nat}

private theorem top_ok (s : Store) : (pack s).headD 0 < 4 := by
  have good := pack_ok s
  cases eq : pack s with
  | nil => exact Nat.zero_lt_succ _
  | cons a xs => rw [eq] at good; exact good.head.2

theorem main_tick (hq : q ∈ labels [c]) (ne : q ≠ []) (s : Store) (z : List Nat) :
    tick (compile c) (config c q s z) =
      execute c z (pack s).tail (dispatch q ((pack s).headD 0) (decode q)) :=
  tick_eq (m:=.main q) hq (by simp [ne]) z (top_ok s) _

private theorem seek {r : Reg} (hq : q ∈ labels [c]) (s : Store) (z : List Nat)
    (act : dispatch q ((pack s).headD 0) (decode q) =
      ((pack s).headD 0,.stay,.seek q (count r))) :
    Trip c (execute c z (pack s).tail (dispatch q ((pack s).headD 0) (decode q)))
      (fwd c (.seek q 0) ((beforeReg s r).reverse ++ z) (field (get s r) ++ afterReg s r)) := by
  rw [act]
  exact seek_reg hq s r z

private theorem write (hq : q ∈ labels [c]) (hk : k ∈ labels [c]) (p : Pad z)
    (s : Store) (r : Reg) (b : Bool) (o : decode q = .add r b k) :
    Trip c (execute c z (pack s).tail (dispatch q ((pack s).headD 0) (decode q)))
      (config c k (put s r (b :: get s r)) z.tail) := by
  refine (seek (r:=r) hq s z (by rw [o];rfl)).trans ?_
  rw [config,changed]
  generalize get s r = xs
  have h := (pre_ok s r).rev
  have small : symbol b < 4 := Nat.lt_trans (symbol_ok b).2 (by decide)
  have e := insert hk h p (field xs ++ afterReg s r) small
  rw [List.reverse_reverse] at e
  have rest : field xs ++ afterReg s r ≠ [] := by simp [field]
  have hread : (field xs ++ afterReg s r).headD 0 < 4 := by
    cases xs with
    | nil => exact (by decide : 3 < 4)
    | cons x => exact Nat.lt_trans (symbol_ok x).2 (by decide)
  apply Trip.step (tick_eq (m:=.seek q 0) ⟨hq,by decide⟩ (by simp) _ hread _)
  rw [act,o,operate]
  have front {xs : List Nat} (h : xs ≠ []) : xs.headD 0 :: xs.tail = xs := by
    cases xs <;> simp_all
  rw [execute,front rest]
  exact e

private theorem skip_empty (hq : q ∈ labels [c]) (hk : k ∈ labels [c]) (p : Pad z)
    (s : Store) (r : Reg) (f g : Address) (o : decode q = .take r k f g)
    (empty : get s r = []) :
    Trip c (execute c z (pack s).tail (dispatch q ((pack s).headD 0) (decode q)))
      (config c k s (0::z.tail)) := by
  refine (seek (r:=r) hq s z (by rw [o];rfl)).trans ?_
  rw [config,layout s r,empty]
  apply Trip.step (tick_eq (m:=.seek q 0) ⟨hq,by decide⟩ (by simp) _ (by decide : 3 < 4) _)
  rw [act,o,operate,if_pos rfl]
  have e := back hk (pre_ok s r).rev p (3::afterReg s r)
  rw [List.reverse_reverse] at e
  exact e

private theorem pop_bit (hq : q ∈ labels [c]) (p : Pad z)
    (s : Store) (r : Reg) (e f g : Address) (o : decode q = .take r e f g)
    (b : Bool) (xs : Word) (bits : get s r = b::xs)
    (hk : (if b then g else f) ∈ labels [c]) :
    Trip c (execute c z (pack s).tail (dispatch q ((pack s).headD 0) (decode q)))
      (config c (if b then g else f) (put s r xs) (0::0::z.tail)) := by
  refine (seek (r:=r) hq s z (by rw [o];rfl)).trans ?_
  rw [config,changed,bits]
  have small : symbol b < 4 := Nat.lt_trans (symbol_ok b).2 (by decide)
  have go := remove hk (pre_ok s r).rev p (field xs ++ afterReg s r) small
  rw [List.reverse_reverse] at go
  apply Trip.step (tick_eq (m:=.seek q 0) ⟨hq,by decide⟩ (by simp) _ small _)
  rw [act,o]
  cases b <;> exact go

theorem simulate (safe : Safe (labels [c]) q) (ne : q ≠ []) (s : Store) (p : Pad z) :
    ∃ z', Pad z' ∧ Trip c (tick (compile c) (config c q s z))
      (config c (next q s).1 (next q s).2 z') := by
  rw [main_tick safe.here ne]
  have hk : (next q s).1 ∈ labels [c] := (safe.next s).here
  unfold next at hk ⊢
  cases o : decode q with
  | jump k => exact ⟨_,p,.refl⟩
  | add r b k =>
    rw [o] at hk
    exact ⟨_,p.tail,by simpa only [o] using write safe.here hk p s r b o⟩
  | take r e f g =>
    rw [o] at hk
    simp only [exec] at hk ⊢
    cases w : get s r with
    | nil =>
      rw [w] at hk
      exact ⟨_,p.tail.more,by simpa only [o] using skip_empty safe.here hk p s r f g o w⟩
    | cons b xs =>
      rw [w] at hk
      cases b with
      | false => exact ⟨_,p.tail.more.more,by simpa only [o] using pop_bit safe.here p s r e f g o false xs w hk⟩
      | true => exact ⟨_,p.tail.more.more,by simpa only [o] using pop_bit safe.here p s r e f g o true xs w hk⟩


private theorem main_alive (c : Cmd) {q : Address} (ne : q ≠ []) (s : Store) (z : List Nat) :
    (config c q s z).state ≠ 0 := by
  change number c (.main q) ≠ 0
  cases q with
  | nil => contradiction
  | cons f k => simp [number]

variable {s t : Store} {p w x : Word} {n : Nat}

private theorem ticks (safe : Safe (labels [c]) q) (ne : q ≠ []) (pad : Pad z)
    (arrived : clock (compile c) p w n = config c q s z) :
    ∃ m > n, ∃ y, Pad y ∧ clock (compile c) p w m =
      config c (next q s).1 (next q s).2 y := by
  obtain ⟨y,py,trip⟩ := simulate safe ne s pad
  have eq : clock (compile c) p w (n+1) = tick (compile c) (config c q s z) := by
    rw [clock,arrived]
  obtain ⟨m,hi,new⟩ := trip.clock eq
  exact ⟨m,hi,y,py,new⟩

private theorem forward (walk : Walk q s k t)
    (safe : Safe (labels [c]) q) (pad : Pad z)
    (arrived : clock (compile c) p w n = config c q s z) :
    ∃ m y, Pad y ∧ clock (compile c) p w m = config c k t y := by
  induction walk generalizing n z with
  | refl => exact ⟨n,z,pad,arrived⟩
  | @step q s k t _ ih =>
    by_cases e : q = []
    · subst q; exact ih safe pad arrived
    · obtain ⟨m,_,y,py,g⟩ := ticks safe e pad arrived
      exact ih (safe.next s) py g

private theorem decode_bits (x : Word) (r : List Nat) : bits (field x ++ r) = x := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · exact congrArg (false :: ·) ih
    · exact congrArg (true :: ·) ih

theorem output (arrived : clock (compile c) p w n = config c [] s z) :
    Turing.run (compile c) p w n = some s.a := by
  rw [Turing.run,arrived]
  change (if (0:Nat) = 0 then some (bits ((pack s).headD 0 :: (pack s).tail)) else none) = _
  have join : (pack s).headD 0 :: (pack s).tail = pack s := by
    have hit := nonempty s
    cases eq : pack s with
    | nil => contradiction
    | cons => rfl
  rw [if_pos rfl,join,layout s .a]
  exact congrArg some (decode_bits _ _)

/-- At a nonempty command address we spend at least one clock tick
before the next command. Once the tape has already halted, that is
impossible. This is the reverse simulation, including nontermination. -/
private theorem backward {m : Nat}
    (safe : Safe (labels [c]) q) (pad : Pad z)
    (arrived : clock (compile c) p w n = config c q s z)
    (success : Turing.run (compile c) p w m = some x) :
    ∃ t, Walk q s [] t ∧ t.a = x := by
  generalize ef : m-n = fuel
  induction fuel using Nat.strongRecOn generalizing n q s z with
  | ind fuel ih =>
    by_cases e : q = []
    · subst q
      have hit := output arrived
      have equal := (persist (compile c) p w n s.a hit (max n m) (by omega)).symm.trans
        (persist (compile c) p w m x success (max n m) (by omega))
      exact ⟨s,.refl,Option.some.inj equal⟩
    have lt : n < m := by
      apply Nat.lt_of_not_ge
      intro le
      have halt : (clock (compile c) p w m).state = 0 := succeeds.mp ⟨x,success⟩
      have eq := (halted _ halt n le).symm.trans arrived
      exact main_alive c e s z (eq ▸ halt)
    obtain ⟨j,hj,y,py,f⟩ := ticks safe e pad arrived
    obtain ⟨t,g,tout⟩ := ih (m-j) (by omega) (safe.next s) py f rfl
    exact ⟨t,.step g,tout⟩

theorem correct (c : Cmd) (p w x : Word) :
    Output c p w x ↔ ∃ t, Turing.run (compile c) p w t = some x := by
  have hs : Safe (labels [c]) [c] := fun _ h => h
  have pz : Pad [0] := by simp [Pad]
  obtain ⟨n,_,e⟩ := (boot c p w).clock (n:=0) (p:=p) (w:=w) rfl
  constructor
  · rintro ⟨s,h,rfl⟩
    obtain ⟨m,y,_,f⟩ := forward (walk_of_run h []) hs pz e
    exact ⟨m,output f⟩
  · rintro ⟨m,g⟩
    obtain ⟨s,h,hx⟩ := backward hs pz e g
    exact ⟨s,run_of_walk h,hx⟩

end Balance_Game.Stack.Tape

namespace Balance_Game.Stack

theorem toTape (c : Cmd) :
    ∃ P : Balance_Game.Machine.Turing.Program, ∀ p w x, Output c p w x ↔
      ∃ t, Balance_Game.Machine.Turing.run P p w t = some x :=
  ⟨Tape.compile c,Tape.correct c⟩

end Balance_Game.Stack
