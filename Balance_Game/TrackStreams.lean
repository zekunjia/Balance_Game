import Balance_Game.TrackEquality
namespace Balance_Game.Bare
open Balance_Game.Degrees Balance_Game.Degrees.Compiler

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

theorem getAt {α : Type} (l : List α) (i : Nat) (b : α) :
    l[i]?.getD b = l.getD i b := by simp [List.getD]

instance : Tr pre := by unfold pre; arithTrack
instance : Tr supBits := by unfold supBits; arithTrack
instance : Tr cup := by unfold cup; arithTrack
instance : Tr bottom := by unfold bottom; arithTrack
instance : Tr positive := by unfold positive; arithTrack
instance : Tr choose := by unfold choose; arithTrack
instance : Tr pad := by unfold pad; arithTrack
instance : Tr strip := by unfold strip; arithTrack
instance : Tr mask := by unfold mask; simp only [getAt]; arithTrack
instance : Tr unpack := by unfold unpack; simp only [getAt]; arithTrack
instance : Tr pack := by unfold pack; simp only [getAt]; arithTrack

instance : Tr runLen := by
  rw [show runLen = fun T => iter 0 (fun n r => if r = n ∧ T n then n+1 else r) by
    funext T n; induction n with
    | zero => rfl
    | succ n ih => rw [runLen,iter,ih]]
  arithTrack

instance : Tr changes := by
  rw [show changes = fun X n => iter 0 (fun s i =>
      i + if pre (X s) n = pre (X (s+1)) n then 0 else 1) by
    funext X n s; induction s with
    | zero => rfl
    | succ s ih => rw [changes,iter,ih]]
  arithTrack

instance : Tr programs := by
  rw [show programs = iter ([[]] : List Word) (fun _ l =>
    [] :: (l.map (false :: ·) ++ l.map (true :: ·))) by
    funext n; induction n with
    | zero => rfl
    | succ n ih => rw [programs,iter,ih]]
  track

instance : Tr lengths := by unfold lengths; arithTrack
instance : Tr current := by unfold current; arithTrack
instance : Tr frame := by unfold frame; arithTrack
instance : Tr reported := by unfold reported; arithTrack

def byOrder {α : Type} (x y z : α) (r : Order) :=
  pick (asOrder r).1 y (pick (asOrder r).2 z x)

instance {α : Type} [Rep α] : Tr (@byOrder α) := by unfold byOrder; track
instance : Tr raw := by
  rw [show raw = fun M => byOrder M.rel (fun p _ => M.plain p []) (fun p _ => M.pf p [])
    by funext M r; cases r <;> rfl]
  track



instance : Tr absTest := by
  rw [show absTest = fun m e s x y => opt false (fun a =>
    opt false (fun b => decide (a ≤ b+e)) (current m y [] s)) (current m x [] s) by
    funext m e s x y; unfold absTest; cases current m x [] s <;> cases current m y [] s <;> rfl]
  arithTrack

instance : Tr trial := by
  rw [show trial = fun M => byOrder (fun e s x y =>
    opt false (fun a => decide (a ≤ e)) (current M.rel x y s))
    (absTest M.plain) (absTest M.pf) by
    funext M r e s x y
    cases r with
    | rel => simp only [trial, byOrder,asOrder,pick,Bool.false_eq_true,if_false]; cases current M.rel x y s <;> rfl
    | plain | pf => rfl]
  arithTrack

instance : Tr checked := by unfold checked; arithTrack
instance : Tr build := by
  rw [show build = fun T r U V => iter (⟨bottom, fun _ => 0⟩ : Stage) (fun s p =>
    let l := fun i => max (p.L i)
      (if i/2 ≤ s then runLen (checked T r U V s p.D i) s else 0)
    ⟨fun a => if V s a then p.D a else V (s+1) a && choose s l a, l⟩) by
    funext T r U V n; induction n with
    | zero => rfl
    | succ n ih => rw [build,iter,ih]]
  arithTrack
instance : Tr admitted := by unfold admitted; arithTrack
instance : Tr marks := by unfold marks; arithTrack

instance : Tr serial := by
  rw [show serial = fun X k => opt none (fun s =>
    if X s (k-s*s) then some (k-s*s) else none) (frame k) by
    funext X k; unfold serial; cases frame k <;> rfl]
  arithTrack

instance : Tr scan := by
  rw [show scan = fun P => iter (if P 0 then some 0 else none)
    (fun t o => opt (if P (t+1) then some (t+1) else none) some o) by
      funext P t; induction t with
      | zero => rfl
      | succ n ih => rw [iter,scan,← ih]; cases scan P n <;> rfl]
  arithTrack

theorem prefixTest (p q : Word) [Decidable (List.IsPrefix p q)] :
    decide (List.IsPrefix p q) = eqb p (q.take p.length) :=
  decide_eq_decide.mpr List.prefix_iff_eq_take

open Balance_Game.Machine

instance : Tr filtered := by
  rw [show filtered = fun m p (_ : Word) s =>
    (scan (fun t => decide (p.length ≤ t) && (m p [] t).isSome) s).bind fun t =>
      if (programs t).any (fun q => decide
        (q ≠ p ∧ (List.IsPrefix p q ∨ List.IsPrefix q p)) && (m q [] t).isSome)
      then none else m p [] t by rfl]
  simp only [byPick,decAnd,Ne,decOr,decide_not,decLe,decEq,prefixTest]
  track


end Balance_Game.Bare
