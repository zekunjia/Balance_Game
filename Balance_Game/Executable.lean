import Balance_Game.TrackDefense
import Balance_Game.TrackPlay
import Balance_Game.TrackParsing
import Balance_Game.TrackFixed
import Balance_Game.Semi
import Balance_Game.Bridge

namespace Balance_Game.Bare
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2200000
open Balance_Game.Degrees Balance_Game.Degrees.Compiler Balance_Game.Machine

theorem tapeDefense :
    ∃ P : Turing.Program, ∀ h a x,
      (∃ t, Turing.run P (encodeHistory h) (Turing.unary a) t = some x) ↔
      x = encodeReply (Balance.defense h a) := by
  obtain ⟨P,h⟩ := realize (show Tr (strategySteps Balance.defense) by track)
    (by intro p w s x e t le; exact e)
  refine ⟨P,fun hist a x => ?_⟩
  rw [← h]
  simp [strategySteps_ok,eq_comm]

instance : Tr Main.basis := by
  rw [show Main.basis = Basis.mk Turing.source (fun i =>
    byOrder (Turing.table i) (Turing.table i) (filtered (Turing.table i))) by
    unfold Main.basis; congr 1; funext i r; cases r <;> rfl]
  track

instance : Tr Machine.eval := by
  rw [show Machine.eval = fun B σ M => foldTerm B.source cup
    (fun p X t => pad p (X t)) (fun X t => strip (X t))
    (fun X => reported (serial X)) (fun X => played σ (serial X) Balance.Letter.D)
    (fun r => admitted (trial M) r) by
      funext B σ M e; induction e <;> simp [Machine.eval,foldTerm, *]]
  track

instance : Tr post := by
  rw [show post = fun M r q p w b => (raw M r p w b).bind (fun y => M.rel q y b) by rfl]
  track

def enabled (B : Basis) (σ : Balance.Strategy) (M : Machines) (a : Test) (n t : Nat) :=
  allow (test B σ M a) n t

instance : Tr enabled := by
  rw [show enabled = fun B σ M => caseTest (fun _ _ => true)
      (fun r x y i n t => decide (n ≤ marks (trial M) r
        (Machine.eval B σ M x) (Machine.eval B σ M y) i t)) by
    funext B σ M a; cases a <;> rfl]
  arithTrack


instance : Tr extraTest := by unfold extraTest; arithTrack
def simulate (B : Basis) (σ : Balance.Strategy) (M : Machines)
    (x y : Term) (g : Test) (s j : Nat) : Steps :=
  search (Machine.eval B σ M x) (Machine.eval B σ M y) (test B σ M g) s j

instance : Tr simulate := by
  rw [show simulate = fun B σ M x y g S j (_ : Word) w b =>
    let X := Machine.eval B σ M x
    let Y := Machine.eval B σ M y
    (scan (fun s => decide (S ≤ s) && enabled B σ M g w.length s &&
      (pre (Y s) w.length == w)) b).bind (fun s =>
      (scan (extraTest X w.length s j) b).bind (fun t => some (pre (X t) w.length))) by rfl]
  arithTrack

def relative (m : Steps) : Order → Steps := byOrder m (fun _ _ _ => none) (fun _ _ _ => none)
instance : Tr relative := by unfold relative; track

instance : Tr execute := by
  rw [show execute = fun B σ M =>
    caseHeader (fun x _ p _ _ => if p = [] then some x else none)
      B.machines (fun q r => post M r q)
      (relative (fun _ w _ => some w))
      (fun p => relative (fun _ w _ => some (mask p w)))
      (fun p => relative (fun _ w _ => some (unpack p w)))
      (fun p a b => relative (fun _ w _ => some (pack p a b w)))
      (fun x y g s j => relative (simulate B σ M x y g s j)) by
      funext B σ M h r; cases h <;> cases r <;> rfl]
  arithTrack

instance : Tr body := by
  rw [show body = fun B σ M r p w t =>
    opt none (fun z => execute B σ M z.1 r z.2 w t) (parse p) by
      funext B σ M r p w t; unfold body; cases parse p with
      | none => rfl
      | some z => cases z; rfl]
  track

instance : Tr U := by unfold U; track
instance : Tr Main.machines := by unfold Main.machines; track

theorem orderTr (r : Order) : Tr r := by cases r <;> infer_instance
theorem term (e : Term) : Tr e := by
  induction e with
  | source n => track
  | union x y a b => exact ((show Tr Term.union by infer_instance).apply a).apply b
  | pad p x h =>
    have q : Tr p := by cases p <;> infer_instance
    exact ((show Tr Term.pad by infer_instance).apply q).apply h
  | strip x h => exact (show Tr Term.strip by infer_instance).apply h
  | serial x h => exact (show Tr Term.serial by infer_instance).apply h
  | reply x h => exact (show Tr Term.reply by infer_instance).apply h
  | priority r x y a b =>
    exact (((show Tr Term.priority by infer_instance).apply (orderTr r)).apply a).apply b


end Balance_Game.Bare
