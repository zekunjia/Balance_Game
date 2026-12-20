import Balance_Game.TrackGame
import Balance_Game.TrackTape

/-!
# Playing strategies on schedules and querying them on a bare tape

Newest rounds come first. Encode a round as 0·1^a·0·1^d, where d=0
is a pass and d=j+1 is a reply at j. The second input is the current
site in unary. The answer uses that same pass/reply convention.
-/
namespace Balance_Game.Bare
open Balance_Game.Balance Balance_Game.Degrees
open Balance_Game.Machine.Turing (unary)

instance trEmit : Tr emit := by
  rw [show emit = fun r xs => opt xs (fun d => (Letter.D,d) :: xs) r by
    funext r xs; cases r <;> rfl]
  track

instance trEvents : Tr events := by
  have eq : events = fld [] (fun p _ es => emit p.2 ((Letter.A,p.1) :: es)) := by
    funext h
    induction h with
    | nil => rfl
    | cons r h ih => cases r; rw [events,fld,ih]
  rw [eq]
  track

instance trProject : Tr project := by
  have eq : project = fun y => fld []
      (fun p _ w => if p.2 ≤ y then p.1 :: w else w) := by
    funext y h
    induction h with
    | nil => rfl
    | cons r h ih => cases r; rw [project,fld,ih]
  rw [eq]
  arithTrack

instance trLetterRun : Tr Balance.run := by
  have eq : Balance.run = fun c => fld 0 (fun b _ n => if b = c then n+1 else 0) := by
    funext c w
    induction w with
    | nil => rfl
    | cons b w ih => rw [Balance.run,fld,ih]
  rw [eq]
  arithTrack

instance trHistory : Tr history := by
  have eq : history = fun σ e => iter []
      (fun s h => opt h (fun a =>
        if (Letter.A,a) ∈ events h then h else (a,σ h a) :: h) (e s)) := by
    funext σ e s
    induction s with
    | zero => rfl
    | succ s ih => rw [history,iter,ih]; cases e s <;> rfl
  rw [eq]
  arithTrack

instance trTrace : Tr trace := by unfold trace; track
instance trSites : Tr sites := by unfold sites; arithTrack
instance trPlayed : Tr played := by unfold played; track
instance trReported : Tr reported := by unfold reported; arithTrack

def replyNumber (r : Option Nat) := opt 0 Nat.succ r
def fromNumber (n : Nat) := if n = 0 then none else some n.pred
def encodeReply (r : Option Nat) : Word := unary (replyNumber r)
def decodeReply (w : Word) := fromNumber w.length

instance trReplyNumber : Tr replyNumber := by unfold replyNumber; track
instance trFromNumber : Tr fromNumber := by unfold fromNumber; arithTrack
instance trEncodeReply : Tr encodeReply := by unfold encodeReply; track
instance trDecodeReply : Tr decodeReply := by unfold decodeReply; track

theorem from_number (r : Option Nat) : fromNumber (replyNumber r) = r := by cases r <;> rfl

theorem decode_reply (r : Option Nat) : decodeReply (encodeReply r) = r := by
  simp [decodeReply,encodeReply,unary,from_number]

def encodeHistory (h : List Round) : Word :=
  h.flatMap fun p => false :: (unary p.1 ++ false :: encodeReply p.2)

private def fields : Word → Nat × List Nat :=
  List.foldr (fun b s => pick b (s.1+1,s.2) (0,s.1::s.2)) (0,[])

private def rounds : List Nat → Option Nat × List Round :=
  List.foldr (fun n s =>
    opt (some n,s.2) (fun d => (none,(n,fromNumber d)::s.2)) s.1) (none,[])

def decodeHistory (w : Word) := (rounds (fields w).2).2

instance trEncodeHistory : Tr encodeHistory := by unfold encodeHistory; track
instance trDecodeHistory : Tr decodeHistory := by unfold decodeHistory rounds fields; track

private theorem fields_unary (n : Nat) (w : Word) :
    fields (unary n ++ w) = ((fields w).1+n,(fields w).2) := by
  induction n with
  | zero => simp [unary]
  | succ n ih =>
    rw [show unary (n+1) = true :: unary n by exact List.replicate_succ]
    rw [List.cons_append]
    change ((fields (unary n ++ w)).1+1,(fields (unary n ++ w)).2) = _
    rw [ih]; rfl

private theorem fields_field (n : Nat) (w : Word) (e : (fields w).1 = 0) :
    fields (false :: (unary n ++ w)) = (0,n :: (fields w).2) := by
  change (0,(fields (unary n ++ w)).1 :: (fields (unary n ++ w)).2) = _
  rw [fields_unary,e,Nat.zero_add]

private theorem roundTrip (h : List Round) :
    (fields (encodeHistory h)).1 = 0 ∧ (rounds (fields (encodeHistory h)).2) = (none,h) := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons r h ih =>
    have step : fields (encodeHistory (r::h)) =
        (0,r.1 :: replyNumber r.2 :: (fields (encodeHistory h)).2) := by
      rw [show encodeHistory (r::h) =
        false :: (unary r.1 ++ false :: (unary (replyNumber r.2) ++ encodeHistory h)) by
          simp [encodeHistory,encodeReply]]
      rw [fields_field _ _ rfl,fields_field _ _ ih.1]
    rw [step]
    have step' (a d : Nat) : rounds (a :: d :: (fields (encodeHistory h)).2) =
        (none,(a,fromNumber d)::h) := by
      unfold rounds at *
      simp only [List.foldr_cons]
      rw [ih.2]
      rfl
    exact ⟨rfl,by rw [step',from_number]⟩

theorem decode_history (h : List Round) : decodeHistory (encodeHistory h) = h := by
  unfold decodeHistory
  rw [(roundTrip h).2]

def strategySteps (σ : Strategy) : Steps := fun p w _ =>
  some (encodeReply (σ (decodeHistory p) w.length))

instance trStrategySteps : Tr strategySteps := by unfold strategySteps; track

theorem strategySteps_ok (σ : Strategy) (h : List Round) (a t : Nat) :
    strategySteps σ (encodeHistory h) (unary a) t = some (encodeReply (σ h a)) := by
  simp [strategySteps,decode_history,unary]

end Balance_Game.Bare
