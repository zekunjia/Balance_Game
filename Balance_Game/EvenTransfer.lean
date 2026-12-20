import Balance_Game.Even
import Balance_Game.Transfer
import Balance_Game.Executable

/-!
# Computing an even-game reply on a bare Turing machine

A finite history contains Player 1's offers, newest first. Player 2's prior
replies need not be supplied: they are determined by the same strategy.
The two tape inputs are the history and the current offer; the output is the
reply in unary. Neither the machine nor the encoding requires a value of k.
-/

namespace Balance_Game.Even
open Balance_Game.Bare Balance_Game.Degrees Balance_Game.Machine
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

/-- Reconstruct the internal state in chronological order. -/
def replay (s : Strategy) : List (List Nat) → s.State
  | [] => s.init
  | xs :: h => (s.step (replay s h) xs).2

def answer (s : Strategy) (h : List (List Nat)) (xs : List Nat) :=
  (s.step (replay s h) xs).1

def replies (s : Strategy) : List (List Nat) → List Nat
  | [] => []
  | xs :: h => answer s h xs :: replies s h

inductive LegalHistory (k : Nat) : List (List Nat) → Prop
  | nil : LegalHistory k []
  | play {h xs} : LegalHistory k h → Offer k h.flatten xs → LegalHistory k (xs :: h)

theorem reachable_replay (s : Strategy) {k : Nat} {h : List (List Nat)}
    (hh : LegalHistory k h) : Reachable k s (replay s h) h.flatten (replies s h) := by
  induction hh with
  | nil => exact .nil
  | play _ hx ih => exact .play ih hx

/-- Every state in the winning-strategy specification is obtained by replay. -/
theorem replay_of_reachable {s : Strategy} {k : Nat} {z : s.State} {past played : List Nat}
    (r : Reachable k s z past played) :
    ∃ h, LegalHistory k h ∧ replay s h = z ∧ h.flatten = past ∧ replies s h = played := by
  induction r with
  | nil => exact ⟨[], .nil, rfl, rfl, rfl⟩
  | @play z past played xs _ hx ih =>
    obtain ⟨h, hh, rfl, rfl, rfl⟩ := ih
    exact ⟨xs :: h, .play hh hx, rfl, rfl, rfl⟩

/- Reuse the pair encoding on the tape. A pair (0, none)
starts a row, and (n, some 0) represents a site n. Empty offers and zero
sites round-trip too, so no legality assumptions are needed for decoding. -/
private def row (xs : List Nat) : List Balance.Round :=
  (0, none) :: xs.map (fun x => (x, some 0))

def encodeOffers (h : List (List Nat)) : Word := encodeHistory (h.flatMap row)

private def rows : List Balance.Round → List Nat × List (List Nat) :=
  List.foldr (fun p s =>
    opt ([], s.1 :: s.2) (fun _ => (p.1 :: s.1, s.2)) p.2) ([], [])

def decodeOffers (w : Word) := (rows (decodeHistory w)).2

private theorem rows_sites (xs : List Nat) (r : List Balance.Round) :
    rows (xs.map (fun x => (x, some 0)) ++ r) =
      (xs ++ (rows r).1, (rows r).2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.cons_append]
    unfold rows at *
    rw [List.foldr_cons, ih]
    rfl

private theorem rows_roundTrip (h : List (List Nat)) :
    rows (h.flatMap row) = ([], h) := by
  induction h with
  | nil => rfl
  | cons xs h ih =>
    rw [List.flatMap_cons]
    unfold row at *
    rw [List.cons_append]
    have e := rows_sites xs (h.flatMap (fun l => (0,none) :: l.map (fun x => (x, some 0))))
    rw [ih, List.append_nil] at e
    unfold rows at *
    rw [List.foldr_cons, e]
    rfl

theorem decode_offers (h : List (List Nat)) : decodeOffers (encodeOffers h) = h := by
  rw [decodeOffers, encodeOffers, decode_history, rows_roundTrip]

def encodeOffer (xs : List Nat) := encodeOffers [xs]
def decodeOffer (w : Word) := (decodeOffers w).headD []

theorem decode_offer (xs : List Nat) : decodeOffer (encodeOffer xs) = xs := by
  rw [decodeOffer, encodeOffer, decode_offers]
  rfl

/-- Exact halting and output semantics, including on histories not arising in play. -/
def Computes (P : Turing.Program) (s : Strategy) : Prop :=
  ∀ h xs x, (∃ t, Turing.run P (encodeOffers h) (encodeOffer xs) t = some x) ↔
    x = Turing.unary (answer s h xs)

/-- On every legal turn the machine halts with a fresh legal reply. -/
theorem Computes.reply {P : Turing.Program} {s : Strategy} {k : Nat}
    (hp : Computes P s) (hw : Winning k s) {h : List (List Nat)} {xs : List Nat}
    (hh : LegalHistory k h) (hx : Offer k h.flatten xs) :
    ∃ d, Reply (replies s h) xs d ∧
      ∃ t, Turing.run P (encodeOffers h) (encodeOffer xs) t = some (Turing.unary d) :=
  ⟨answer s h xs, hw (reachable_replay s hh) hx, (hp h xs _).mpr rfl⟩

local instance : Tr encodeOffers := by unfold encodeOffers row; track
local instance : Tr decodeOffers := by unfold decodeOffers rows; track
local instance : Tr encodeOffer := by unfold encodeOffer; track
local instance : Tr decodeOffer := by unfold decodeOffer; track

/-- A single representation of persistent states works for initialization
and for every subsequent step. -/
private def Runnable {S T : Type} [Rep T] (init : S) (step : S → List Nat → T × S) : Prop :=
  ∃ r : Rep S, letI := r; Tr init ∧ Tr step

private theorem tape_of_runnable (s : Strategy) (run : Runnable s.init s.step) :
    ∃ P, Computes P s := by
  obtain ⟨r, hi, hs⟩ := run
  letI := r
  haveI : Tr s.init := hi
  haveI : Tr s.step := hs
  haveI : Tr (replay s) := by
    rw [show replay s = fld s.init (fun xs _ z => (s.step z xs).2) by
      funext h; induction h <;> simp [replay, fld, *]]
    track
  haveI : Tr (answer s) := by unfold answer; track
  let m : Steps := fun p w _ => some (Turing.unary (answer s (decodeOffers p) (decodeOffer w)))
  obtain ⟨P,h⟩ := realize (show Tr m by unfold m; track)
    (by intro p w a x e t le; exact e)
  refine ⟨P,fun hist xs x => ?_⟩
  rw [← h]
  simp [m, decode_offers, decode_offer, eq_comm]

section TransferRules

open Transfer
variable {a b c p q t w C n : Nat}

private def RunsBatch (f : Batch a b p q) := Runnable f.init f.step
private def RunsRule (R : BlockRule C n) := Runnable R.init R.step

instance trTransferTick : Tr Transfer.tick := by unfold Transfer.tick; arithTrack

local instance : Tr Transfer.pick := by
  rw [show Transfer.pick = fun u z p =>
    iter z (fun n y => if u (z+n) < p then z+n else y) by
      funext u z p m; induction m <;> simp [Transfer.pick, iter, *]]
  arithTrack

local instance : Tr room := by unfold room; track

private theorem runsBundle (f : Batch a 1 p q) (m : Nat) (hm : 0 < m)
    (hf : RunsBatch f) : RunsBatch (bundle f m hm) := by
  obtain ⟨r, hi, hs⟩ := hf
  letI := r
  haveI : Tr f.init := hi
  haveI : Tr f.step := hs
  refine ⟨inferInstanceAs (Rep (f.State × Counts × Counts)), ?_, ?_⟩
  · change Tr (f.init, (fun _ : Nat => 0), (fun _ : Nat => 0))
    track
  · change Tr (fun (s : f.State × Counts × Counts) (xs : List Nat) =>
      let us := xs.map (room s.2.1 m p)
      let y := f.step s.1 us
      (y.1.map (· / m), y.2, tick s.2.1 us, tick s.2.2 y.1))
    track

private theorem runsGroups (f : Batch a b p q) (n : Nat)
    (hf : RunsBatch f) : RunsBatch (groupBatch f n) := by
  obtain ⟨r, hi, hs⟩ := hf
  letI := r
  haveI : Tr f.step := hs
  refine ⟨r, hi, ?_⟩
  change Tr (fun s xs => groups f s xs n)
  let base : f.State → List Nat → List Nat × f.State := fun s _ => ([], s)
  let advance : Nat → (f.State → List Nat → List Nat × f.State) →
      f.State → List Nat → List Nat × f.State := fun _ g s xs =>
    let y := f.step s (xs.take a)
    let z := g y.2 (xs.drop a)
    (y.1 ++ z.1, z.2)
  rw [show (fun s xs => groups f s xs n) = iter base advance n by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iter, ← ih]
      rfl]
  unfold base advance
  track

private theorem runsChain (f : Batch a b p q) (g : Batch b c t w) (budget : q ≤ t)
    (hf : RunsBatch f) (hg : RunsBatch g) : RunsBatch (chain f g budget) := by
  obtain ⟨rf, fi, fs⟩ := hf
  obtain ⟨rg, gi, gs⟩ := hg
  letI := rf
  letI := rg
  haveI : Tr f.init := fi
  haveI : Tr f.step := fs
  haveI : Tr g.init := gi
  haveI : Tr g.step := gs
  refine ⟨inferInstanceAs (Rep (f.State × g.State)), ?_, ?_⟩
  · change Tr (f.init, g.init)
    track
  · change Tr (fun (s : f.State × g.State) xs =>
      let y := f.step s.1 xs
      let z := g.step s.2 y.1
      (z.1, y.2, z.2))
    track

private theorem runsRule (f : Batch n 1 p q) (hp : C ≤ p) (hq : q ≤ C / 2)
    (hf : RunsBatch f) : RunsRule (asRule f hp hq) := by
  obtain ⟨r, hi, hs⟩ := hf
  letI := r
  haveI : Tr f.step := hs
  refine ⟨r, hi, ?_⟩
  change Tr (fun s xs => ((f.step s xs).1.headD 0, (f.step s xs).2))
  track

private theorem runsSix (f : FiveRooms) (hf : RunsBatch f) : RunsRule (six f) := by
  unfold six
  dsimp only
  apply runsRule
  repeat' first | apply runsChain | apply runsGroups | exact runsBundle _ _ _ hf

end TransferRules

local instance : Tr block := by unfold block; track
local instance : Tr uniq := by
  rw [show uniq = fld [] (fun x xs ys => if x ∈ xs then ys else x :: ys) by
    funext xs; induction xs <;> simp [uniq, fld, *]]
  arithTrack
local instance : Tr met := by unfold met; arithTrack
local instance : Tr interior := by unfold interior; track
local instance : Tr site := by unfold site; track

private theorem runsStrategy {C n : Nat} (R : BlockRule C n) (h : RunsRule R) :
    Runnable (strategy R).init (strategy R).step := by
  obtain ⟨r, hi, hs⟩ := h
  letI := r
  haveI : Tr R.init := hi
  haveI : Tr R.step := hs
  refine ⟨inferInstanceAs (Rep (R.State × (Nat → Nat))), ?_, ?_⟩
  · change Tr (R.init, fun _ : Nat => 0)
    track
  · change Tr (fun (z : R.State × (Nat → Nat)) xs =>
      let y := R.step z.1 (interior C n xs)
      (site C y.1 z.2, y.2, fun a => if a = y.1 then z.2 a + 1 else z.2 a))
    arithTrack

/-- Compiling the six-stage transfer needs only the code for the one
persistent five-room machine. No game parameter is supplied to the tape. -/
theorem tapeSix (f : Transfer.FiveRooms) [Rep f.State] [Tr f.init] [Tr f.step] :
    ∃ P, Computes P (strategy (Transfer.six f)) :=
  tape_of_runnable _ (runsStrategy _ (runsSix f ⟨inferInstance, inferInstance, inferInstance⟩))

end Balance_Game.Even
