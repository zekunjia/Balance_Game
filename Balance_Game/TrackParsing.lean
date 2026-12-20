import Balance_Game.TrackSyntax

/-! Tracking the actual self-delimiting codec. All equations below
are extensional on arbitrary input, including malformed code words. -/
namespace Balance_Game.Bare
open Balance_Game.Degrees Balance_Game.Machine Balance_Game.Machine.HeaderCode

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

instance trUnary : Tr unary := by
  have eq : unary = fun n => iter [false] (fun _ xs => true::xs) n := by
    funext n
    induction n <;> simp [unary,iter, *]
  rw [eq]
  track

instance trLit : Tr lit := by unfold lit; track

instance trOrderTag : Tr orderTag := by
  have eq : orderTag = fun r =>
      pick (asOrder r).1 [true,false] (pick (asOrder r).2 [true,true] [false]) := by
    funext r; cases r <;> rfl
  rw [eq]
  track

instance trHeight : Tr height := by
  have eq : height = foldTerm (fun _ => 1) (fun x y => max x y + 1)
      (fun _ x => x+1) Nat.succ Nat.succ Nat.succ (fun _ x y => max x y + 1) := by
    funext u
    induction u <;> simp [foldTerm,height, *]
  rw [eq]
  track

instance trTreeBody : Tr HeaderCode.body := by
  have eq : HeaderCode.body = foldTerm
      (fun n => false :: false :: false :: unary n)
      (fun x y => false :: false :: true :: (x ++ y))
      (fun b x => false :: true :: false :: b :: x)
      (fun x => false :: true :: true :: x)
      (fun x => true :: false :: false :: x)
      (fun x => true :: false :: true :: x)
      (fun r x y => true :: true :: false :: (orderTag r ++ x ++ y)) := by
    funext u
    induction u <;> simp [foldTerm,HeaderCode.body, *]
  rw [eq]
  track

instance trTree : Tr tree := by unfold tree; track

instance trTestCode : Tr testCode := by
  have eq : testCode = caseTest [false]
      (fun r x y i => true :: (orderTag r ++ tree x ++ tree y ++ unary i)) := by
    funext g; cases g <;> rfl
  rw [eq]
  track

instance trEncode : Tr encode := by
  have eq : encode = caseHeader
      (fun x => false :: false :: false :: lit x)
      (fun i => false :: false :: true :: unary i)
      (fun x => false :: true :: false :: lit x)
      [false,true,true]
      (fun b => [true,false,false,b])
      (fun b => [true,false,true,b])
      (fun p a b => [true,true,false,p,a,b])
      (fun x y g s j => true :: true :: true ::
        (tree x ++ tree y ++ testCode g ++ unary s ++ unary j)) := by
    funext h; cases h <;> rfl
  rw [eq]
  track

instance trReadNat : Tr readNat := by
  have eq : readNat = fld (none : Option (Nat × Word)) (fun b p x =>
      pick b (x.map fun u => (u.1+1,u.2)) (some (0,p))) := by
    funext w
    induction w with
    | nil => rfl
    | cons b bs ih => cases b <;> rw [readNat,fld,← ih] <;> rfl
  rw [eq]
  track

instance trReadLit : Tr readLit := by
  have eq : readLit = fun w => (readNat w).bind fun a =>
      if a.1 ≤ a.2.length then some (a.2.take a.1,a.2.drop a.1) else none := by rfl
  rw [eq]
  arithTrack

variable {α : Type} [Rep α]

private def readBit (f : Bool → Word → Option α) (w : Word) :=
  opt none (fun b => f b w.tail) w.head?

instance trReadBit : Tr (@readBit α) := by unfold readBit; track

private def chooseBit (zero one : Word → Option α) :=
  readBit (fun b => pick b one zero)

instance trChooseBit : Tr (@chooseBit α) := by unfold chooseBit; track

instance trReadOrder : Tr readOrder := by
  have eq : readOrder = chooseBit (fun p => some (.rel,p))
      (chooseBit (fun p => some (.plain,p)) (fun p => some (.pf,p))) := by
    funext w
    cases w with
    | nil => rfl
    | cons b w =>
      cases b with
      | false => rfl
      | true => cases w with
        | nil => rfl
        | cons b _ => cases b <;> rfl
  rw [eq]
  track


private abbrev Reader (α : Type) := Word → Option (α × Word)

private def descendOnce (d : Reader Term) : Reader Term :=
  chooseBit
    (chooseBit
      (chooseBit
        (fun p => (readNat p).map fun a => (.source a.1,a.2))
        (fun p => (d p).bind fun a => (d a.2).bind fun b => some (.union a.1 b.1,b.2)))
      (chooseBit
        (readBit fun b p => (d p).map fun a => (.pad b a.1,a.2))
        (fun p => (d p).map fun a => (.strip a.1,a.2))))
    (chooseBit
      (chooseBit
        (fun p => (d p).map fun a => (.serial a.1,a.2))
        (fun p => (d p).map fun a => (.reply a.1,a.2)))
      (chooseBit
        (fun p => (readOrder p).bind fun r => (d r.2).bind fun a =>
          (d a.2).bind fun b => some (.priority r.1 a.1 b.1,b.2))
        (fun _ => none)))

instance trDescendOnce : Tr descendOnce := by unfold descendOnce; track

private theorem descend_next (n : Nat) : descend (n+1) = descendOnce (descend n) := by
  funext w
  cases w with
  | nil => rfl
  | cons a w => cases w with
    | nil => cases a <;> rfl
    | cons b w => cases w with
      | nil => cases a <;> cases b <;> rfl
      | cons c w =>
        cases a <;> cases b <;> cases c <;> first | rfl | (cases w <;> rfl)

instance trDescend : Tr descend := by
  have eq : descend = iter (fun _ => none) (fun _ => descendOnce) := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih => rw [iter,descend_next,ih]
  rw [eq]
  track

instance trReadTree : Tr readTree := by
  have eq : readTree = fun w => (readNat w).bind (fun a => descend a.1 a.2) := rfl
  rw [eq]
  track

instance trReadTest : Tr readTest := by
  have eq : readTest = chooseBit (fun p => some (.always,p)) (fun p =>
      (readOrder p).bind fun r => (readTree r.2).bind fun x => (readTree x.2).bind fun y =>
        (readNat y.2).bind fun i => some (.record r.1 x.1 y.1 i.1,i.2)) := by
    funext w
    cases w with
    | nil => rfl
    | cons b _ => cases b <;> rfl
  rw [eq]
  track

instance trReadHeader : Tr readHeader := by
  have eq : readHeader = chooseBit
      (chooseBit
        (chooseBit
          (fun p => (readLit p).map fun a => (.literal a.1,a.2))
          (fun p => (readNat p).map fun a => (.base a.1,a.2)))
        (chooseBit
          (fun p => (readLit p).map fun a => (.post a.1,a.2))
          (fun p => some (.copy,p))))
      (chooseBit
        (chooseBit
          (readBit fun b p => some (.project b,p))
          (readBit fun b p => some (.unpack b,p)))
        (chooseBit
          (readBit fun p => readBit fun a => readBit fun b q => some (.pack p a b,q))
          (fun p => (readTree p).bind fun x => (readTree x.2).bind fun y =>
            (readTest y.2).bind fun g => (readNat g.2).bind fun s => (readNat s.2).bind fun j =>
              some (.simulate x.1 y.1 g.1 s.1 j.1,j.2)))) := by
    funext w
    cases w with
    | nil => rfl
    | cons a w => cases w with
      | nil => cases a <;> rfl
      | cons b w => cases w with
        | nil => cases a <;> cases b <;> rfl
        | cons c w =>
          cases a <;> cases b <;> cases c <;> try rfl
          all_goals cases w with
            | nil => rfl
            | cons _ w => first
              | rfl
              | cases w with
                | nil => rfl
                | cons _ w => cases w <;> rfl
  rw [eq]
  track

instance trParse : Tr parse := by
  have eq : parse = fun p => (readHeader p).bind fun a =>
      if p = encode a.1 ++ a.2 then some a else none := by
    funext p
    unfold parse
    cases readHeader p with
    | none => rfl
    | some a => cases a; rfl
  rw [eq]
  arithTrack

end Balance_Game.Bare
