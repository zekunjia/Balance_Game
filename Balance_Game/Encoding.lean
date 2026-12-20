import Balance_Game.Language

/-!
# Self-delimiting instruction headers

A natural is unary with a zero terminator, and a literal bit string
carries its exact length.  Parsing an instruction leaves the remainder
of the program untouched; in particular, the unbounded argument of a
postprocessor does not need a separate length field.
-/
namespace Balance_Game.Machine
open Balance_Game.Degrees

/-! Public under a nested namespace so that the bare-machine compiler
can reason about exactly the same parser, including malformed inputs. -/
namespace HeaderCode

def unary : Nat → Word
  | 0 => [false]
  | n+1 => true :: unary n

def readNat : Word → Option (Nat × Word)
  | [] => none
  | false :: p => some (0,p)
  | true :: p => (readNat p).map fun (n,q) => (n+1,q)

private theorem read_unary (n : Nat) (p : Word) : readNat (unary n ++ p) = some (n,p) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unary,readNat,ih]

def lit (w : Word) := unary w.length ++ w

def readLit (w : Word) : Option (Word × Word) := do
  let (n,p) ← readNat w
  if n ≤ p.length then some (p.take n,p.drop n) else none

private theorem read_lit (w p : Word) : readLit (lit w ++ p) = some (w,p) := by
  simp [readLit,lit,read_unary]

def orderTag : Order → Word
  | .rel => [false]
  | .plain => [true,false]
  | .pf => [true,true]

def readOrder : Word → Option (Order × Word)
  | false :: p => some (.rel,p)
  | true :: false :: p => some (.plain,p)
  | true :: true :: p => some (.pf,p)
  | _ => none

private theorem read_order (r : Order) (p : Word) :
    readOrder (orderTag r ++ p) = some (r,p) := by cases r <;> rfl

/-- Each tree is preceded by a bound on the recursive descent.  A
corrupted program cannot ask the parser to follow a cycle. -/
def height : Term → Nat
  | .source _ => 1
  | .union x y | .priority _ x y => max (height x) (height y) + 1
  | .pad _ x | .strip x | .serial x | .reply x => height x + 1

def body : Term → Word
  | .source n => false :: false :: false :: unary n
  | .union x y => false :: false :: true :: (body x ++ body y)
  | .pad b x => false :: true :: false :: b :: body x
  | .strip x => false :: true :: true :: body x
  | .serial x => true :: false :: false :: body x
  | .reply x => true :: false :: true :: body x
  | .priority r x y => true :: true :: false :: (orderTag r ++ body x ++ body y)

def descend : Nat → Word → Option (Term × Word)
  | 0, _ => none
  | n+1, w =>
    match w with
    | false :: false :: false :: p => (readNat p).map fun (i,q) => (.source i,q)
    | false :: false :: true :: p => do
      let (x,q) ← descend n p
      let (y,u) ← descend n q
      return (.union x y,u)
    | false :: true :: false :: b :: p => (descend n p).map fun (x,q) => (.pad b x,q)
    | false :: true :: true :: p => (descend n p).map fun (x,q) => (.strip x,q)
    | true :: false :: false :: p => (descend n p).map fun (x,q) => (.serial x,q)
    | true :: false :: true :: p => (descend n p).map fun (x,q) => (.reply x,q)
    | true :: true :: false :: p => do
      let (r,q) ← readOrder p
      let (x,u) ← descend n q
      let (y,v) ← descend n u
      return (.priority r x y,v)
    | _ => none

private theorem descend_ok (x : Term) (p : Word) (n : Nat) (h : height x ≤ n) :
    descend n (body x ++ p) = some (x,p) := by
  induction x generalizing n p with
  | source i =>
    cases n with
    | zero => simp [height] at h
    | succ n => simp [body,descend,read_unary]
  | union x y ix iy | priority _ x y ix iy =>
    cases n with
    | zero => simp [height] at h
    | succ n =>
      have hx : height x ≤ n := by simp only [height] at h; omega
      have hy : height y ≤ n := by simp only [height] at h; omega
      simp [body,descend,read_order,ix _ _ hx,iy _ _ hy]
  | pad _ x ix | strip x ix | serial x ix | reply x ix =>
    cases n with
    | zero => simp [height] at h
    | succ n =>
      have hx : height x ≤ n := by simp only [height] at h; omega
      simp [body,descend,ix _ _ hx]

def tree (x : Term) := unary (height x) ++ body x

def readTree (w : Word) : Option (Term × Word) := do
  let (n,p) ← readNat w
  descend n p

private theorem read_tree (x : Term) (p : Word) :
    readTree (tree x ++ p) = some (x,p) := by
  simp [readTree,tree,read_unary,descend_ok _ _ _ (Nat.le_refl _)]

def testCode : Test → Word
  | .always => [false]
  | .record r x y i => true :: (orderTag r ++ tree x ++ tree y ++ unary i)

def readTest : Word → Option (Test × Word)
  | [] => none
  | false :: p => some (.always,p)
  | true :: p => do
    let (r,q) ← readOrder p
    let (x,u) ← readTree q
    let (y,v) ← readTree u
    let (i,w) ← readNat v
    return (.record r x y i,w)

private theorem read_test (g : Test) (p : Word) :
    readTest (testCode g ++ p) = some (g,p) := by
  cases g <;> simp [readTest,testCode,read_order,read_tree,read_unary]

end HeaderCode
open HeaderCode

def encode : Header → Word
  | .literal x => false :: false :: false :: lit x
  | .base i => false :: false :: true :: unary i
  | .post q => false :: true :: false :: lit q
  | .copy => [false,true,true]
  | .project b => [true,false,false,b]
  | .unpack b => [true,false,true,b]
  | .pack p a b => [true,true,false,p,a,b]
  | .simulate x y g s j => true :: true :: true ::
      (tree x ++ tree y ++ testCode g ++ unary s ++ unary j)

namespace HeaderCode

def readHeader : Word → Option (Header × Word)
  | false :: false :: false :: p => (readLit p).map fun (x,q) => (.literal x,q)
  | false :: false :: true :: p => (readNat p).map fun (i,q) => (.base i,q)
  | false :: true :: false :: p => (readLit p).map fun (x,q) => (.post x,q)
  | false :: true :: true :: p => some (.copy,p)
  | true :: false :: false :: b :: p => some (.project b,p)
  | true :: false :: true :: b :: p => some (.unpack b,p)
  | true :: true :: false :: p :: a :: b :: q => some (.pack p a b,q)
  | true :: true :: true :: p => do
    let (x,q) ← readTree p
    let (y,u) ← readTree q
    let (g,v) ← readTest u
    let (s,w) ← readNat v
    let (j,z) ← readNat w
    return (.simulate x y g s j,z)
  | _ => none

private theorem read_header (h : Header) (p : Word) :
    readHeader (encode h ++ p) = some (h,p) := by
  cases h <;> simp [encode,readHeader,read_lit,read_unary,read_tree,read_test]

end HeaderCode

/-- Reject noncanonical encodings, e.g. a tree with an inflated height field. -/
def parse (p : Word) : Option (Header × Word) :=
  match readHeader p with
  | none => none
  | some (h,q) => if p = encode h ++ q then some (h,q) else none

theorem parse_ok (h : Header) (p : Word) : parse (encode h ++ p) = some (h,p) := by
  simp [parse,read_header]

theorem parse_sound {p : Word} {h : Header} {q : Word} :
    parse p = some (h,q) → p = encode h ++ q := by
  unfold parse
  split
  · simp
  · split
    · intro e
      cases e
      assumption
    · simp

theorem positive (h : Header) : 0 < (encode h).length := by cases h <;> simp [encode]

theorem parse_iff (p : Word) (h : Header) (q : Word) :
    parse p = some (h,q) ↔ p = encode h ++ q :=
  ⟨parse_sound,by rintro rfl; exact parse_ok _ _⟩

theorem unique_header {h k : Header} {p q : Word}
    (e : encode h ++ p = encode k ++ q) : h = k ∧ p = q := by
  have u := parse_ok h p
  rw [e,parse_ok] at u
  exact Prod.mk.inj (Option.some.inj u.symm)

theorem prefix_free {h k : Header} {p : Word}
    (e : encode h ++ p = encode k) : h = k ∧ p = [] :=
  unique_header (by simpa using e)

end Balance_Game.Machine
