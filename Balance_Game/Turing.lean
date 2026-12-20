import Balance_Game.Instructions

/-!
# A numbered basis of ordinary deterministic Turing machines

One two-way infinite tape; nearest cells first in both lists. Missing
cells are blank (0). A program is a finite transition table. State 1
starts, state 0 halts. The first matching row is used; a missing row
loops. Symbols and states have natural-number *names*, but each program
can use only the finitely many names in its table and input convention.

On input (p,w), the head starts at the left of p·3·w, where bits are
written 1 and 2. At halt, read the contiguous bit string starting at
the head, moving right. The absolute modes supply the empty second word.
-/
namespace Balance_Game.Machine.Turing
open Balance_Game.Degrees Balance_Game.Degrees.Compiler

inductive Move where
  | left | stay | right
  deriving Repr, DecidableEq

structure Row where
  state : Nat
  read : Nat
  write : Nat
  move : Move
  next : Nat
  deriving Repr, DecidableEq

abbrev Program := List Row

structure Config where
  state : Nat
  left : List Nat
  head : Nat
  right : List Nat
  deriving Repr, DecidableEq

def symbol (bit : Bool) : Nat := if bit then 2 else 1

def start (p w : Word) : Config :=
  let tape := p.map symbol ++ 3 :: w.map symbol
  ⟨1,[],tape.headD 0,tape.tail⟩

def transition (c : Config) (r : Row) : Config :=
  match r.move with
  | .left => ⟨r.next, c.left.tail, c.left.headD 0, r.write :: c.right⟩
  | .stay => ⟨r.next, c.left, r.write, c.right⟩
  | .right => ⟨r.next, r.write :: c.left, c.right.headD 0, c.right.tail⟩

def rule (P : Program) (c : Config) :=
  P.find? fun r => r.state == c.state && r.read == c.head

def tick (P : Program) (c : Config) : Config :=
  if c.state = 0 then c else
  match rule P c with
  | none => c
  | some r => transition c r

def clock (P : Program) (p w : Word) : Nat → Config
  | 0 => start p w
  | t+1 => tick P (clock P p w t)

def bits : List Nat → Word
  | 1 :: tail => false :: bits tail
  | 2 :: tail => true :: bits tail
  | _ => []

def run (P : Program) : Steps := fun p w t =>
  let c := clock P p w t
  if c.state = 0 then some (bits (c.head :: c.right)) else none

theorem succeeds {P : Program} {p w : Word} {s : Nat} :
    (∃ x, run P p w s = some x) ↔ (clock P p w s).state = 0 := by
  simp only [run]
  split <;> simp_all

theorem halted (P : Program) {p w : Word} {s : Nat}
    (done : (clock P p w s).state = 0) (t : Nat) (le : s ≤ t) :
    clock P p w t = clock P p w s := by
  induction le with
  | refl => rfl
  | step _ ih => rw [clock,ih,tick,if_pos done]

theorem persist (P : Program) : Persists (run P) := by
  intro p w s x e t le
  have hi := halted P (p:=p) (w:=w) (s:=s) (succeeds.mp ⟨x,e⟩) t le
  simp only [run,hi] at e ⊢
  exact e

/-! ### Numbering

The natural constructor writes n zero bits and a delimiter, then the
code for the tail, low bit first. A header gives the number of rows.
Every index decodes; trailing bits need not be canonical. -/

private def packNat : Nat → Nat → Nat
  | 0, y => 2*y+1
  | n+1, y => 2*packNat n y

def unpair (z : Nat) : Nat × Nat :=
  if h : 0 < z ∧ z%2 = 0 then
    let r := unpair (z/2)
    (r.1+1,r.2)
  else (0,z/2)
termination_by z
decreasing_by omega

private theorem packed (x y : Nat) : 0 < packNat x y := by
  induction x <;> rw [packNat] <;> omega

private theorem unpair_pack (x y : Nat) : unpair (packNat x y) = (x,y) := by
  induction x with
  | zero =>
    rw [packNat,unpair, dif_neg (by omega)]
    exact Prod.ext rfl (by dsimp; omega)
  | succ x ih =>
    have h := packed x y
    rw [packNat,unpair,dif_pos (by omega),show 2*packNat x y / 2 = packNat x y by omega,ih]

private def dir : Move → Nat
  | .left => 0
  | .stay => 1
  | .right => 2

def fromDir : Nat → Move
  | 0 => .left
  | 1 => .stay
  | _ => .right

private def encode : Program → Nat
  | [] => 0
  | r :: ps => packNat r.state (packNat r.read (packNat r.write
      (packNat (dir r.move) (packNat r.next (encode ps)))))

def decode : Nat → Nat → Program
  | 0, _ => []
  | n+1, z =>
    let (s,z) := unpair z
    let (a,z) := unpair z
    let (b,z) := unpair z
    let (d,z) := unpair z
    let (q,z) := unpair z
    ⟨s,a,b,fromDir d,q⟩ :: decode n z

private theorem decode_encode (P : Program) : decode P.length (encode P) = P := by
  induction P with
  | nil => rfl
  | cons r rs ih =>
    have eq : fromDir (dir r.move) = r.move := by cases r.move <;> rfl
    simp only [List.length_cons,encode,decode,unpair_pack,eq,ih]

def index (P : Program) := packNat P.length (encode P)

def program (i : Nat) : Program := decode (unpair i).1 (unpair i).2

theorem program_index (P : Program) : program (index P) = P := by
  simp only [program,index,unpair_pack,decode_encode]

def table (i : Nat) : Steps := run (program i)

theorem table_index (P : Program) : table (index P) = run P := by
  rw [table,program_index]

theorem numbered (P : Program) : ∃ i, table i = run P := ⟨index P,table_index P⟩

theorem stable (i : Nat) : Persists (table i) := persist _


/-! ### C.e. sets as domains

Natural input a is the first word of a 1s; the condition is empty.
Membership in the source stream at step t is a bounded halting test. -/

def unary (a : Nat) : Word := List.replicate a true

def source (i : Nat) : Stream := fun t a =>
  (table i (unary a) [] t).isSome

def Enumerable (x : SetBits) : Prop :=
  ∃ P : Program, ∀ a : Nat, x a = true ↔ ∃ t, (clock P (unary a) [] t).state = 0

theorem source_hit (i a s : Nat) :
    source i s a = true ↔ (clock (program i) (unary a) [] s).state = 0 :=
  Option.isSome_iff_exists.trans succeeds

theorem source_zero (i : Nat) : source i 0 = bottom := by
  rfl

theorem source_mono (i : Nat) : inc (source i) := by
  intro s t le a e
  have h := (source_hit i a s).mp e
  rw [source_hit,halted _ h t le]
  exact h

theorem source_approx (i : Nat) (x : SetBits) :
    Approx (source i) x ↔
      ∀ a, x a = true ↔ ∃ t, (clock (program i) (unary a) [] t).state = 0 := by
  constructor
  · intro app a
    obtain ⟨s,hit⟩ := app.lim (a+1)
    constructor
    · intro h
      have e := pre_eq.mp (hit s (Nat.le_refl _)) a (Nat.lt_succ_self a)
      exact ⟨s,(source_hit i a s).mp (e.trans h)⟩
    · rintro ⟨t,ht⟩
      have e := pre_eq.mp (hit (max t s) (by omega)) a (Nat.lt_succ_self a)
      exact e.symm.trans (app.mono t (max t s) (by omega) a ((source_hit i a t).mpr ht))
  · intro mem
    have one (a : Nat) : eventually (fun s => source i s a = x a) := by
      by_cases h : x a = true
      · obtain ⟨t,ht⟩ := (mem a).mp h
        exact ⟨t,fun s le => (source_mono i t s le a ((source_hit i a t).mpr ht)).trans h.symm⟩
      · refine ⟨0,fun s _ => Bool.eq_iff_iff.mpr ?_⟩
        exact iff_of_false (fun hs => h ((mem a).mpr ⟨s,(source_hit i a s).mp hs⟩)) h
    refine ⟨source_zero i,source_mono i,fun n => ?_⟩
    obtain ⟨s,eq⟩ := eventual_below one n
    exact ⟨s,fun t ht => pre_eq.mpr (eq t ht)⟩

theorem enumerable_iff (x : SetBits) : Enumerable x ↔ CE (fun U => ∃ i, source i = U) x := by
  constructor
  · rintro ⟨P,h⟩
    exact ⟨source (index P),⟨index P,rfl⟩,(source_approx _ _).mpr (by rw [program_index]; exact h)⟩
  · rintro ⟨_,⟨i,rfl⟩,app⟩
    exact ⟨program i,(source_approx _ _).mp app⟩


/-! ### Finite alphabet and finite control

This invariant rules out any use of a natural-number register hidden in
a tape cell or state. The two finite lists do not depend on input or time. -/

def alphabet (P : Program) : List Nat :=
  [0,1,2,3] ++ P.flatMap (fun r => [r.read,r.write])

def controls (P : Program) : List Nat :=
  [0,1] ++ P.flatMap (fun r => [r.state,r.next])

def Over (A xs : List Nat) : Prop := ∀ a ∈ xs, a ∈ A

structure Bounded (P : Program) (c : Config) : Prop where
  state : c.state ∈ controls P
  left : Over (alphabet P) c.left
  head : c.head ∈ alphabet P
  right : Over (alphabet P) c.right

private theorem tail_ok {A xs : List Nat} (ok : Over A xs) : Over A xs.tail :=
  fun _ m => ok _ (List.mem_of_mem_tail m)

private theorem front_ok {A xs : List Nat} (ok : Over A xs) (blank : 0 ∈ A) :
    xs.headD 0 ∈ A := by
  cases xs with
  | nil => exact blank
  | cons _ _ => exact ok _ (List.mem_cons_self ..)

private theorem cons_ok {A xs : List Nat} {z : Nat} (ok : Over A xs) (a : z ∈ A) :
    Over A (z :: xs) := by
  intro y m
  rcases List.mem_cons.mp m with rfl|e
  · exact a
  · exact ok _ e

private theorem bounded_start (P : Program) (p w : Word) : Bounded P (start p w) := by
  have b (x : Bool) : symbol x ∈ alphabet P := by cases x <;> simp [symbol,alphabet]
  have ok : Over (alphabet P) (p.map symbol ++ 3 :: w.map symbol) := by
    intro y h
    rcases List.mem_append.mp h with l|r
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp l
      exact b x
    rcases List.mem_cons.mp r with rfl|r
    · simp [alphabet]
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp r
    exact b x
  exact ⟨by simp [start,controls], by simp [start,Over],
    front_ok ok (by simp [alphabet]), tail_ok ok⟩

private theorem bounded_tick {P : Program} {c : Config} (ok : Bounded P c) :
    Bounded P (tick P c) := by
  rw [tick]
  split
  · exact ok
  cases h : rule P c with
  | none => exact ok
  | some r =>
    have mem : r ∈ P := List.mem_of_find?_eq_some h
    have st : r.next ∈ controls P := List.mem_append_right _
      (List.mem_flatMap.mpr ⟨r,mem,by simp⟩)
    have wr : r.write ∈ alphabet P := List.mem_append_right _
      (List.mem_flatMap.mpr ⟨r,mem,by simp⟩)
    have blank : 0 ∈ alphabet P := by simp [alphabet]
    simp only [transition]
    cases r.move with
    | left => exact ⟨st,tail_ok ok.left,front_ok ok.left blank,cons_ok ok.right wr⟩
    | stay => exact ⟨st,ok.left,wr,ok.right⟩
    | right => exact ⟨st,cons_ok ok.left wr,front_ok ok.right blank,tail_ok ok.right⟩

theorem finite_alphabet (P : Program) (p w : Word) (t : Nat) :
    Bounded P (clock P p w t) := by
  induction t with
  | zero => exact bounded_start P p w
  | succ _ ih => exact bounded_tick ih

end Balance_Game.Machine.Turing
