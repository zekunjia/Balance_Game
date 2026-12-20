import Balance_Game.Stack
import Balance_Game.Transducer

/-!
# Tree transducers on four boolean stacks

A stores trees in preorder (false for a leaf, true for an internal
vertex); B holds suspended arguments. Neither stack needs an end marker.
C temporarily stores a reversal, with a tag before each bit, and D is a
counter of subtrees still to be scanned, or a single loop-control bit.
-/
namespace Balance_Game.TreeStack
open Balance_Game.Stack
open Balance_Game.Stack.Cmd
open Balance_Game.Bare (V Code word bit)

local infixr:60 " ;;ₛ " => Balance_Game.Stack.Cmd.seq

theorem deterministic {c : Cmd} {s t u : Store} (r : Run c s t) (q : Run c s u) :
    t = u := by
  induction r generalizing u <;> cases q <;> grind

private def tag : Word → Word → Word
  | [], y => y
  | b :: p, y => tag p (true :: b :: y)

private theorem tag_append (p q y : Word) : tag (p ++ q) y = tag q (tag p y) := by
  induction p generalizing y with
  | nil => rfl
  | cons b p ih => exact ih _

private def send (a b x : Bool) : Cmd :=
  (if a then push .a x else skip) ;;ₛ (if b then push .b x else skip)

private def drain (a b : Bool) : Cmd :=
  loop .c (pop .c fail (send a b false) (send a b true))

private def load (target : Bool) (p x : Word) : Word := if target then p ++ x else x

private theorem unload (a b : Bool) (x y p z : Word) (t : Store)
    (rest : Run (drain a b) ⟨load a p x,load b p y,z,[]⟩ t) :
    Run (drain a b) ⟨x,y,tag p z,[]⟩ t := by
  induction p generalizing z with
  | nil => simpa [tag,load] using rest
  | cons u p ih =>
    apply ih
    refine Run.more rfl ?_ rest
    cases u
    · apply Run.no rfl
      cases a <;> cases b <;> simp only [load] <;>
        first | exact .seq .push .push | exact .seq .push .skip |
          exact .seq .skip .push | exact .seq .skip .skip
    · apply Run.yes rfl
      cases a <;> cases b <;> simp only [load] <;>
        first | exact .seq .push .push | exact .seq .push .skip |
          exact .seq .skip .push | exact .seq .skip .skip

private theorem unload_all (a b : Bool) (x y p : Word) :
    Run (drain a b) ⟨x,y,tag p [false],[]⟩ ⟨load a p x,load b p y,[],[]⟩ :=
  unload _ _ _ _ _ _ _ (.done rfl)

def serial : V → Word
  | .nil => [false]
  | .pair x y => true :: (serial x ++ serial y)

private def on (b : Bool) (x y z w : Word) : Store :=
  if b then ⟨y,x,z,w⟩ else ⟨x,y,z,w⟩

private def source (b : Bool) : Reg := if b then .b else .a

private def emit (b : Bool) : Cmd := push .c b ;;ₛ push .c true

private def scan (b : Bool) : Cmd :=
  loop .d (pop (source b) fail (emit false) (emit true ;;ₛ push .d true ;;ₛ push .d true))

/-- A subtree consumes one pending slot. An internal vertex pushes
two new slots. No upper bound on the size of the tree is used. -/
private theorem scan_tree (b : Bool) (x : V) (a y z w : Word) (t : Store)
    (rest : Run (scan b) (on b a y (tag (serial x) z) w) t) :
    Run (scan b) (on b (serial x ++ a) y z (true :: w)) t := by
  induction x generalizing a z w with
  | nil =>
    cases b <;> exact .more rfl (.no rfl (.seq .push .push)) rest
  | pair x u ix iu =>
    simp only [serial,List.cons_append,List.append_assoc]
    rw [serial,tag,tag_append] at rest
    have inner := iu _ _ _ rest
    have both := ix (serial u ++ a) (true :: true :: z) (true :: w) inner
    cases b <;> exact .more rfl (.yes rfl (.seq (.seq .push .push) (.seq .push .push))) both

private def collect (b : Bool) : Cmd :=
  push .c false ;;ₛ push .d false ;;ₛ push .d true ;;ₛ scan b

private theorem collect_ok (b : Bool) (x : V) (a y : Word) :
    Run (collect b) (on b (serial x ++ a) y [] []) (on b a y (tag (serial x) [false]) []) := by
  have go := scan_tree b x a y [false] [false] (on b a y (tag (serial x) [false]) [])
    (by cases b <;> exact .done rfl)
  cases b <;> exact .seq .push (.seq .push (.seq .push go))

/-- Move the top tree from A to B, from B to A, duplicate it, or drop it. -/
private def save : Cmd := collect false ;;ₛ drain false true
private def restore : Cmd := collect true ;;ₛ drain true false
private def dup : Cmd := collect false ;;ₛ drain true true
private def erase : Cmd := collect false ;;ₛ drain false false

def frame (x : V) (a b : Word) : Store := ⟨serial x ++ a,b,[],[]⟩

private theorem save_ok (x : V) (a b : Word) :
    Run save (frame x a b) ⟨a,serial x ++ b,[],[]⟩ :=
  .seq (collect_ok false x a b) (unload_all false true a b (serial x))

private theorem restore_ok (x : V) (a b : Word) :
    Run restore ⟨a,serial x ++ b,[],[]⟩ (frame x a b) :=
  .seq (collect_ok true x b a) (unload_all true false a b (serial x))

private theorem dup_ok (x : V) (a b : Word) :
    Run dup (frame x a b) (frame x a (serial x ++ b)) :=
  .seq (collect_ok false x a b) (unload_all true true a b (serial x))

private theorem erase_ok (x : V) (a b : Word) :
    Run erase (frame x a b) ⟨a,b,[],[]⟩ :=
  .seq (collect_ok false x a b) (unload_all false false a b (serial x))

private def expectPair := pop .a fail fail skip

private def first := expectPair ;;ₛ save ;;ₛ erase ;;ₛ restore
private def second := expectPair ;;ₛ erase

private theorem first_ok (x y : V) (a b : Word) :
    Run first (frame (.pair x y) a b) (frame x a b) := by
  simp only [first,frame,serial,List.cons_append,List.append_assoc]
  exact .seq (.yes rfl .skip) (.seq (save_ok x (serial y ++ a) b)
    (.seq (erase_ok y a (serial x ++ b)) (restore_ok x a b)))

private theorem second_ok (x y : V) (a b : Word) :
    Run second (frame (.pair x y) a b) (frame y a b) := by
  simp only [second,frame,serial,List.cons_append,List.append_assoc]
  exact .seq (.yes rfl .skip) (erase_ok x (serial y ++ a) b)

private def control :=
  expectPair ;;ₛ pop .a fail (push .d true) (erase ;;ₛ erase ;;ₛ push .d false)

private def flag (x : V) (a b : Word) (r : Bool) : Store := ⟨serial x ++ a,b,[],[r]⟩

private theorem continue_ok (x : V) (a b : Word) :
    Run control (frame (.pair .nil x) a b) (flag x a b true) :=
  .seq (.yes rfl .skip) (.no rfl .push)

private theorem stop_ok (u v x : V) (a b : Word) :
    Run control (frame (.pair (.pair u v) x) a b) (flag x a b false) := by
  simp only [frame,serial,List.cons_append,List.append_assoc]
  exact .seq (.yes rfl .skip) (.yes rfl (.seq (erase_ok u (serial v ++ (serial x ++ a)) b)
    (.seq (erase_ok v (serial x ++ a) b) .push)))

/-- The two arms of a pairing are pure. Compute the right component
first, restore the input ahead of that result, then compute the left
component. The caller's environment is below the argument throughout. -/
def compile : Code → Cmd
  | .id => skip
  | .zero => erase ;;ₛ push .a false
  | .fst => first
  | .snd => second
  | .seq f g => compile f ;;ₛ compile g
  | .pair f g => dup ;;ₛ compile g ;;ₛ restore ;;ₛ compile f ;;ₛ push .a true
  | .branch f g => pop .a fail (push .a false ;;ₛ compile f) (push .a true ;;ₛ compile g)
  | .loop f => push .d true ;;ₛ loop .d (compile f ;;ₛ control)

private theorem unpush {s t u : Store} {c : Cmd} {r : Reg} {b : Bool}
    (h : Run (.seq (.push r b) c) s t) (e : u = put s r (b :: get s r)) : Run c u t := by
  cases h with
  | seq left right => cases left; exact e.symm ▸ right

theorem complete {f : Code} {x y : V} (h : Bare.Run f x y) (a b : Word) :
    Run (compile f) (frame x a b) (frame y a b) := by
  induction h generalizing a b with
  | id => exact .skip
  | zero => exact .seq (erase_ok _ _ _) .push
  | fst => exact first_ok _ _ _ _
  | snd => exact second_ok _ _ _ _
  | seq _ _ i j => exact .seq (i a b) (j a b)
  | @pair f x y g z _ _ i j =>
    have r := Run.seq (dup_ok x a b) (.seq (j a (serial x ++ b))
      (.seq (restore_ok x (serial z ++ a) b) (.seq (i (serial z ++ a) b)
        (Run.push (r:=.a) (b:=true)))))
    rw [compile]
    simpa only [frame,serial,List.cons_append,List.append_assoc,put,Stack.get] using r
  | left _ i => exact .no rfl (.seq .push (i a b))
  | right _ i => exact .yes rfl (.seq .push (i a b))
  | done _ i =>
    exact .seq .push (.more rfl (.seq (i a b) (stop_ok _ _ _ a b)) (.done rfl))
  | more _ _ i j =>
    exact .seq .push (.more rfl (.seq (i a b) (continue_ok _ a b)) (unpush (j a b) rfl))

private theorem after {f g : Cmd} {s t u : Store} (h : Run (.seq f g) s u)
    (firstStep : Run f s t) : Run g t u := by
  cases h with
  | seq left right => exact (deterministic left firstStep) ▸ right

private theorem decompose {f g : Cmd} {s u : Store} (h : Run (.seq f g) s u) :
    ∃ t, Run f s t ∧ Run g t u := by
  cases h with
  | seq left right => exact ⟨_,left,right⟩

private theorem popped_no {e f g : Cmd} {t : Store} {a b c d : Word}
    (h : Run (.pop .a e f g) ⟨false :: a,b,c,d⟩ t) : Run f ⟨a,b,c,d⟩ t := by
  cases h <;> simp only [Stack.get,List.cons.injEq] at * <;> grind [put]

private theorem popped_yes {e f g : Cmd} {t : Store} {a b c d : Word}
    (h : Run (.pop .a e f g) ⟨true :: a,b,c,d⟩ t) : Run g ⟨a,b,c,d⟩ t := by
  cases h <;> simp only [Stack.get,List.cons.injEq] at * <;> grind [put]

private theorem no_pair {g : Cmd} {a b : Word} {u : Store}
    (h : Run (.seq expectPair g) (frame .nil a b) u) : False := by
  obtain ⟨_,r,_⟩ := decompose h
  cases popped_no r

private def Faithful (f : Code) (p : Cmd) :=
  ∀ x a b u, Run p (frame x a b) u → ∃ y, Bare.Run f x y ∧ u = frame y a b

private theorem loop_sound {f : Code} {p : Cmd} (faith : Faithful f p)
    {c : Cmd} {s t : Store} (h : Run c s t) (a b : Word) :
    ∀ x, c = loop .d (p ;;ₛ control) → s = flag x a b true →
       ∃ y, Bare.Run (.loop f) x y ∧ t = frame y a b := by
  induction h with
  | done e =>
    intro x ec es
    cases ec
    rw [es] at e
    simp [flag,Stack.get] at e
  | more e step rest _ ih =>
    intro x ec es
    cases ec
    rw [es] at e step
    have eq := (List.cons.inj e).2
    subst_vars
    obtain ⟨t,r,sig⟩ := decompose step
    obtain ⟨y,run,rfl⟩ := faith x a b t r
    cases y with
    | nil => exact False.elim (no_pair sig)
    | pair test z =>
      cases test with
      | nil =>
        have eqt := deterministic sig (continue_ok z a b)
        obtain ⟨u,run',eq'⟩ := ih z rfl eqt
        exact ⟨u,.more run run',eq'⟩
      | pair l q =>
        rw [deterministic sig (stop_ok l q z a b)] at rest
        exact ⟨z,.done run,deterministic rest (.done rfl)⟩
  | _ => intro _ ec; contradiction

private theorem faithful (f : Code) : Faithful f (compile f) := by
  induction f with
  | id => exact fun x a b u r => ⟨x,.id,deterministic r .skip⟩
  | zero => exact fun x a b u r => ⟨.nil,.zero,deterministic r (complete .zero _ _)⟩
  | fst =>
    intro x a b u r
    cases x with
    | nil => exact False.elim (no_pair r)
    | pair l q => exact ⟨l,.fst,deterministic r (first_ok l q a b)⟩
  | snd =>
    intro x a b u r
    cases x with
    | nil => exact False.elim (no_pair r)
    | pair l q => exact ⟨q,.snd,deterministic r (second_ok l q a b)⟩
  | seq f g i j =>
    intro x a b u r
    obtain ⟨v,rf,rg⟩ := decompose r
    obtain ⟨y,hy,rfl⟩ := i x a b v rf
    obtain ⟨z,hz,rfl⟩ := j y a b u rg
    exact ⟨z,.seq hy hz,rfl⟩
  | pair f g i j =>
    intro x a b u r
    obtain ⟨v,rg,restoreAndF⟩ := decompose (after r (dup_ok x a b))
    obtain ⟨z,hz,rfl⟩ := j x a (serial x ++ b) v rg
    obtain ⟨w,rf,_⟩ := decompose (after restoreAndF (restore_ok x (serial z ++ a) b))
    obtain ⟨y,hy,rfl⟩ := i x (serial z ++ a) b w rf
    exact ⟨.pair y z,.pair hy hz,deterministic r (complete (.pair hy hz) _ _)⟩
  | branch f g i j =>
    intro x a b u r
    cases x with
    | nil =>
      obtain ⟨y,hy,rfl⟩ := i .nil a b u (after (popped_no r) .push)
      exact ⟨y,.left hy,rfl⟩
    | pair l q =>
      obtain ⟨y,hy,rfl⟩ := j (.pair l q) a b u (after (popped_yes r) .push)
      exact ⟨y,.right hy,rfl⟩
  | loop f i =>
    intro x a b u r
    exact loop_sound i (after r .push) a b x rfl rfl

/-- Exact correspondence of *all* terminating executions; in particular
a stuck projection or an infinite iteration cannot produce a VM answer. -/
theorem correspondence (f : Code) (x : V) (a b : Word) (u : Store) :
    Run (compile f) (frame x a b) u ↔ ∃ y, Bare.Run f x y ∧ u = frame y a b := by
  refine ⟨faithful f x a b u,?_⟩
  rintro ⟨y,h,rfl⟩
  exact complete h _ _

/-! ### Input convention

Reverse a raw bit stack onto C, then prepend serialized bits in the
opposite order. The untouched input stack can already hold a tree. -/

private def collectBits (r : Bool) : Cmd :=
  loop .d (pop (source r) (push .d false)
    (emit false ;;ₛ push .d true) (emit true ;;ₛ push .d true))

private theorem collect_bits (r : Bool) (xs y z : Word) :
    Run (collectBits r) (on r xs y z [true]) (on r [] y (tag xs z) []) := by
  induction xs generalizing z with
  | nil =>
    cases r <;> exact .more rfl (.empty rfl .push) (.done rfl)
  | cons b bs ih =>
    have rest := ih (true :: b :: z)
    cases b
    · cases r <;> exact .more rfl (.no rfl (.seq (.seq .push .push) .push)) rest
    · cases r <;> exact .more rfl (.yes rfl (.seq (.seq .push .push) .push)) rest

private def enbit (r : Bool) : Cmd :=
  let i := source r
  loop .c (pop .c fail
    (push i false ;;ₛ push i true)
    (push i false ;;ₛ push i false ;;ₛ push i true ;;ₛ push i true))

private theorem enbits (r : Bool) (xs y z : Word) (t : Store)
    (rest : Run (enbit r) (on r (serial (word xs)) y z []) t) :
    Run (enbit r) (on r [false] y (tag xs z) []) t := by
  induction xs generalizing z with
  | nil => exact rest
  | cons b bs ih =>
    apply ih
    cases b
    · cases r <;> exact .more rfl (.no rfl (.seq .push .push)) rest
    · cases r <;> exact .more rfl (.yes rfl (.seq .push (.seq .push (.seq .push .push)))) rest

private def prepare (r : Bool) :=
  push .c false ;;ₛ push .d true ;;ₛ collectBits r ;;ₛ push (source r) false ;;ₛ enbit r

private theorem prepare_ok (r : Bool) (xs y : Word) :
    Run (prepare r) (on r xs y [] []) (on r (serial (word xs)) y [] []) := by
  have h := enbits r xs y [false] (on r (serial (word xs)) y [] [])
    (by cases r <;> exact .done rfl)
  have c := collect_bits r xs y [false]
  cases r <;> exact .seq .push (.seq .push (.seq c (.seq .push h)))

private def input :=
  prepare false ;;ₛ prepare true ;;ₛ save ;;ₛ push .b true ;;ₛ restore

private theorem input_ok (p w : Word) :
    Run input ⟨p,w,[],[]⟩ (frame (.pair (word p) (word w)) [] []) := by
  refine .seq (prepare_ok false p w) (.seq (prepare_ok true w (serial (word p))) ?_)
  have saved := save_ok (word p) [] (serial (word w))
  have restored := restore_ok (.pair (word p) (word w)) [] []
  simp only [frame,List.append_nil] at saved restored ⊢
  exact .seq saved (.seq .push restored)

/-! ### Output convention

Validate the *entire* list, including both children of every nonzero
bit. A non-word output is stuck, not rounded to a bit string. -/

private def expectNil := pop .a fail skip fail
private def readBit := pop .a fail (emit false) (expectNil ;;ₛ expectNil ;;ₛ emit true)
private def readBits := loop .a readBit

private theorem read_bit (x : Bool) (a c : Word) :
    Run readBit ⟨serial (bit x) ++ a,[],c,[]⟩ ⟨a,[],true :: x :: c,[]⟩ := by
  cases x
  · exact .no rfl (.seq .push .push)
  · exact .yes rfl (.seq (.no rfl .skip) (.seq (.no rfl .skip) (.seq .push .push)))

private theorem read_bits (xs c : Word) :
    Run readBits ⟨serial (word xs),[],c,[]⟩ ⟨[],[],tag xs c,[]⟩ := by
  induction xs generalizing c with
  | nil => exact .done rfl
  | cons x xs ih => exact .more rfl (read_bit x (serial (word xs)) c) (ih _)

private theorem bit_valid (x : V) (a c : Word) {u : Store}
    (h : Run readBit ⟨serial x ++ a,[],c,[]⟩ u) : ∃ b, x = bit b := by
  cases x with
  | nil => exact ⟨false,rfl⟩
  | pair x y =>
    simp only [serial,List.cons_append,List.append_assoc] at h
    have two := popped_yes h
    cases x with
    | pair _ _ =>
      obtain ⟨_,r,_⟩ := decompose two
      cases popped_yes r
    | nil =>
      have tail := after two (.no rfl .skip)
      cases y with
      | nil => exact ⟨true,rfl⟩
      | pair _ _ =>
        obtain ⟨_,r,_⟩ := decompose tail
        cases popped_yes r

private theorem loop_head {a c : Word} {u : Store}
    (h : Run readBits ⟨true :: a,[],c,[]⟩ u) :
    ∃ t, Run readBit ⟨a,[],c,[]⟩ t ∧ Run readBits t u := by
  cases h with
  | done bad => simp [Stack.get] at bad
  | more e step tail =>
    have := (List.cons.inj e).2
    subst_vars
    exact ⟨_,step,tail⟩

private theorem valid (x : V) (c : Word) {u : Store} (h : Run readBits ⟨serial x,[],c,[]⟩ u) :
    ∃ xs, x = word xs := by
  induction x generalizing c with
  | nil => exact ⟨[],rfl⟩
  | pair x y _ iy =>
    obtain ⟨v,r,tail⟩ := loop_head h
    obtain ⟨b,rfl⟩ := bit_valid x (serial y) c r
    rw [deterministic r (read_bit b (serial y) c)] at tail
    obtain ⟨bs,rfl⟩ := iy _ tail
    exact ⟨b :: bs,rfl⟩

private def output := push .c false ;;ₛ readBits ;;ₛ drain true false

private theorem output_ok (x : Word) : Run output (frame (word x) [] []) ⟨x,[],[],[]⟩ := by
  have h := unload_all true false [] [] x
  simp only [frame,List.append_nil]
  simpa only [load,if_true,if_false,Bool.false_eq_true,List.append_nil] using
    (show Run output ⟨serial (word x),[],[],[]⟩ ⟨load true x [],load false x [],[],[]⟩ from
      .seq .push (.seq (read_bits x [false]) h))

private theorem output_valid (x : V) {u : Store} (h : Run output (frame x [] []) u) :
    ∃ xs, x = word xs ∧ u = ⟨xs,[],[],[]⟩ := by
  obtain ⟨_,bits,_⟩ := decompose (after h .push)
  simp only [frame,List.append_nil,put,Stack.get] at bits
  obtain ⟨xs,rfl⟩ := valid _ _ bits
  exact ⟨xs,rfl,deterministic h (output_ok xs)⟩

/-- Raw bit strings in A and B, result in A. No scratch memory is provided
by the caller and every successful run clears the other three stacks. -/
def machine (c : Code) : Cmd := input ;;ₛ compile c ;;ₛ output

theorem machine_iff (c : Code) (p w x : Word) :
    Bare.Output c p w x ↔ Stack.Output (machine c) p w x := by
  constructor
  · intro h
    exact ⟨_,.seq (input_ok p w) (.seq (complete h [] []) (output_ok x)),rfl⟩
  · rintro ⟨v,h,rfl⟩
    obtain ⟨u,mid,last⟩ := decompose (after h (input_ok p w))
    obtain ⟨y,r,rfl⟩ := (correspondence _ _ _ _ _).mp mid
    obtain ⟨xs,rfl,rfl⟩ := output_valid _ last
    exact r

end Balance_Game.TreeStack

namespace Balance_Game.Bare

theorem toStack (c : Code) :
    ∃ f : Balance_Game.Stack.Cmd, ∀ p w x, Output c p w x ↔ Balance_Game.Stack.Output f p w x :=
  ⟨TreeStack.machine c,TreeStack.machine_iff c⟩

end Balance_Game.Bare
