import Balance_Game.App
import Balance_Game.TotalEval

/-!
## A single bare interpreter for combinator applications

A call carries its argument and a stack of suspended computations. Returns
either continue the current composition, evaluate the second component of
a pending pair, combine the two components, or finish if the stack is empty.
The evaluator theorem is a forward simulation of finite derivations only;
it does not infer termination from an arbitrary malformed input.
-/

namespace Balance_Game.Bare
open V

namespace Interpreter

def call (f x k : V) := pair nil (pair (pair f x) k)
def ret (y k : V) := pair (pair nil nil) (pair y k)

def pending (g x k : V) := pair (op 0 (pair g x)) k
def collect (y k : V) := pair (op 1 y) k
def thenDo (g k : V) := pair (op 2 g) k

def more (v : V) := pair nil v
def finish (y : V) := pair (pair nil nil) y

/-- Tag dispatch. The final alternative is the environment-preserving
conditional (opcode 9); behavior on other malformed codes is immaterial. -/
def invoke (f x k : V) : V :=
  let t := f.car
  let a := f.cdr
  let g := a.car
  let h := a.cdr
  nilCase t (ret a k) <|
  nilCase t.cdr (ret x.car k) <|
  nilCase t.cdr.cdr (ret x.cdr k) <|
  nilCase t.cdr.cdr.cdr (call g x (pending h x k)) <|
  nilCase t.cdr.cdr.cdr.cdr (call g x (thenDo h k)) <|
  nilCase t.cdr.cdr.cdr.cdr.cdr (call (nilCase x g h) x k) <|
  nilCase t.cdr.cdr.cdr.cdr.cdr.cdr (ret (bindArg a x) k) <|
  nilCase t.cdr.cdr.cdr.cdr.cdr.cdr.cdr (call x.car x.cdr k) <|
  nilCase t.cdr.cdr.cdr.cdr.cdr.cdr.cdr.cdr (call g (pair h x) k)
    (call (nilCase x.car g h) x.cdr k)

def unwind (y k : V) : V :=
  let t := k.car.car
  let a := k.car.cdr
  nilCase k (finish y) <| more <|
    nilCase t (call a.car a.cdr (collect y k.cdr)) <|
    nilCase t.cdr (ret (pair a y) k.cdr) (call a y k.cdr)

def step (v : V) :=
  let a := v.cdr.car
  let k := v.cdr.cdr
  nilCase v.car (more (invoke a.car a.cdr k)) (unwind a k)

private theorem total_call {f x k} (hf : Total f) (hx : Total x) (hk : Total k) :
    Total (fun v => call (f v) (x v) (k v)) :=
  (Total.constant nil).join ((hf.join hx).join hk)

private theorem total_ret {y k} (hy : Total y) (hk : Total k) :
    Total (fun v => ret (y v) (k v)) :=
  (Total.constant (pair nil nil)).join (hy.join hk)

private theorem total_invoke {f x k} (hf : Total f) (hx : Total x) (hk : Total k) :
    Total (fun v => invoke (f v) (x v) (k v)) := by
  have g := hf.second.first
  have h := hf.second.second
  have a := hf.second
  have t := hf.first
  have push : Total (fun v => pending (f v).cdr.cdr (x v) (k v)) :=
    ((Total.constant (tag 0)).join (h.join hx)).join hk
  have seq : Total (fun v => thenDo (f v).cdr.cdr (k v)) :=
    ((Total.constant (tag 2)).join h).join hk
  have arg : Total (fun v => bindArg (f v).cdr (x v)) :=
    (Total.constant (tag 8)).join (a.join hx)
  exact t.choose (total_ret a hk) <|
    t.second.choose (total_ret hx.first hk) <|
    t.second.second.choose (total_ret hx.second hk) <|
    t.second.second.second.choose (total_call g hx push) <|
    t.second.second.second.second.choose (total_call g hx seq) <|
    t.second.second.second.second.second.choose (total_call (hx.choose g h) hx hk) <|
    t.second.second.second.second.second.second.choose (total_ret arg hk) <|
    t.second.second.second.second.second.second.second.choose (total_call hx.first hx.second hk) <|
    t.second.second.second.second.second.second.second.second.choose
      (total_call g (h.join hx) hk) (total_call (hx.first.choose g h) hx.second hk)

private theorem total_unwind {y k} (hy : Total y) (hk : Total k) :
    Total (fun v => unwind (y v) (k v)) := by
  have t := hk.first.first
  have a := hk.first.second
  have push : Total (fun v => collect (y v) (k v).cdr) :=
    ((Total.constant (tag 1)).join hy).join hk.second
  exact hk.choose ((Total.constant (pair nil nil)).join hy) <|
    (Total.constant nil).join <|
    t.choose (total_call a.first a.second push) <|
    t.second.choose (total_ret (a.join hy) hk.second) (total_call a hy hk.second)

theorem total_step : Total step := by
  have i := Total.input
  have a := i.second.first
  have k := i.second.second
  exact i.first.choose ((Total.constant nil).join (total_invoke a.first a.second k))
    (total_unwind a k)

def Leads (c : Code) (u v : V) := ∀ z, Run (.loop c) v z → Run (.loop c) u z

theorem Leads.trans {c : Code} {u v w : V} (h : Leads c u v) (g : Leads c v w) :
    Leads c u w := fun z hz => h z (g z hz)

variable {c : Code}

/-- One successful nonterminal transition can be prefixed to any finite run. -/
private theorem next (r : ∀ v, Run c v (step v)) (u v : V) (e : step u = more v) :
    Leads c u v := by
  intro z hz
  have h := r u
  rw [e] at h
  exact .more h hz

theorem simulate (r : ∀ v, Run c v (step v)) {f x y : V} (a : App f x y) :
    ∀ k : V, Leads c (call f x k) (ret y k) := by
  induction a with
  | k | fst | snd | curry =>
    intro k
    exact next r _ _ rfl
  | @pair f x y g z _ _ l h =>
    intro k
    have left := l (pending g x k)
    have right := h (collect y k)
    exact (next r _ _ rfl).trans (left.trans ((next r _ _ rfl).trans
      (right.trans (next r _ _ rfl))))
  | @seq f x y g z _ _ l h =>
    intro k
    have left := l (thenDo g k)
    exact (next r _ _ rfl).trans (left.trans ((next r _ _ rfl).trans (h k)))
  | left _ h | right _ h | eval _ h | bind _ h | ifNil _ h | ifPair _ h =>
    intro k
    exact (next r _ _ rfl).trans (h k)

end Interpreter

open Interpreter

/-- A common interpreter code for every finite derivation. No external
universal-machine assumption or choice of a code per input is required. -/
theorem interpreter : ∃ c : Code, ∀ f x y, App f x y → Run c (.pair f x) y := by
  obtain ⟨c,r⟩ := total_step
  refine ⟨.seq (.pair .zero (.pair .id .zero)) (.loop c), fun f x y h => ?_⟩
  have terminal : Run c (ret y nil) (finish y) := r (ret y nil)
  exact .seq (.pair .zero (.pair .id .zero)) (simulate r h nil y (.done terminal))

theorem App.det {f x y z} (a : App f x y) (b : App f x z) : y = z := by
  obtain ⟨c,h⟩ := interpreter
  exact Run.det (h f x y a) (h f x z b)

#print axioms interpreter
#print axioms App.det

end Balance_Game.Bare
