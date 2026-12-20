import Balance_Game.Receiver
import Balance_Game.Crossings
import Balance_Game.FlowDefs

namespace Balance_Game.Decision
open Balance_Game.Balance Balance_Game.Funding Balance_Game.Price Balance_Game.Flow
set_option exponentiation.threshold 1024

structure Turn where
  h : List Op
  x : Nat
  s : State
  cut : State

namespace Turn

variable (t : Turn)

def m := low t.s (options t.h t.x)
def d := serve t.s (options t.h t.x)
def dispatch := (t.d.dest,t.d.owner)
def receiver (u : Nat) := target t.s t.cut t.m u
def recipients := (names t.h t.x).map fun u => (t.receiver u).1

def charges (b : Bool) (v : Node) : Rat :=
  ((names t.h t.x).map fun u =>
    if (t.receiver u).2 = b then received t.s t.d.owner (t.receiver u).1 v else 0).sum

def input : Input where
  delta := fun v => if t.d.owner = v then 1 else 0
  charge := t.charges true
  site := t.charges false

def outgoing (v : Node) := total t.recipients (fun r => outflow t.s t.d.owner r v)
def incoming (v : Node) := total t.recipients (fun r => inflow t.s t.d.owner r v)
def inside (v : Node) := total t.recipients (fun r => Flow.internal t.s t.d.owner r v)

theorem joined (v : Node) :
    t.input.charge v + t.input.site v =
      total t.recipients (fun r => received t.s t.d.owner r v) := by
  simp only [input, charges, total, recipients, List.map_map, Function.comp_def]
  induction names t.h t.x with
  | nil => simp [Rat.add_zero]
  | cons u us ih =>
    cases e : (t.receiver u).2 <;> simp only [List.map_cons,List.sum_cons,e] <;> grind

theorem targets {r : Node} (hr : r ∈ t.recipients) :
    ∃ u ∈ names t.h t.x, Crossings.Receiver t.m u r := by
  obtain ⟨u,h,rfl⟩ := List.mem_map.mp hr
  refine ⟨u,h,?_⟩
  unfold receiver
  rcases target_spec t.s t.cut t.m u with h|⟨_,_,(⟨h,g,_⟩|⟨h,g,_⟩)⟩
  · exact .inl (congrArg Prod.fst h)
  · exact .inr (.inl ⟨h,g⟩)
  · exact .inr (.inr ⟨h,g⟩)

theorem choices (sel : Sparse t.h t.x) : Selected t.s (options t.h t.x) t.m t.d :=
  selected _ (options_nonempty sel)

theorem size (sel : Sparse t.h t.x) : t.recipients.length = Balance.B :=
  by simp [recipients,sel.named]


private theorem nnDiv {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [← Rat.not_lt, Rat.div_lt_iff hb, Rat.zero_mul, Rat.not_lt]
  exact ha

private theorem bpos : 0 < (Balance.B : Rat) := Rat.natCast_pos.mpr (by decide)

private theorem nonneg {rs : List Node} {f : Node → Rat} (ok : ∀ r ∈ rs, 0 ≤ f r) :
    0 ≤ total rs f := by
  induction rs with
  | nil => exact Rat.le_refl
  | cons a as ih =>
    have pos := ok a (by simp)
    have ps := ih fun r hr => ok r (by simp [hr])
    simp only [total,List.map_cons,List.sum_cons] at *
    grind

private theorem sent_nn (v : Node) : 0 ≤ amount t.s t.d.owner / product t.s v :=
  nnDiv (nnDiv (Rat.le_of_lt (Rat.mul_pos (by decide) (price_pos _ _))) bpos)
    (product_pos _ _)

theorem debit_nn (v : Node) : 0 ≤ t.input.charge v + t.input.site v := by
  rw [joined]
  apply nonneg
  intro r _
  simp only [received]
  split
  · exact Rat.mul_nonneg (by decide) (sent_nn t v)
  · exact Rat.le_refl

theorem out_nn (v : Node) : 0 ≤ t.outgoing v := by
  apply nonneg
  intro r _
  simp only [outflow]
  split
  · exact sent_nn t _
  · exact Rat.le_refl

theorem in_nn (v : Node) : 0 ≤ t.incoming v := by
  apply nonneg
  intro r _
  simp only [inflow]
  split
  · exact sent_nn t _
  · exact Rat.le_refl

private theorem addBound {rs : List Node} {f g : Node → Rat} {b : Rat}
    (ok : ∀ r ∈ rs, f r + g r ≤ b) :
    total rs f + total rs g ≤ b * (rs.length : Rat) := by
  induction rs with
  | nil =>
    change (0:Rat) + 0 ≤ b * 0
    grind
  | cons a as ih =>
    have pos := ok a (by simp)
    have ps := ih fun r hr => ok r (by simp [hr])
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add,
      Rat.natCast_ofNat] at *
    grind

private theorem crossDiv {p k l b : Rat} (h : 2 * p ≤ k * l) (hl : 0 < l) (hb : 0 < b) :
    2 * p / b / l ≤ k / b := by
  rw [← Rat.not_lt, Rat.lt_div_iff hl, Rat.lt_div_iff hb, Rat.mul_assoc,
    Rat.mul_comm l b, ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hb), Rat.not_lt]
  exact h

theorem cross_bound (sel : Sparse t.h t.x) (v : Node) :
    t.outgoing v + t.incoming v ≤ (K v.ht : Rat) := by
  have ep : (K v.ht : Rat) = (K v.ht : Rat) / (Balance.B : Rat) * t.recipients.length := by
    rw [size t sel, Rat.div_mul_cancel (Rat.ne_of_gt bpos)]
  rw [ep]
  apply addBound
  intro r hr
  obtain ⟨u,hu,recip⟩ := t.targets hr
  have h := t.choices sel
  have bound (cross : ¬(t.d.owner.within v ↔ r.within v)) :
      amount t.s t.d.owner / product t.s (parent v) ≤ (K v.ht : Rat) / Balance.B :=
    crossDiv (Crossings.bound sel h.minMem h.served hu h.least h.cheap recip cross).1
      (product_pos _ _) bpos
  have nn := nnDiv (Rat.natCast_nonneg (a:=K v.ht)) bpos
  by_cases dv : t.d.owner.within v <;> by_cases rv : r.within v <;>
    simp [outflow,inflow,dv,rv,Rat.add_zero,Rat.zero_add]
  · exact nn
  · exact bound (fun e => rv (e.mp dv))
  · exact bound (fun e => dv (e.mpr rv))
  · exact nn

private theorem total_zero {rs : List Node} {f : Node → Rat} (ok : ∀ r ∈ rs, f r = 0) :
    total rs f = 0 := by
  induction rs with
  | nil => rfl
  | cons a as ih =>
    have e := ih fun r hr => ok r (by simp [hr])
    simp only [total,List.map_cons,List.sum_cons,ok a (by simp),Rat.zero_add] at *
    exact e

theorem no_exports (sel : Sparse t.h t.x) (v : Node) (cost : (Q v.ht : Rat) ≤ mult t.s v) :
    t.outgoing v = 0 := by
  apply total_zero
  intro r hr
  obtain ⟨u,hu,recip⟩ := t.targets hr
  have h := t.choices sel
  apply if_neg
  rintro ⟨dv,rv⟩
  exact (Crossings.bound (v:=v) sel h.minMem h.served hu h.least h.cheap recip
    (fun e => rv (e.mp dv))).2 cost dv


end Turn
end Balance_Game.Decision
