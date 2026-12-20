import Balance_Game.Geometry
import Balance_Game.FundingParameters

/-!
# Repeated requests and variation accounts (§4)

We work in block coordinates, using zero-based, half-open dyadic intervals.
An account's local trace is ordered newest first. A row may describe a
provisional service; only strictly earlier services need to have been paid.
The interface to a concrete selector is stated in the local record predicates.
-/

namespace Balance_Game.Variation

set_option exponentiation.threshold 512

open Balance_Game.Forest Balance_Game.Funding

private theorem cancel {a b c : Rat} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  apply Classical.byContradiction
  intro n
  have := Rat.mul_lt_mul_of_pos_right (show b < a by grind) hc
  grind

private theorem mul {a b c d : Rat} (ha : 0 ≤ a) (hd : 0 ≤ d) (h : a ≤ b) (g : c ≤ d) :
    a*c ≤ b*d := by
  have := Rat.mul_le_mul_of_nonneg_left g ha
  have := Rat.mul_le_mul_of_nonneg_right h hd
  grind

def scale (h : Nat) : Rat := 128*((h:Rat)+1)^2

private theorem scale_pos (h : Nat) : 1 ≤ scale h := by
  have n := Rat.natCast_nonneg (a := h)
  have := Rat.mul_nonneg n n
  unfold scale
  grind

/-- One ordered product of the uncancelled factors, padding absent heights
with 1. The difference inequality is the unmarked-node test multiplied by
the inverse tolerance 128(h+1)^2. -/
structure Stable (old now : Nat → Rat) (H : Nat) : Prop where
  lower : ∀ j, j < H → 1 ≤ old j ∧ 1 ≤ now j
  near : ∀ j, j < H → scale j * (old j - now j) ≤ 1

def prod (f : Nat → Rat) : Nat → Rat
  | 0 => 1
  | h+1 => prod f h * f h

private theorem prod_ge {f : Nat → Rat} {H : Nat}
    (hf : ∀ j, j < H → 1 ≤ f j) : 1 ≤ prod f H := by
  induction H with
  | zero => exact Rat.le_refl
  | succ h ih =>
    have lo := ih (fun i hi => hf _ (by omega))
    have := Rat.mul_le_mul_of_nonneg_left (hf h (by omega)) (show 0 ≤ prod f h by grind)
    rw [prod]
    grind

/-- Finite telescoping certificate for the product loss:
128(h+1)^2 · (r(h)−r(h+1)) ≥ 1, r(h) = (63+1/(h+1))/64. -/
private def retain (h : Nat) : Rat := (63 + 1 / ((h:Rat)+1)) / 64

private theorem retain_spec (h : Nat) :
    7 ≤ 8 * retain h ∧ retain h ≤ 1 ∧
    1 ≤ scale h * (retain h - retain (h+1)) := by
  let n := (h:Rat)+1
  have nn : 1 ≤ n := by have := Rat.natCast_nonneg (a:=h); unfold n; grind
  have e : (1:Rat)/n * n = 1 := Rat.div_mul_cancel (by grind)
  have e' : (1:Rat)/(n+1) * (n+1) = 1 := Rat.div_mul_cancel (by grind)
  have s : scale h = 128*n^2 := rfl
  have a : retain h * 64 * n = 63*n+1 := by
    have d : retain h * 64 = 63 + 1/n := Rat.div_mul_cancel (by decide)
    rw [d]; grind
  have b : retain (h+1) * 64 * (n+1) = 63*(n+1)+1 := by
    have d : retain (h+1) * 64 = 63 + 1/(n+1) := by
      unfold retain n
      rw [Rat.natCast_add, Rat.natCast_ofNat, Rat.div_mul_cancel (by decide)]
    rw [d]; grind
  refine ⟨cancel (c := n) (by grind) (by grind), cancel (c := n) (by grind) (by grind), ?_⟩
  rw [s]
  have da := congrArg (fun x => x*n*(n+1)) a
  have db := congrArg (fun x => x*n^2) b
  dsimp only at da db
  apply cancel (c := n+1) (by grind)
  grind

theorem Stable.product {old now : Nat → Rat} {H : Nat} (p : Stable old now H) :
    7 * prod old H ≤ 8 * prod now H := by
  have po := prod_ge (f:=old) (H:=H) (fun i hi => (p.lower i hi).1)
  have strong : retain H * prod old H ≤ prod now H := by
    clear po
    induction H with
    | zero => rw [prod, prod]; have := (retain_spec 0).2.1; grind
    | succ h ih =>
      have lower := p.lower h (by omega)
      have tail : Stable old now h := ⟨fun j hj => p.lower _ (by omega),
        fun j hj => p.near _ (by omega)⟩
      have rec' := ih tail
      have pos := prod_ge (f:=old) (H:=h) (fun i hi => (tail.lower i hi).1)
      obtain ⟨r7, r1, delta⟩ := retain_spec h
      have hi := p.near h (by omega)
      have hs := scale_pos h
      have aux : old h - now h ≤ retain h - retain (h+1) := by
        apply cancel (c:=scale h) (by grind)
        grind
      have bound : retain (h+1) * old h ≤ retain h * now h := by
        have := Rat.mul_le_mul_of_nonneg_left aux (show 0 ≤ retain h by grind)
        have del : 0 ≤ retain h - retain (h+1) := by
          apply cancel (c:=scale h) (by grind); grind
        have := Rat.mul_le_mul_of_nonneg_right
          (show retain h ≤ old h by grind) del
        grind
      have := Rat.mul_le_mul_of_nonneg_right rec' (show 0 ≤ now h by grind)
      have := Rat.mul_le_mul_of_nonneg_left bound (show 0 ≤ prod old h by grind)
      rw [prod, prod]
      grind
  have := Rat.mul_le_mul_of_nonneg_right (retain_spec H).1 (show 0 ≤ prod old H by grind)
  grind

/-- Normalized minimum at the older request is x. The later minimum,
priced at the older request, cost at least twice x, since otherwise it
would have been chosen for its earlier right edge. Height-indexed paths
contain the uncancelled numerator and denominator factors only. -/
def PriceUpdate (x y : Rat) : Prop :=
  ∃ (H : Nat) (c : Rat) (np nt dp dt : Nat → Rat), 0 ≤ c ∧
    Stable np nt H ∧ Stable dt dp H ∧
    2*x * prod dp H ≤ c * prod np H ∧ c * prod nt H = y * prod dt H

theorem geometric {x y : Rat} (hx : 0 ≤ x) (p : PriceUpdate x y) : 3*x ≤ 2*y := by
  obtain ⟨H, c, np, nt, dp, dt, hc, n, d, old, now⟩ := p
  have lo := prod_ge (f:=dt) (H:=H) (fun j hj => (d.lower j hj).1)
  have := Rat.mul_le_mul_of_nonneg_left d.product hx
  have := Rat.mul_le_mul_of_nonneg_left n.product hc
  have := Rat.mul_nonneg hx (show 0 ≤ prod dt H by grind)
  apply cancel (c:=prod dt H) (by grind)
  grind


/-- An increasing price sublist costs at most three times its maximum,
including the newest provisional item. -/
private theorem exp_sum {α : Type} {p : α → Rat} {xs : List α} {cap : Rat}
    (nn : 0 ≤ cap) (bound : ∀ x ∈ xs, 0 ≤ p x ∧ p x ≤ cap)
    (order : xs.Pairwise (fun j i => 3*p i ≤ 2*p j)) :
    (xs.map p).sum ≤ 3*cap := by
  induction xs generalizing cap with
  | nil => rw [List.map_nil, List.sum_nil]; grind
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp order
    obtain ⟨px, lim⟩ := bound x (by simp)
    have eq : (2*p x)/3 * 3 = 2*p x := Rat.div_mul_cancel (by decide)
    have rec' := ih (cap := (2*p x)/3) (by grind)
      (fun y hy => ⟨(bound y (by simp [hy])).1, by have := head y hy; grind⟩) tail
    rw [List.map_cons, List.sum_cons]
    grind

private theorem sum_le {α : Type} {f g : α → Rat} {xs : List α} {k t : Rat}
    (bound : ∀ x ∈ xs, k * f x ≤ t * g x) :
    k * (xs.map f).sum ≤ t * (xs.map g).sum := by
  induction xs with
  | nil => simp; grind
  | cons x xs ih =>
    have := ih (fun i hi => bound _ (List.mem_cons_of_mem _ hi))
    have := bound x (by simp)
    simp only [List.map_cons, List.sum_cons]
    grind

/-- Blocks are half-open. 'contributors' is the first-J prefix of the
covering starts; 'front' lists those in I up to the named site. -/
structure SiteUse where
  start : Nat
  lo : Nat
  hi : Nat
  service : Nat
  contributors : List Nat
  front : List Nat
  ratio : Rat
  amount : Rat

def leafOf (x : Nat) := x / (2 * Balance.B)

structure SiteUse.Local (e : SiteUse) (u : Nat) : Prop where
  distinct : e.front.Nodup
  many : 8*Balance.B ≤ e.front.length
  frontSites : ∀ a ∈ e.front, e.start ≤ leafOf a ∧ leafOf a ≤ leafOf u
  sparse : (e.contributors.filter fun a =>
    decide (e.lo ≤ leafOf a ∧ leafOf a < e.hi)).length ≤ 6*Balance.B
  price : 0 ≤ e.ratio ∧ e.ratio ≤ C 0
  charge : (Balance.B : Rat) * e.amount ≤ 16 * e.ratio

/-- Conditions on two visits to one named site: surviving earlier
contributors, a bound on the intervening payment, and the price comparison
from the option rule whenever the new support was previously eligible. -/
structure SiteUse.Follows (u : Nat) (j i : SiteUse) : Prop where
  live : leafOf u < i.hi
  ordered : j.hi < i.service
  persists : ∀ a ∈ i.front, a ∈ j.contributors
  price : leafOf u < j.hi → i.start ≤ j.lo → j.hi < i.service → PriceUpdate i.ratio j.ratio

private theorem site_grow {u : Nat} {j i : SiteUse} (hj : j.Local u)
    (hi : i.Local u) (live : leafOf u < j.hi) (pair : SiteUse.Follows u j i) :
    3*i.ratio ≤ 2*j.ratio := by
  apply geometric hi.price.1
  apply pair.price live _ pair.ordered
  apply Nat.le_of_not_lt
  intro h
  have inc : i.front.length ≤ (j.contributors.filter fun a =>
      decide (j.lo ≤ leafOf a ∧ leafOf a < j.hi)).length := by
    apply Balance.count_le hi.distinct
    intro a ha
    have h₁ := hi.frontSites a ha
    exact List.mem_filter.mpr ⟨pair.persists a ha, decide_eq_true (by omega)⟩
  have := hi.many
  have := hj.sparse
  have : 0 < Balance.B := by decide
  omega

theorem site_bound {u : Nat} {rows : List SiteUse}
    (hv : ∀ e ∈ rows, e.Local u) (hp : rows.Pairwise (SiteUse.Follows u)) :
    (rows.map SiteUse.amount).sum ≤ 1 := by
  have hratio : (rows.map SiteUse.ratio).sum ≤ 4 * (C 0 : Rat) := by
    have nn := Rat.natCast_nonneg (a:=C 0)
    cases rows with
    | nil => rw [List.map_nil, List.sum_nil]; grind
    | cons head tail =>
      obtain ⟨headPair,tailPair⟩ := List.pairwise_cons.mp hp
      have tailLoc : ∀ e ∈ tail, e.Local u := fun e h => hv e (List.mem_cons_of_mem _ h)
      have cost := exp_sum (xs:=tail) (p:=SiteUse.ratio) nn
        (fun e h => (tailLoc e h).price)
        (tailPair.imp_of_mem (fun {j i} hj hi h =>
          site_grow (tailLoc _ hj) (tailLoc _ hi) (headPair _ hj).live h))
      have := (hv head (by simp)).price
      rw [List.map_cons, List.sum_cons]
      grind
  have hc := sum_le (xs:=rows) (f:=SiteUse.amount) (g:=SiteUse.ratio)
    (k := (Balance.B:Rat)) (t:=16) (fun e h => (hv e h).charge)
  have big : 64 * (C 0 : Rat) ≤ Balance.B := by
    have c := Rat.natCast_le_natCast.mpr (show 64 * C 0 ≤ Balance.B by decide)
    simpa only [Rat.natCast_mul, Rat.natCast_ofNat] using c
  have pos := Rat.natCast_lt_natCast.mpr (show 0 < Balance.B by decide)
  rw [Rat.natCast_ofNat] at pos
  apply cancel pos
  grind

theorem leaf_bound {us : List Nat} (rows : Nat → List SiteUse)
    (count : us.length ≤ 2*Balance.B)
    (hv : ∀ u ∈ us, ∀ e ∈ rows u, e.Local u)
    (hp : ∀ u ∈ us, (rows u).Pairwise (SiteUse.Follows u)) :
    (us.map fun u => ((rows u).map SiteUse.amount).sum).sum ≤ 2*(Balance.B:Rat) := by
  have bound : (us.map fun u => ((rows u).map SiteUse.amount).sum).sum ≤ (us.length : Rat) := by
    clear count
    induction us with
    | nil => simp; exact Rat.le_refl
    | cons u us ih =>
      have := site_bound (hv u (by simp)) (hp u (by simp))
      have := ih (fun v hv' => hv v (by simp [hv'])) (fun v hv' => hp v (by simp [hv']))
      rw [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add, Rat.natCast_ofNat]
      grind
  have := Rat.natCast_le_natCast.mpr count
  rw [Rat.natCast_mul, Rat.natCast_ofNat] at this
  exact Rat.le_trans bound this


/-! ## Splitting a variation index into geometric sublists

All physical endpoints in this section are block labels. A strip with
side 1 has an extra block on the left and side 2 on the right. Side 0
denotes a singleton without an extra block. -/

private def inside (a b : Block) := b.lo ≤ a.lo ∧ a.hi ≤ b.hi

private theorem factors (a : Block) (h : Nat) (le : h ≤ a.h) :
    ∃ i j : Nat, a.lo = i * 2^h ∧ a.hi = j * 2^h := by
  refine ⟨a.i * 2^(a.h-h), (a.i+1) * 2^(a.h-h), ?_, ?_⟩ <;>
    simp [Block.lo, Block.hi, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel le]

private theorem aligned {a b : Block} (le : a.h ≤ b.h) :
    (b.lo < a.lo → b.lo + 2^a.h ≤ a.lo) ∧ (a.hi < b.hi → a.hi + 2^a.h ≤ b.hi) := by
  obtain ⟨i, j, li, hj⟩ := factors b a.h le
  rw [li, hj]
  unfold Block.lo Block.hi
  constructor
  · intro h
    have : i < a.i := Nat.lt_of_not_ge fun hg => Nat.not_le_of_lt h (Nat.mul_le_mul_right _ hg)
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ this
  · intro h
    have : a.i+1 < j := Nat.lt_of_not_ge fun hg => Nat.not_le_of_lt h (Nat.mul_le_mul_right _ hg)
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ this

private theorem nest {a b : Block} (ha : a.h ≤ b.h)
    (hi : b.lo < a.hi) (lo : a.lo < b.hi) : inside a b := by
  obtain ⟨i, j, eq, eq'⟩ := factors b a.h ha
  unfold inside Block.hi Block.lo at *
  rw [eq] at hi
  rw [eq'] at lo
  rw [eq, eq']
  exact ⟨Nat.mul_le_mul_right _ (Nat.le_of_not_gt (fun g =>
      (Nat.not_le_of_lt hi) (Nat.mul_le_mul_right _ g))),
    Nat.mul_le_mul_right _ (Nat.lt_of_not_ge (fun g =>
      (Nat.not_le_of_lt lo) (Nat.mul_le_mul_right _ g)))⟩

/-- The six parent options are indexed by edge (left, middle or right)
and whether the strip extends left or right of that edge. -/
def endpoint (v : Block) (slot : Nat) : Nat :=
  let edge := if slot < 2 then v.lo else if slot < 4 then v.lo + 2^(v.h-1) else v.hi
  edge + if slot % 2 = 0 then 1 else 2^(v.h-4)

structure Event where
  first : Bool
  owner : Block
  strip : Block
  side : Nat
  slot : Nat
  named : Nat
  start : Nat
  lo : Nat
  hi : Nat
  service : Nat
  index : Nat
  before : Rat
  cutoff : Rat
  ratio : Rat
  amount : Rat

/-- Local data for the two exclusive path tests, including floor bounds
for the cumulative variation index and the marked-node inequality. -/
structure Event.Local (e : Event) (v : Block) (V : Rat) : Prop where
  form : (e.side = 0 ∧ e.lo = e.strip.lo ∧ e.hi = e.strip.hi) ∨
    (e.side = 1 ∧ e.lo+1 = e.strip.lo ∧ e.hi = e.strip.hi) ∨
    (e.side = 2 ∧ e.lo = e.strip.lo ∧ e.hi = e.strip.hi+1)
  overlap : e.lo < e.owner.hi ∧ e.owner.lo < e.hi
  named_in : e.start ≤ e.named ∧ e.named < e.hi
  supports : e.start ≤ e.lo ∧ e.service ≤ e.hi
  reach : e.owner.lo ≤ e.lo + 2^e.owner.h ∧ e.hi ≤ e.owner.hi + 2^e.owner.h
  test1 : e.first = true → e.owner.h ≤ v.h ∧ inside e.owner v ∧
    ¬v.Has e.named ∧ (¬(v.lo ≤ e.lo ∧ e.hi ≤ v.hi) →
      e.slot < 6 ∧ e.hi = endpoint e.owner e.slot)
  test2 : e.first = false → v.Has e.named ∧ ¬(v.lo ≤ e.lo ∧ e.hi ≤ v.hi)
  price : 0 ≤ e.ratio ∧ e.ratio ≤ C (v.h+1)
  cost : e.amount ≤ 16*e.ratio
  floorLo : (e.index:Rat) ≤ scale v.h * e.before
  floorHi : scale v.h * e.before < (e.index:Rat) + 1
  marked : 0 ≤ e.cutoff ∧ scale v.h * (e.before - e.cutoff) ≥ 1
  upto : e.before ≤ V

/-- The variation before the cutoff includes all updates up to a payment
at most the new cut. Otherwise the later support ends strictly before
the older payment block. Pricing is invoked only for eligible options
within the same account test. -/
structure Event.Follows (j i : Event) : Prop where
  payment : i.before ≤ j.cutoff ∨ j.hi < i.service
  price : i.index = j.index → i.first = j.first → i.start ≤ j.lo → j.hi < i.service →
    PriceUpdate i.ratio j.ratio

private def firstKey (v : Block) (e : Event) : Nat :=
  if v.lo ≤ e.lo ∧ e.hi ≤ v.hi then 0
  else 1 + 12*e.owner.h + (if e.owner.lo = v.lo then 0 else 6) + e.slot

private def insideKey (v : Block) (e : Event) : Nat :=
  if e.strip.hi ≤ v.lo then 0 else min e.strip.h v.h

private def secondKey (v : Block) (e : Event) : Nat :=
  if e.hi ≤ v.hi then insideKey v e
  else if e.hi = v.hi+1 then v.h+1
  else if v.hi ≤ e.lo+1 then v.h+2
  else v.h+3+e.side

def Event.key (e : Event) (v : Block) : Nat :=
  if e.first then firstKey v e else 1+12*(v.h+1)+secondKey v e

variable {v : Block} {V : Rat} {i j e : Event}

private theorem first_limit (h : e.Local v V) (hf : e.first = true) :
    firstKey v e ≤ 12*(v.h+1) := by
  obtain ⟨ht, _, _, slot⟩ := h.test1 hf
  unfold firstKey
  split
  · omega
  · have := (slot (by assumption)).1
    split <;> omega

theorem Event.Local.limit (h : e.Local v V) : e.key v < 32*(v.h+1) := by
  unfold key
  split
  · have := first_limit h (by assumption); omega
  · have := h.form
    unfold secondKey insideKey
    split
    · split <;> omega
    · split
      · omega
      · split <;> omega

private theorem right_neighbor (h : e.Local v V) (hf : e.first = true)
    (cross : ¬(v.lo ≤ e.lo ∧ e.hi ≤ v.hi)) (ne : e.owner.lo ≠ v.lo) :
    e.owner.hi = v.hi := by
  obtain ⟨ht, contained, _, _⟩ := h.test1 hf
  obtain ⟨lo, hi⟩ := aligned ht
  have reach := h.reach
  unfold inside at contained
  omega

private theorem first_eligible (hi : i.Local v V) (hj : j.Local v V)
    (fi : i.first = true) (fj : j.first = true) (eq : firstKey v i = firstKey v j)
    (dec : j.hi < i.hi) : i.start ≤ j.lo := by
  obtain ⟨_, _, ex, opi⟩ := hi.test1 fi
  obtain ⟨_, _, _, opj⟩ := hj.test1 fj
  have name := hi.named_in
  unfold Block.Has at ex
  unfold firstKey at eq
  by_cases ci : v.lo ≤ i.lo ∧ i.hi ≤ v.hi
  · rw [if_pos ci] at eq
    split at eq <;> omega
  · rw [if_neg ci] at eq
    by_cases cj : v.lo ≤ j.lo ∧ j.hi ≤ v.hi
    · rw [if_pos cj] at eq; omega
    rw [if_neg cj] at eq
    obtain ⟨si, ei⟩ := opi ci
    obtain ⟨sj, ej⟩ := opj cj
    have same : i.owner.h = j.owner.h ∧ i.slot = j.slot ∧
        (i.owner.lo = v.lo ↔ j.owner.lo = v.lo) := by
      split at eq <;> split at eq <;> omega
    obtain ⟨ht, slot, side⟩ := same
    have owner : i.owner = j.owner := by
      apply Block.ext ht
      by_cases left : i.owner.lo = v.lo
      · have ee := left.trans (side.mp left).symm
        unfold Block.lo at ee
        rw [ht] at ee
        exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) ee
      · have ee := (right_neighbor hi fi ci left).trans
          (right_neighbor hj fj cj (fun he => left (side.mpr he))).symm
        unfold Block.hi at ee
        rw [ht] at ee
        exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) ee)
    rw [slot, owner] at ei
    omega


/-- A left-crossing support ending inside the account node has one of
h+1 possible right edges. The endpoint may be just the extra block. -/
private theorem inside_end (he : e.Local v V) (hf : e.first = false)
    (ends : e.hi ≤ v.hi) : e.hi = v.lo + 2^(insideKey v e) := by
  have form := he.form
  have test := he.test2 hf
  have nm := he.named_in
  unfold Block.Has at test
  have w := e.strip.width
  have span := v.width
  unfold insideKey
  split
  · rw [Nat.pow_zero]; omega
  · rename_i h
    by_cases height : e.strip.h ≤ v.h
    · have contained := nest (a:=e.strip) (b:=v) height (by omega) (by omega)
      unfold inside at contained
      rw [Nat.min_eq_left height]
      omega
    · have contained := nest (a:=v) (b:=e.strip) (by omega) (by omega) (by omega)
      unfold inside at contained
      rw [Nat.min_eq_right (by omega)]
      omega

private theorem nested_start (hi : i.Local v V) (hj : j.Local v V)
    (dec : j.hi < i.hi) (side : i.side = j.side)
    (loi : i.lo+1 < v.hi) (loj : j.lo+1 < v.hi)
    (hii : v.hi+1 < i.hi) (hij : v.hi+1 < j.hi) : i.start ≤ j.lo := by
  have fi := hi.form
  have fj := hj.form
  have oi : i.strip.lo < j.strip.hi := by omega
  have oj : j.strip.lo < i.strip.hi := by omega
  have before := hi.supports
  by_cases hh : j.strip.h ≤ i.strip.h
  · have sub := nest hh oi oj
    unfold inside at sub
    omega
  · have sub := nest (a:=i.strip) (b:=j.strip) (by omega) oj oi
    unfold inside at sub
    omega

private theorem second_eligible (hi : i.Local v V) (hj : j.Local v V)
    (fi : i.first = false) (fj : j.first = false) (eq : secondKey v i = secondKey v j)
    (dec : j.hi < i.hi) : i.start ≤ j.lo := by
  have ai : insideKey v i ≤ v.h := by unfold insideKey; split <;> omega
  have aj : insideKey v j ≤ v.h := by unfold insideKey; split <;> omega
  have name := hi.named_in
  have mem := (hi.test2 fi).1
  unfold Block.Has at mem
  unfold secondKey at eq
  by_cases y : i.hi ≤ v.hi
  · have y' : j.hi ≤ v.hi := by omega
    rw [if_pos y, if_pos y'] at eq
    have a := inside_end hi fi y
    have b := inside_end hj fj y'
    rw [eq] at a
    omega
  rw [if_neg y] at eq
  by_cases y' : j.hi ≤ v.hi
  · rw [if_pos y'] at eq
    split at eq
    · omega
    · split at eq <;> omega
  rw [if_neg y'] at eq
  by_cases next : i.hi = v.hi+1
  · omega
  rw [if_neg next] at eq
  by_cases next' : j.hi = v.hi+1
  · rw [if_pos next'] at eq
    split at eq <;> omega
  rw [if_neg next'] at eq
  split at eq <;> split at eq
  · omega
  · omega
  · omega
  · exact nested_start hi hj dec (by omega) (by omega) (by omega) (by omega) (by omega)

theorem Event.Local.positive (hv : e.Local v V) : 0 < e.index := by
  have := hv.floorHi
  obtain ⟨nn, marked⟩ := hv.marked
  have sc := scale_pos v.h
  have := Rat.mul_nonneg (show 0 ≤ scale v.h by grind) nn
  apply Rat.natCast_lt_natCast.mp
  rw [Rat.natCast_ofNat]
  grind

/-- The cutoff test uses every payment, even those on unselected
requests. A shared index forces the later support below the earlier
payment, before any price comparison is made. -/
private theorem order_payment (hi : i.Local v V) (hj : j.Local v V)
    (p : j.Follows i) (idx : i.index = j.index) : j.hi < i.service := by
  rcases p.payment with early | done
  · have := hi.floorLo
    have := hj.floorHi
    have := hj.marked.2
    have := scale_pos v.h
    have := Rat.mul_le_mul_of_nonneg_left early (show 0 ≤ scale v.h by grind)
    have eq : (i.index:Rat) = j.index := congrArg Nat.cast idx
    grind
  · exact done

theorem local_growth (hi : i.Local v V) (hj : j.Local v V)
    (p : j.Follows i) (idx : i.index = j.index) (key : i.key v = j.key v) :
    3*i.ratio ≤ 2*j.ratio := by
  have order := order_payment hi hj p idx
  have dec : j.hi < i.hi := Nat.lt_of_lt_of_le order hi.supports.2
  apply geometric hi.price.1
  unfold Event.key at key
  cases fi : i.first <;> cases fj : j.first <;> simp only [fi,fj,if_true,if_false,
    Bool.false_eq_true] at key
  · have e := second_eligible hi hj fi fj (by omega) dec
    exact p.price idx (fi.trans fj.symm) e order
  · have := first_limit hj fj
    omega
  · have := first_limit hi fi
    omega
  · exact p.price idx (fi.trans fj.symm) (first_eligible hi hj fi fj key dec) order


private theorem split_sum {α : Type} (xs : List α) (f : α → Rat) (k : α → Nat) (m : Nat) :
    (xs.map f).sum =
      ((xs.filter fun a => decide (k a = m)).map f).sum +
      ((xs.filter fun a => decide (k a ≠ m)).map f).sum := by
  induction xs with
  | nil => simp; grind
  | cons a xs ih =>
    by_cases eq : k a = m <;> simp only [List.map_cons, List.sum_cons,
      List.filter_cons, eq, decide_true, decide_false, if_true, not_true, ne_eq] <;>
      grind

private theorem grouped {α : Type} {xs : List α} {p : α → Rat} {key : α → Nat}
    {cap : Rat} {n : Nat} (nn : 0 ≤ cap) (small : ∀ e ∈ xs, 0 ≤ p e ∧ p e ≤ cap)
    (valid : ∀ e ∈ xs, key e < n)
    (step : xs.Pairwise (fun j i => key i = key j → 3*p i ≤ 2*p j)) :
    (xs.map p).sum ≤ (n:Rat) * (3*cap) := by
  induction n generalizing xs with
  | zero =>
    have eq : xs = [] := by
      cases xs with
      | nil => rfl
      | cons e xs => have := valid e (by simp); omega
    rw [eq,List.map_nil,List.sum_nil,Rat.natCast_ofNat]
    grind
  | succ n ih =>
    let hi := fun e => decide (key e = n)
    let lo := fun e => decide (key e ≠ n)
    have high : ((xs.filter hi).map p).sum ≤ 3 * cap := by
      apply exp_sum nn (fun e he => small e (List.mem_filter.mp he).1)
      apply (step.filter hi).imp_of_mem
      intro j i hj hi' h
      have i_n := of_decide_eq_true (List.mem_filter.mp hi').2
      have j_n := of_decide_eq_true (List.mem_filter.mp hj).2
      exact h (i_n.trans j_n.symm)
    have low := ih (xs:=xs.filter lo) (fun e he => small e (List.mem_filter.mp he).1)
      (fun e he => by
        have lt := valid e (List.mem_filter.mp he).1
        have ne : key e ≠ n := of_decide_eq_true (List.mem_filter.mp he).2
        omega) (step.filter lo)
    rw [split_sum xs p key n,Rat.natCast_add,Rat.natCast_ofNat]
    unfold hi at high
    unfold lo at low
    grind

def Event.tag (e : Event) (v : Block) := (e.index - 1) * (32*(v.h+1)) + e.key v

private theorem tag_index (he : e.Local v V) :
    e.tag v / (32*(v.h+1)) = e.index - 1 := by
  apply Nat.div_eq_of_lt_le
  · exact Nat.le_add_right _ _
  · rw [Nat.succ_mul]
    exact Nat.add_lt_add_left he.limit _

private theorem max_index {rows : List Event} (hV : 0 ≤ V)
    (hv : ∀ e ∈ rows, e.Local v V) :
    ∃ n : Nat, (n:Rat) ≤ scale v.h * V ∧ ∀ e ∈ rows, e.index ≤ n := by
  have sc := scale_pos v.h
  induction rows with
  | nil =>
    refine ⟨0, ?_, by simp⟩
    rw [Rat.natCast_ofNat]
    exact Rat.mul_nonneg (by grind) hV
  | cons e es ih =>
    obtain ⟨n, bound, valid⟩ := ih (fun a ha => hv a (List.mem_cons_of_mem _ ha))
    have localE := hv e (by simp)
    have index : (e.index:Rat) ≤ scale v.h * V :=
      Rat.le_trans localE.floorLo (Rat.mul_le_mul_of_nonneg_left localE.upto (by grind))
    refine ⟨max n e.index, ?_, ?_⟩
    · by_cases h : n ≤ e.index
      · rw [Nat.max_eq_right h]; exact index
      · rw [Nat.max_eq_left (by omega)]; exact bound
    · intro a ha
      rcases List.mem_cons.mp ha with eq | tail
      · subst a; omega
      · have := valid a tail; omega

def charge (rows : List Event) : Rat := (rows.map Event.amount).sum

/-- Proposition 4.9(2), for the chronological data of a single node.
V is required to cover only variation *before* the most recent event. -/
theorem variation_bound {v : Block} {V : Rat} {rows : List Event}
    (hV : 0 ≤ V) (hv : ∀ e ∈ rows, e.Local v V) (hp : rows.Pairwise Event.Follows) :
    charge rows ≤ (T v.h : Rat) * V := by
  obtain ⟨n, upper, ub⟩ := max_index hV hv
  have tags : ∀ e ∈ rows, e.tag v < n*(32*(v.h+1)) := by
    intro e he
    have positive := (hv e he).positive
    have small := (hv e he).limit
    have le := ub e he
    have := Nat.mul_le_mul_right (32*(v.h+1))
      (show e.index - 1 + 1 ≤ n by omega)
    rw [Nat.succ_mul] at this
    unfold Event.tag
    omega
  have growth : rows.Pairwise (fun j i => i.tag v = j.tag v → 3*i.ratio ≤ 2*j.ratio) := by
    apply hp.imp_of_mem
    intro j i hj hi pair eq
    have a := hv i hi
    have b := hv j hj
    have ieq : i.index = j.index := by
      have ei := tag_index a
      have ej := tag_index b
      rw [eq] at ei
      have := a.positive
      have := b.positive
      omega
    unfold Event.tag at eq
    rw [ieq] at eq
    exact local_growth a b pair ieq (by omega)
  have c0 := Rat.natCast_nonneg (a:=C (v.h+1))
  have ratios := grouped (p:=Event.ratio) (key:=fun e => e.tag v) c0
    (fun e h => (hv e h).price) tags growth
  have costs := sum_le (xs:=rows) (k:=1) (f:=Event.amount) (t:=16) (g:=Event.ratio)
    (fun e h => by have := (hv e h).cost; grind)
  rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_add,
    Rat.natCast_ofNat, Rat.natCast_ofNat] at ratios
  have pos := Rat.natCast_nonneg (a:=v.h)
  have nc := Rat.mul_nonneg (show 0 ≤ (v.h:Rat)+1 by grind) c0
  have bound := Rat.mul_le_mul_of_nonneg_right upper nc
  have val := Rat.mul_nonneg (Rat.natCast_nonneg (a:=n)) nc
  unfold scale at bound
  unfold charge T
  rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_pow,
    Rat.natCast_pow, Rat.natCast_add, Rat.natCast_ofNat, Rat.natCast_ofNat]
  grind

end Balance_Game.Variation
