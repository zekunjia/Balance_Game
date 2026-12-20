import Balance_Game.Turnover
import Balance_Game.Accounts
import Balance_Game.Turn

/-! §4–5: read site charges and the witnesses for their bounds directly
from executed turns.  The site account of a leaf is the sum over its
physical sites. Named sites and physical sites occur in no prescribed
common order, so the exact debit equality uses both no-repetition proofs. -/
namespace Balance_Game.Decision.Turn

open Balance_Game.Balance Balance_Game.Turnover Balance_Game.Variation Balance_Game.Price Balance_Game.Funding Balance_Game.Accounts
open Balance_Game.Balance.Op
set_option exponentiation.threshold 1024

def ratio (t : Turn) (u : Nat) : Rat :=
  price t.s t.m.owner / product t.s (atSite 0 u)

def siteEntry (t : Turn) (u : Nat) : SiteUse where
  start := leafOf (inner t.h t.x).lo
  lo := leafOf t.m.support.lo
  hi := leafOf t.m.support.hi
  service := leafOf t.d.support.hi
  contributors := firstJ t.h t.x
  front := front t.h t.x
  ratio := t.ratio u
  amount := 4 * (Flow.amount t.s t.d.owner / product t.s (atSite 0 u))

def site (t : Turn) (u : Nat) : Option SiteUse :=
  if u ∈ names t.h t.x ∧ (t.receiver u).2 = false then some (t.siteEntry u) else none

theorem site_spec {t : Turn} {u : Nat} {e : SiteUse} (mem : t.site u = some e) :
    u ∈ names t.h t.x ∧ (t.receiver u).2 = false ∧ e = t.siteEntry u := by
  unfold site at mem
  split at mem
  · rename_i h
    exact ⟨h.1,h.2,(Option.some.inj mem).symm⟩
  · contradiction

private theorem count_once {xs : List Nat} (nd : xs.Nodup) (a : Nat) (ha : a ∈ xs) :
    xs.count a = 1 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨hx,nd⟩ := List.nodup_cons.mp nd
    by_cases ax : x = a
    · subst a
      simp [List.count_eq_zero_of_not_mem hx]
    · have m : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm ax)
      simp [ax,ih nd m]

private theorem common_sum {xs ys : List Nat} (nx : xs.Nodup) (ny : ys.Nodup)
    (f : Nat → Rat) :
    ((xs.filter fun u => decide (u ∈ ys)).map f).sum =
    ((ys.filter fun u => decide (u ∈ xs)).map f).sum := by
  have equal {as bs : List Rat} (p : as.Perm bs) : as.sum = bs.sum := by
    induction p with
    | nil => rfl
    | cons _ _ ih => simp only [List.sum_cons,ih]
    | swap => simp only [List.sum_cons]; grind
    | trans _ _ ih jh => exact ih.trans jh
  apply equal
  apply List.Perm.map
  apply List.perm_iff_count.mpr
  intro a
  by_cases h : a ∈ xs ∧ a ∈ ys
  · rw [count_once (List.filter_sublist.nodup nx) a (by simp [h.1,h.2]),
      count_once (List.filter_sublist.nodup ny) a (by simp [h.1,h.2])]
  · rw [List.count_eq_zero_of_not_mem (by simpa [not_and] using h),
      List.count_eq_zero_of_not_mem (by simpa [and_comm,not_and] using h)]

private theorem restrict_sum (xs ys : List Nat) (f : Nat → Rat) :
    (xs.map fun u => if u ∈ ys then f u else 0).sum =
    ((xs.filter fun u => decide (u ∈ ys)).map f).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => by_cases h : a ∈ ys <;> simp [h,ih,Rat.zero_add]

theorem at_leaf (u : Nat) (v : Node) : atSite 0 u = v ↔ u ∈ sites v := by
  rw [site_mem]
  constructor
  · rintro rfl
    exact ⟨rfl,here _ _⟩
  · intro h
    exact Node.unique (here 0 u) h.2 h.1.symm

theorem siteStep (t : Turn) (sel : Sparse t.h t.x) (v : Node) :
    t.input.site v = ((sites v).map fun u => cost SiteUse.amount (t.site u)).sum := by
  let f := fun u => if (t.receiver u).2 = false then (t.siteEntry u).amount else (0 : Rat)
  have ns : (sites v).Nodup := by
    unfold sites
    split
    · exact List.nodup_range'
    · exact List.nodup_nil
  calc
    t.input.site v = ((names t.h t.x).map fun u => if u ∈ sites v then f u else 0).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro u _
      change (if (t.receiver u).2 = false then Flow.received t.s t.d.owner (t.receiver u).1 v
        else 0) = _
      rcases target_spec t.s t.cut t.m u with h|h
      · change t.receiver u = _ at h
        by_cases e : atSite 0 u = v
        · have m := (at_leaf u v).mp e
          simp [f,h,m,Flow.received,siteEntry,e]
        · simp [f,h,Flow.received,e,← at_leaf]
      · have e : (t.receiver u).2 = true := h.2.1
        simp [f,e]
    _ = _ := by
      rw [restrict_sum,common_sum sel.distinct ns,← restrict_sum]
      apply congrArg List.sum
      apply List.map_congr_left
      intro u _
      by_cases m : u ∈ names t.h t.x <;> cases e : (t.receiver u).2 <;> simp [f,site,cost,m,e]

/-- A chosen support has one sparse destination and at most one other
leaf. Count that extra leaf by capacity, in physical coordinates. -/
theorem sparse_support {s : Select} {h : List Op} {x : Nat} {a : Offer}
    (prev : Settled s h) (sel : Sparse h x) (ha : a ∈ options h x) :
    ((firstJ h x).filter fun z => decide
      (leafOf a.support.lo ≤ leafOf z ∧ leafOf z < leafOf a.support.hi)).length ≤ 6*Balance.B := by
  obtain ⟨align,shape⟩ := off_shape ha
  have wing : ∃ w : Window, w.hi - w.lo ≤ width 0 ∧
      ∀ z, a.support.has z → a.dest.has z ∨ w.has z := by
    rcases shape with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
    · exact ⟨⟨0,0⟩,Nat.zero_le _,fun z m => .inl (by simpa [Window.has,Node.has,e,f] using m)⟩
    · refine ⟨⟨a.support.lo,a.dest.lo⟩,by dsimp; omega,fun z m => ?_⟩
      simp only [Window.has,Node.has] at *
      omega
    · refine ⟨⟨a.dest.hi,a.support.hi⟩,by dsimp; omega,fun z m => ?_⟩
      simp only [Window.has,Node.has] at *
      omega
  obtain ⟨w,small,cover⟩ := wing
  have nd := firstJ_nodup prev x
  have extra := Nat.le_trans (Window.cap nd w) small
  have thin := sel.thin a.dest (within_window (offer_spec ha).2.2.1 (offer_spec ha).2.2.2.1)
  let dest := (firstJ h x).filter fun z => decide (a.dest.has z)
  apply Nat.le_trans (m := (dest ++ w.items (firstJ h x)).length)
  · apply count_le (List.filter_sublist.nodup nd)
    intro z hz
    obtain ⟨mem,hit⟩ := List.mem_filter.mp hz
    obtain ⟨lower,upper⟩ := of_decide_eq_true hit
    rcases cover z ⟨(floor_le align.1).mp lower,(floor_lt align.2).mp upper⟩ with good|good
    · exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨mem,decide_eq_true good⟩))
    · exact List.mem_append.mpr (.inr (Window.item.mpr ⟨mem,good⟩))
  · rw [List.length_append]
    change a.dest.num (firstJ h x) + w.num (firstJ h x) ≤ _
    simp only [width,Nat.pow_zero,Nat.mul_one] at extra
    unfold Balance.t at thin
    omega

private theorem charge_fit {p q a b : Rat} (cheap : q ≤ 2*p) (pa : 0 < a) (pb : 0 < b) :
    b * (4 * (2*q/b/a)) ≤ 16 * (p/a) := by
  have h₁ := Rat.div_mul_cancel (a := p) (Rat.ne_of_gt pa)
  have h₂ := Rat.div_mul_cancel (a := 2*q/b) (Rat.ne_of_gt pa)
  have h₃ := Rat.div_mul_cancel (a := 2*q) (Rat.ne_of_gt pb)
  rw [← Rat.not_lt]
  intro h
  have bad := Rat.mul_lt_mul_of_pos_right h pa
  rw [Rat.mul_assoc 16, h₁, Rat.mul_assoc b, Rat.mul_assoc 4, h₂] at bad
  grind

theorem siteLocal (t : Turn) {s : Select} (prev : Settled s t.h) (sel : Sparse t.h t.x)
    (u : Nat) (e : SiteUse) (mem : t.site u = some e) : e.Local u := by
  obtain ⟨hu,_,rfl⟩ := site_spec mem
  have chosen := t.choices sel
  constructor
  · exact (List.take_sublist ..).nodup (List.filter_sublist.nodup (firstJ_nodup prev t.x))
  · change 8*Balance.B ≤ (Turnover.front t.h t.x).length
    rw [Turnover.front,List.length_take]
    have many := sel.many
    unfold Window.num at many
    omega
  · intro a ha
    obtain ⟨_,m,au⟩ := through hu a ha
    exact ⟨leaf_mono m.1,leaf_mono au⟩
  · exact sparse_support prev sel chosen.minMem
  · change 0 ≤ t.ratio u ∧ t.ratio u ≤ (C 0 : Rat)
    have p := product_pos t.s (atSite 0 u)
    have r := price_pos t.s t.m.owner
    unfold ratio
    constructor
    · rw [← Rat.not_lt, Rat.div_lt_iff p, Rat.zero_mul]
      exact Rat.not_lt.mpr (Rat.le_of_lt r)
    · rw [← Rat.not_lt, Rat.lt_div_iff p, Rat.not_lt]
      have hn := chosen.least _ (named_leaf_option sel hu)
      simp only [price,leafOffer,leaf,atSite] at hn ⊢
      exact hn
  · simp only [siteEntry,Flow.amount,ratio]
    exact charge_fit chosen.cheap (product_pos t.s (atSite 0 u))
      (Rat.natCast_pos.mpr (show 0 < Balance.B by decide))

/-- Ordered visits to a named site.  No matching of unrelated requests
is assumed: both the surviving prefix and the cutoff follow from the two
recorded rows, freshness of releases, and the actual intervening payment. -/
theorem sitePairs (t z : Turn) {s : Select} {mid : List Op} {d : Nat}
    (old : Sparse t.h t.x) (cur : Sparse z.h z.x) (ok : Settled s z.h)
    (later : z.h = mid ++ pay t.x d :: t.h) (inside : t.d.dest.has d)
    (u : Nat) (i j : SiteUse) (oi : t.site u = some i) (oj : z.site u = some j)
    (update : Avoid z.x mid → z.x < d → u < z.m.support.hi → (z.receiver u).2 = false →
      2 * price t.s t.m.owner < price t.s z.m.owner → PriceUpdate (t.ratio u) (z.ratio u)) :
    SiteUse.Follows u j i := by
  obtain ⟨ha,_,rfl⟩ := site_spec oi
  obtain ⟨hb,free,rfl⟩ := site_spec oj
  have uy := (covered_start (cur.in_window _ hb).1).2
  rw [later] at ok hb
  obtain ⟨yd,av⟩ := shared ok ha hb
  have A := t.choices old
  have Z := z.choices cur
  have before := ordered A.served cur Z.minMem inside yd
  have ends := Nat.lt_of_lt_of_le inside.2 (offer_spec A.served).2.2.2.1.2
  have dx := Nat.le_trans (Nat.le_of_lt ends)
    (Nat.le_trans (offer_spec A.served).2.2.1.2 (inner_end old))
  constructor
  · have cheap : price t.s t.m.owner ≤ 2 * price t.s t.m.owner := by
      have p := price_pos t.s t.m.owner
      grind
    have hi := A.early _ A.minMem cheap
    exact (floor_lt (off_shape A.minMem).aligned.2).mpr
      (Nat.lt_of_le_of_lt uy (Nat.lt_trans yd (Nat.lt_of_lt_of_le ends hi)))
  · exact before
  · intro a ma
    change a ∈ firstJ z.h z.x
    rw [later]
    exact persists ok ha hb dx a ma
  · intro live left right
    exact update av yd ((floor_lt (off_shape Z.minMem).aligned.2).mp live) free
      (double_price old A Z.minMem left right)

end Balance_Game.Decision.Turn


