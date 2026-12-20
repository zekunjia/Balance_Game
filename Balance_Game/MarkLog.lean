import Balance_Game.Turn
import Balance_Game.Accounts
import Balance_Game.Turnover

/-! §4: construct the actual one-step variation log. A witness name is
chosen deterministically among all names charging the same node; the
logged charge is the sum of their charges, not just the witness's. -/
namespace Balance_Game.Decision.Turn
open Balance_Game.Balance Balance_Game.Funding Balance_Game.Price Balance_Game.Turnover Balance_Game.Accounts
open Balance_Game.Variation (leafOf endpoint scale)

set_option exponentiation.threshold 512

variable (t : Turn)

def markRatio (v : Node) : Rat :=
  price t.s t.m.owner / product t.s (if t.m.owner.within v then v else parent v)

private def slot (a : Offer) :=
  ((List.range 6).find? fun i => decide (leafOf a.support.hi = endpoint (block a.owner) i)).getD 0

private def side (a : Offer) :=
  if a.support.lo = a.dest.lo then (if a.support.hi = a.dest.hi then 0 else 2) else 1

def entry (v : Node) (u : Nat) : Variation.Event where
  first := decide (t.m.owner.within v)
  owner := block t.m.owner
  strip := block t.m.dest
  side := side t.m
  slot := slot t.m
  named := leafOf u
  start := leafOf (inner t.h t.x).lo
  lo := leafOf t.m.support.lo
  hi := leafOf t.m.support.hi
  service := leafOf t.d.support.hi
  index := (scale v.ht * (t.s v).variation).floor.toNat
  before := (t.s v).variation
  cutoff := (t.cut v).variation
  ratio := t.markRatio v
  amount := t.input.charge v

def mark (v : Node) : Option Variation.Event :=
  ((names t.h t.x).find? fun u => decide (t.receiver u = (v,true))).map (t.entry v)

theorem markInfo {v : Node} {e : Variation.Event} (eq : t.mark v = some e) :
    ∃ u ∈ names t.h t.x, t.receiver u = (v,true) ∧ e = t.entry v u := by
  obtain ⟨u,h,rfl⟩ := Option.map_eq_some_iff.mp eq
  have e := List.find?_some h
  exact ⟨u,List.mem_of_find?_eq_some h,of_decide_eq_true e,rfl⟩

theorem markStep (v : Node) : t.input.charge v = cost Variation.Event.amount (t.mark v) := by
  unfold mark
  cases eq : (names t.h t.x).find? (fun u => decide (t.receiver u = (v,true))) with
  | some u => rfl
  | none =>
    change t.charges true v = 0
    unfold charges
    have no := List.find?_eq_none.mp eq
    clear eq
    generalize names t.h t.x = xs at *
    induction xs with
    | nil => rfl
    | cons u us ih =>
      have rest := ih (fun i hi => no i (List.mem_cons_of_mem _ hi))
      have no' : ¬ t.receiver u = (v,true) := by
        exact fun h => no u (by simp) (decide_eq_true h)
      rw [List.map_cons,List.sum_cons, rest, Rat.add_zero]
      simp only [Flow.received]
      split
      · exact if_neg (by intro e; exact no' (Prod.ext e (by assumption)))
      · rfl


private theorem addWidth (x n : Nat) : leafOf (x + width n) = leafOf x + 2^n := by
  have eq : width n = width 0 * 2^n := by simp [width]
  rw [leaf_eq,leaf_eq,eq,Nat.add_mul_div_left _ _ (width_pos 0)]

private theorem lower (u : Node) : leafOf u.lo = (block u).lo := by
  have eq : width u.ht = 2^u.ht * width 0 := by simp [width,Nat.mul_comm]
  rw [leaf_eq, Node.lo,eq,← Nat.mul_assoc,Nat.mul_div_cancel _ (width_pos 0)]
  rfl

private theorem upper (u : Node) : leafOf u.hi = (block u).hi := by
  rw [u.span,addWidth,lower,(block u).width]
  rfl

private theorem sameSite (u : Node) (a : Nat) :
    (block u).Has (leafOf a) ↔ u.has a := by
  obtain ⟨l,r⟩ := node_aligned u (Nat.zero_le _)
  rw [Forest.Block.Has, ← lower, ← upper, floor_le l, floor_lt r]
  rfl

private theorem inBlock {a : Offer} {v : Node} (shape : Support a) :
    ((block v).lo ≤ leafOf a.support.lo ∧ leafOf a.support.hi ≤ (block v).hi) ↔
       a.support.inside v := by
  rw [← lower, ← upper, floor_le (node_aligned _ (Nat.zero_le _)).1, floor_le shape.aligned.2]
  rfl

private theorem form {a : Offer} (hh : Support a) :
    (side a = 0 ∧ leafOf a.support.lo = (block a.dest).lo ∧ leafOf a.support.hi = (block a.dest).hi) ∨
    (side a = 1 ∧ leafOf a.support.lo+1 = (block a.dest).lo ∧ leafOf a.support.hi = (block a.dest).hi) ∨
    (side a = 2 ∧ leafOf a.support.lo = (block a.dest).lo ∧ leafOf a.support.hi = (block a.dest).hi+1) := by
  rw [← lower,← upper]
  have pos := width_pos 0
  unfold side
  rcases hh.form with ⟨l,r⟩ | ⟨l,r⟩ | ⟨l,r⟩
  · rw [l,r]
    exact .inl ⟨by simp,rfl,rfl⟩
  · rw [← l,r, addWidth]
    exact .inr (.inl ⟨by split <;> omega, rfl,rfl⟩)
  · rw [l,r,addWidth]
    exact .inr (.inr ⟨by simp [Nat.ne_of_gt pos],rfl,rfl⟩)

private theorem endsAt {u : Node} {n e : Nat} {a : Offer} (height : u.ht = n+1)
    (d : width n ∣ e) (off : a ∈ edgeOffers u e) :
    leafOf a.support.hi = leafOf e + 1 ∨ leafOf a.support.hi = leafOf e + 2^(u.ht-4) := by
  have ep : 0 < e := Nat.pos_of_ne_zero (by intro eq; simp [edgeOffers,eq] at off)
  have div := Nat.dvd_trans (width_dvd (show u.ht - 4 ≤ n by omega)) d
  have right := (at_edge ep div).2
  simp only [edgeOffers,if_neg (Nat.ne_of_gt ep),List.mem_cons,List.not_mem_nil,or_false] at off
  rcases off with rfl|rfl
  · exact .inl (addWidth e 0)
  · change _ ∨ leafOf (atSite (u.ht-4) e).hi = _
    rw [Node.span,right,addWidth]
    exact .inr rfl

private theorem six {a : Offer} {v : Node} (own : a ∈ owned v) :
    ∃ i < 6, leafOf a.support.hi = endpoint (block v) i := by
  rcases v with ⟨n,k⟩
  cases n with
  | zero =>
    simp [owned] at own
    rw [own]
    refine ⟨0, by decide, ?_⟩
    change leafOf (Node.mk 0 k).hi = _
    rw [upper,Forest.Block.width]
    rfl
  | succ n =>
    let v := Node.mk (n+1) k
    have both := node_aligned v (Nat.le_succ n)
    have mid := node_aligned (L n k) (Nat.le_refl n)
    simp only [owned,List.mem_append] at own
    rcases own with (l|c)|r
    · have e := endsAt rfl both.1 l
      rw [lower] at e
      exact e.elim (fun b => ⟨0,by decide,b⟩) (fun b => ⟨1,by decide,b⟩)
    · have e := endsAt rfl mid.2 c
      rw [Node.span,addWidth, ← (split_geometry n k).1, lower] at e
      exact e.elim (fun b => ⟨2,by decide,b⟩) (fun b => ⟨3,by decide,b⟩)
    · have e := endsAt rfl both.2 r
      rw [upper] at e
      exact e.elim (fun b => ⟨4,by decide,b⟩) (fun b => ⟨5,by decide,b⟩)

private theorem slotSpec {a : Offer} (own : a ∈ owned a.owner) :
    slot a < 6 ∧ leafOf a.support.hi = endpoint (block a.owner) (slot a) := by
  unfold slot
  cases eq : (List.range 6).find? (fun i => decide (leafOf a.support.hi = endpoint (block a.owner) i)) with
  | none =>
    obtain ⟨i,small,hit⟩ := six own
    exact False.elim (List.find?_eq_none.mp eq i (List.mem_range.mpr small) (decide_eq_true hit))
  | some i =>
    have h := List.find?_some eq
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some eq),of_decide_eq_true h⟩


/-! Cumulative index and per-request cost. -/

private theorem floorBounds (q : Rat) (pos : 0 ≤ q) :
    (q.floor.toNat:Rat) ≤ q ∧ q < (q.floor.toNat:Rat) + 1 := by
  have lo : 0 ≤ q.floor := Rat.le_floor_iff.mpr pos
  have h : (q.floor.toNat:Rat) = (q.floor:Rat) := by
    rw [← Rat.intCast_natCast,Int.toNat_of_nonneg lo]
  rw [h]
  have g := Rat.lt_floor_add_one q
  rw [Rat.intCast_add,Rat.intCast_ofNat] at g
  exact ⟨Rat.floor_le q,g⟩

theorem indexBounds (v : Node) (u : Nat) (hcut : 0 ≤ (t.cut v).variation)
    (hm : marked t.s t.cut v) :
    ((t.entry v u).index:Rat) ≤ scale v.ht * (t.s v).variation ∧
      scale v.ht * (t.s v).variation < ((t.entry v u).index:Rat) + 1 := by
  have pos : 0 ≤ scale v.ht := by
    have lo : 0 ≤ (v.ht:Rat)+1 := by have := Rat.natCast_nonneg (a:=v.ht); grind
    unfold scale
    rw [Rat.pow_succ,Rat.pow_one]
    exact Rat.mul_nonneg (by decide) (Rat.mul_nonneg lo lo)
  apply floorBounds
  have aux := Rat.mul_nonneg pos hcut
  unfold marked at hm
  grind

private theorem ratioBounds {p c l w : Rat} (pp : 0 < p) (pl : 0 < l)
    (pw : w ≤ l) (pc : 0 ≤ c) (small : p ≤ c*w) : 0 ≤ p/l ∧ p/l ≤ c := by
  have hi := Rat.mul_le_mul_of_nonneg_left pw pc
  constructor
  · rw [← Rat.not_lt, Rat.div_lt_iff pl, Rat.zero_mul]
    exact Rat.not_lt.mpr (Rat.le_of_lt pp)
  · rw [← Rat.not_lt, Rat.lt_div_iff pl]
    grind

private theorem costSum {xs : List Nat} {f : Nat → Rat} {b : Rat}
    (cost : ∀ u, f u ≤ b) : (xs.map f).sum ≤ b * (xs.length : Rat) := by
  induction xs with
  | nil => change (0:Rat) ≤ b*0; grind
  | cons u us ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
    have := cost u
    grind

private theorem priceCost {p w B a b : Rat} (pp : 0 < p) (cheap : p ≤ 2*w)
    (bp : 0 < B) (pa : 0 < a) (pb : 0 < b) (le : b ≤ a) :
    0 ≤ 4*(2*p/B/a) ∧ 4*(2*p/B/a)*B ≤ 16*(w/b) := by
  have nn : 0 ≤ (2*p/B/a) := by
    rw [← Rat.not_lt, Rat.div_lt_iff pa, Rat.zero_mul, Rat.div_lt_iff bp, Rat.zero_mul]
    grind
  have h := Rat.div_mul_cancel (show a ≠ 0 by grind) (a:=2*p/B)
  have h' := Rat.div_mul_cancel (show B ≠ 0 by grind) (a:=2*p)
  have w' := Rat.div_mul_cancel (show b ≠ 0 by grind) (a:=w)
  have z := Rat.mul_le_mul_of_nonneg_left le nn
  have ze := Rat.mul_le_mul_of_nonneg_right z (Rat.le_of_lt bp)
  have q := congrArg (fun x => x*B) h
  dsimp only at q
  exact ⟨by grind, Rat.le_of_mul_le_mul_right (by grind) pb⟩

private def denom (M : Offer) (v : Node) := if M.owner.within v then v else parent v

private theorem denomProd (M : Offer) (v : Node) (s : State) :
    product s (parent v) ≤ product s (denom M v) ∧ product s (denom M v) ≤ product s v := by
  have mono := product_mono s (Price.up v)
  unfold denom
  split <;> exact ⟨by grind,by grind⟩

theorem markPrice (sel : Sparse t.h t.x) {v : Node} {u : Nat} (hu : u ∈ names t.h t.x)
    (path : (t.m.owner.within v ∧ ¬v.has u) ∨ (¬t.m.owner.within v ∧ v.has u)) :
    0 ≤ t.markRatio v ∧ t.markRatio v ≤ (C (v.ht+1) : Rat) := by
  have g := t.choices sel
  have p := Crossings.variation_price sel g.minMem hu g.least path
  exact ratioBounds (price_pos _ _) (product_pos _ _) (denomProd t.m v t.s).1
    Rat.natCast_nonneg p

theorem markCost (sel : Sparse t.h t.x) (v : Node) : t.input.charge v ≤ 16*t.markRatio v := by
  have h := priceCost (price_pos t.s t.d.owner) (t.choices sel).cheap
    (Rat.natCast_pos.mpr (show 0 < Balance.B by decide)) (product_pos t.s v)
    (product_pos _ _) (denomProd t.m v t.s).2
  rw [← sel.named] at h
  apply Rat.le_trans _ h.2
  apply costSum
  intro u
  have nn := h.1
  simp only [Flow.received,Flow.amount,sel.named] at nn ⊢
  split
  · split
    · exact Rat.le_refl
    · exact nn
  · exact nn


theorem markPath {v : Node} {u : Nat} (eq : t.receiver u = (v,true)) :
    u < t.m.support.hi ∧
    ((t.m.owner.within v ∧ ¬v.has u) ∨ (¬t.m.owner.within v ∧ v.has u)) ∧
    marked t.s t.cut v := by
  have hh := target_spec t.s t.cut t.m u
  unfold receiver at eq
  rw [eq] at hh
  rcases hh with e|⟨hi,_,h⟩
  · simp at e
  · change onM t.s t.cut t.m.owner u v ∨ onX t.s t.cut t.m.owner u v at h
    rcases h with ⟨a,b,c⟩|⟨a,b,c⟩
    · exact ⟨hi,.inl ⟨a,b⟩,c⟩
    · exact ⟨hi,.inr ⟨a,b⟩,c⟩

private theorem overlap {a : Offer} (ha : Support a) (geom : Shape a.owner a) :
    leafOf a.support.lo < (block a.owner).hi ∧ (block a.owner).lo < leafOf a.support.hi := by
  obtain ⟨z,hw,hv⟩ := geom.touches
  rw [← upper,← lower,floor_lt (node_aligned _ (Nat.zero_le _)).2, floor_lt ha.aligned.2]
  exact ⟨Nat.lt_of_le_of_lt hw.1 hv.2,Nat.lt_of_le_of_lt hv.1 hw.2⟩



private theorem destHeight {a : Offer} {u : Node} (own : a ∈ owned u) : a.dest.ht ≤ u.ht := by
  have edge (e : Nat) (h : a ∈ edgeOffers u e) : a.dest.ht ≤ u.ht := by
    by_cases hz : e = 0
    · simp [edgeOffers,hz] at h
    simp only [edgeOffers,if_neg hz,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> exact Nat.sub_le _ _
  unfold owned at own
  split at own
  · simp at own
    rw [own]
    exact Nat.zero_le _
  · simp only [List.mem_append] at own
    rcases own with (l|c)|r
    · exact edge _ l
    · exact edge _ c
    · exact edge _ r

private theorem reach {a : Offer} (ha : Support a) (own : a ∈ owned a.owner) :
    (block a.owner).lo ≤ leafOf a.support.lo + 2^(block a.owner).h ∧
    leafOf a.support.hi ≤ (block a.owner).hi + 2^(block a.owner).h := by
  have small : 2^(block a.dest).h ≤ 2^(block a.owner).h :=
    Nat.pow_le_pow_right (by decide) (destHeight own)
  have span := (block a.dest).width
  have g := form ha
  have hits := overlap ha (owned_geometry own)
  omega

theorem markLocal (sel : Sparse t.h t.x) {v : Node} {e : Variation.Event}
    (hcut : 0 ≤ (t.cut v).variation) (eq : t.mark v = some e) :
    e.Local (block v) (t.s v).variation := by
  obtain ⟨u,hu,where_,rfl⟩ := t.markInfo eq
  obtain ⟨hi,path,mark⟩ := t.markPath where_
  have idx := t.indexBounds v u hcut mark
  have choice := t.choices sel
  have own := (offer_spec choice.minMem).2.1
  have geom := owned_geometry own
  have support := off_shape choice.minMem
  have p := price_pos t.s t.m.owner
  have early := choice.early t.m choice.minMem (by grind)
  refine ⟨form support, overlap support geom,
          ⟨leaf_mono (sel.in_window u hu).2.1, (floor_lt support.aligned.2).mpr hi⟩,
          ⟨leaf_mono (offer_spec choice.minMem).2.2.1.1, leaf_mono early⟩,
          reach support own, ?_, ?_, t.markPrice sel hu path, t.markCost sel v,
          idx.1,idx.2,⟨hcut,mark⟩,Rat.le_refl⟩
  · intro first
    have hv : t.m.owner.within v := of_decide_eq_true first
    have ex : ¬v.has u := path.elim (fun h => h.2) (fun h => False.elim (h.1 hv))
    refine ⟨Price.height hv, ⟨?_,?_⟩,fun h => ex ((sameSite v u).mp h),fun _ => slotSpec own⟩
    · change (block v).lo ≤ (block t.m.owner).lo
      rw [← lower,← lower]
      exact leaf_mono hv.1
    · change (block t.m.owner).hi ≤ (block v).hi
      rw [← upper,← upper]
      exact leaf_mono hv.2
  · intro second
    have ex : ¬ t.m.owner.within v := of_decide_eq_false second
    have hit : v.has u := path.elim (fun h => False.elim (ex h.1)) (fun h => h.2)
    exact ⟨(sameSite v u).mpr hit,fun h =>
      ex (geom.subtree v ((inBlock (v:=v) support).mp h)).1⟩

end Balance_Game.Decision.Turn
