import Balance_Game.Edge
import Balance_Game.Price

/-! §4.7: a transfer crossing a subtree can be priced against a parent
option. All nodes are in site coordinates. The downstream flow sum uses
one transfer per name and normalizes by the product strictly above v. -/
namespace Balance_Game.Crossings

open Balance_Game.Balance Balance_Game.Price Balance_Game.Funding

def Receiver (M : Offer) (u : Nat) (r : Node) : Prop :=
  r = atSite 0 u ∨ (M.owner.within r ∧ ¬r.has u) ∨ (¬M.owner.within r ∧ r.has u)

variable {h : List Op} {x : Nat} {v r : Node} {M D : Offer} {u : Nat} {s : State}

def Touches (w : Window) (r : Node) := ∃ z, w.has z ∧ r.has z

theorem Touches.lift {w : Window} (t : Touches w r) (below : r.within v) :
    Touches w v := by
  obtain ⟨z,inw,inr⟩ := t
  exact ⟨z,inw,Node.enlarge inr below⟩

theorem owner_meets (hm : M ∈ options h x) : Touches (inner h x) M.owner := by
  obtain ⟨_,own,sub,_⟩ := offer_spec hm
  obtain ⟨z,w,o⟩ := (owned_geometry own).touches
  exact ⟨z,⟨Nat.le_trans sub.1 w.1,Nat.lt_of_lt_of_le w.2 sub.2⟩,o⟩

theorem owner_inside (hm : M ∈ options h x) (inside : (inner h x).inside v) :
    M.owner.within v := by
  obtain ⟨_,own,sub,_⟩ := offer_spec hm
  exact ((owned_geometry own).subtree v
    ⟨Nat.le_trans inside.1 sub.1,Nat.le_trans sub.2 inside.2⟩).1

theorem receiver_meets (sel : Sparse h x) (hm : M ∈ options h x)
    (hn : u ∈ names h x) (received : Receiver M u r) : Touches (inner h x) r := by
  have hw := (sel.in_window u hn).2
  rcases received with rfl|⟨a,_⟩|⟨_,a⟩
  · exact ⟨u,hw,here 0 u⟩
  · exact (owner_meets hm).lift a
  · exact ⟨u,hw,a⟩

theorem receiver_inside (sel : Sparse h x) (hm : M ∈ options h x)
    (hn : u ∈ names h x) (received : Receiver M u r) (inside : (inner h x).inside v) :
    r.within v := by
  have hw := (sel.in_window u hn).2
  have hv : v.has u := ⟨Nat.le_trans inside.1 hw.1,Nat.lt_of_lt_of_le hw.2 inside.2⟩
  have below := owner_inside hm inside
  rcases received with rfl|⟨a,b⟩|⟨b,a⟩
  · exact Node.ancestor (Nat.zero_le _) (here 0 u) hv
  · have r₁ := Node.enlarge M.owner.at_lo a
    have v₁ := Node.enlarge M.owner.at_lo below
    by_cases le : r.ht ≤ v.ht
    · exact Node.ancestor le r₁ v₁
    · exact False.elim (b (Node.enlarge hv (Node.ancestor (by omega) v₁ r₁)))
  · by_cases le : r.ht ≤ v.ht
    · exact Node.ancestor le a hv
    · exact False.elim (b (Node.trans below (Node.ancestor (by omega) hv a)))

theorem crosses (sel : Sparse h x) (hm : M ∈ options h x) (hd : D ∈ options h x)
    (hn : u ∈ names h x) (received : Receiver M u r)
    (cross : ¬ (D.owner.within v ↔ r.within v)) :
    Touches (inner h x) v ∧ ¬ (inner h x).inside v := by
  constructor
  · by_cases src : D.owner.within v
    · exact (owner_meets hd).lift src
    · have tgt : r.within v := Classical.byContradiction fun no =>
        cross ⟨fun td => False.elim (src td),fun tr => False.elim (no tr)⟩
      exact (receiver_meets sel hm hn received).lift tgt
  · intro inside
    exact cross ⟨fun _ => receiver_inside sel hm hn received inside,
      fun _ => owner_inside hd inside⟩

theorem exclusive (sel : Sparse h x) (hm : M ∈ options h x) (hn : u ∈ names h x)
    (excl : (M.owner.within v ∧ ¬v.has u) ∨ (¬M.owner.within v ∧ v.has u)) :
    Touches (inner h x) v ∧ ¬ (inner h x).inside v := by
  refine ⟨receiver_meets sel hm hn (.inr excl), ?_⟩
  intro inside
  have hw := (sel.in_window u hn).2
  have hv : v.has u := ⟨Nat.le_trans inside.1 hw.1,Nat.lt_of_lt_of_le hw.2 inside.2⟩
  exact excl.elim (fun e => e.2 hv) (fun e => e.1 (owner_inside hm inside))


theorem price_edge (sel : Sparse h x) (low : ∀ a ∈ options h x, price s M.owner ≤ price s a.owner)
    (edge : Touches (inner h x) v ∧ ¬(inner h x).inside v) :
    price s M.owner ≤ (C (v.ht+1):Rat)*product s (Price.parent v) := by
  obtain ⟨a,ha,eq⟩ := crossed_edge sel edge.1 edge.2
  have bound := low a ha
  rw [eq] at bound
  exact bound

theorem variation_price (sel : Sparse h x) (hm : M ∈ options h x)
    (hn : u ∈ names h x) (low : ∀ a ∈ options h x, price s M.owner ≤ price s a.owner)
    (excl : (M.owner.within v ∧ ¬v.has u) ∨ (¬M.owner.within v ∧ v.has u)) :
    price s M.owner ≤ (C (v.ht+1):Rat)*product s (Price.parent v) :=
  price_edge sel low (exclusive sel hm hn excl)

theorem price_lower (s : State) {d v : Node} (sub : d.within v) :
    product s (Price.parent v) * mult s v ≤ price s d := by
  have mono := product_mono s sub
  have pos : 0 < C d.ht := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))
  have lo := Rat.natCast_le_natCast.mpr (show 1 ≤ C d.ht by omega)
  rw [Rat.natCast_ofNat] at lo
  have e := Rat.mul_le_mul_of_nonneg_right lo (Rat.le_of_lt (product_pos s d))
  rw [Rat.one_mul] at e
  rw [← product_eq]
  exact Rat.le_trans mono e

private theorem expensive_contra {a b c d e : Rat}
    (price : a ≤ c*d) (cheap : b ≤ 2*a) (large : d*(8*c) ≤ d*e)
    (lower : d*e ≤ b) (pos : 0 < a) : False := by grind

theorem bound (sel : Sparse h x) (hm : M ∈ options h x) (hd : D ∈ options h x)
    (hn : u ∈ names h x) (low : ∀ a ∈ options h x, price s M.owner ≤ price s a.owner)
    (cheap : price s D.owner ≤ 2 * price s M.owner) (rec : Receiver M u r)
    (cross : ¬ (D.owner.within v ↔ r.within v)) :
    2*price s D.owner ≤ (K v.ht:Rat)*product s (Price.parent v) ∧
      ((Q v.ht:Rat) ≤ mult s v → ¬ D.owner.within v) := by
  have p := price_edge sel low (crosses sel hm hd hn rec cross)
  constructor
  · unfold K
    rw [Rat.natCast_mul,Rat.natCast_ofNat]
    grind
  · intro high sub
    unfold Q at high
    rw [Rat.natCast_mul,Rat.natCast_ofNat] at high
    have ge := Rat.mul_le_mul_of_nonneg_left high
      (Rat.le_of_lt (product_pos s (Price.parent v)))
    have small := price_lower s sub
    exact expensive_contra p cheap ge small (price_pos s M.owner)

end Balance_Game.Crossings
