import Balance_Game.Edge
import Balance_Game.Decision
import Balance_Game.Variation

/-! §4.4: repeat visits, strict ordering of support endpoints, and
the local combinatorial data for a site account. -/
namespace Balance_Game.Turnover

open Balance_Game.Balance Balance_Game.Variation Balance_Game.Decision Balance_Game.Funding Balance_Game.Price
open Balance_Game.Balance.Op

def Avoid (y : Nat) : List Op → Prop
  | [] => True
  | release _ :: mid => Avoid y mid
  | pay _ d :: mid => y < d ∧ Avoid y mid

theorem starts_before {u : Nat} {h : List Op} (old : u ∈ starts h) (mid : List Op) :
    u ∈ starts (mid ++ h) := by
  induction mid with
  | nil => exact old
  | cons op mid ih => cases op <;> simp [starts,ih]

theorem still_live {s : Select} {h mid : List Op} {u y : Nat}
    (ok : Settled s (mid ++ h)) (old : u ∈ starts h) (live : u ∈ covers y (mid ++ h)) :
    Avoid y mid ∧ u ∈ covers y h := by
  induction mid with
  | nil => exact ⟨trivial,live⟩
  | cons op mid ih =>
    cases op with
    | release a =>
      cases ok with
      | rel prev fresh =>
        have ne : u ≠ a := by
          intro eq
          exact fresh ((starts_iff _ _).mp (eq ▸ starts_before old mid))
        have back : u ∈ covers y (mid ++ h) := by
          by_cases hit : a ≤ y <;> simpa [covers,hit,ne] using live
        exact ih prev back
    | pay x d =>
      cases ok with
      | answer prev _ _ _ _ _ =>
        by_cases dy : d ≤ y
        · simp [covers,dy] at live
        · have back : u ∈ covers y (mid ++ h) := by simpa [covers,dy] using live
          obtain ⟨avoids,prior⟩ := ih prev back
          exact ⟨⟨Nat.lt_of_not_ge dy,avoids⟩,prior⟩

theorem shared {s : Select} {h mid : List Op} {u x y d : Nat}
    (ok : Settled s (mid ++ pay x d :: h)) (a : u ∈ names h x)
    (b : u ∈ names (mid ++ pay x d :: h) y) :
    y < d ∧ Avoid y mid := by
  have named {k c} (m : u ∈ names k c) : u ∈ covers c k :=
    firstJ_mem (Window.item.mp (List.mem_of_mem_drop (List.mem_of_mem_take m))).1
  have seen : u ∈ starts (pay x d :: h) := (covered_start (named a)).1
  obtain ⟨order,last⟩ := still_live ok seen (named b)
  refine ⟨Nat.lt_of_not_ge ?_,order⟩
  intro dy
  simp [covers,dy] at last

theorem survives {h mid : List Op} {u y : Nat}
    (avoids : Avoid y mid) (mem : u ∈ covers y h) :
    u ∈ covers y (mid ++ h) := by
  induction mid with
  | nil => exact mem
  | cons op mid ih =>
    cases op with
    | release a =>
      have prior := ih avoids
      by_cases hit : a ≤ y <;> simp [covers,hit,prior]
    | pay x d =>
      have prior := ih avoids.2
      simp [covers,Nat.not_le.mpr avoids.1,prior]

def front (h : List Op) (x : Nat) :=
  ((inner h x).items (firstJ h x)).take (8*B)

theorem through {h : List Op} {x u : Nat} (hu : u ∈ names h x) (a)
    (ha : a ∈ front h x) : a ∈ covers x h ∧ (inner h x).has a ∧ a ≤ u := by
  obtain ⟨m,inW⟩ := Window.item.mp (List.mem_of_mem_take ha)
  refine ⟨firstJ_mem m,inW,?_⟩
  let xs := (inner h x).items (firstJ h x)
  have sorted : xs.Pairwise (· ≤ ·) := (firstJ_sorted h x).sublist List.filter_sublist
  have sg : (xs.take (8*B) ++ xs.drop (8*B)).Pairwise (· ≤ ·) := by simpa using sorted
  exact (List.pairwise_append.mp sg).2.2 _ ha _ (List.mem_of_mem_take hu)

theorem firstJ_down {h : List Op} {x a u : Nat} (mem : a ∈ covers x h)
    (hu : u ∈ firstJ h x) (au : a ≤ u) : a ∈ firstJ h x := by
  let xs := (covers x h).mergeSort (fun a b => decide (a ≤ b))
  have raw := List.sorted_mergeSort (le := fun (a b : Nat) => decide (a ≤ b))
    (by intro a b c; simp; omega) (by intro a b; simp; omega) (covers x h)
  have sg : xs.Pairwise (· ≤ ·) := List.Pairwise.imp (fun e => of_decide_eq_true e) raw
  have sorted : (xs.take J ++ xs.drop J).Pairwise (· ≤ ·) := by simpa using sg
  have ma : a ∈ xs.take J ++ xs.drop J := by simpa [xs] using mem
  rcases List.mem_append.mp ma with p|p
  · exact p
  · have ua := (List.pairwise_append.mp sorted).2.2 _ hu _ p
    exact (Nat.le_antisymm ua au) ▸ hu

theorem persists {h mid : List Op} {x y u d : Nat} {s : Select}
    (ok : Settled s (mid ++ pay x d :: h)) (a : u ∈ names h x)
    (b : u ∈ names (mid ++ pay x d :: h) y) (dx : d ≤ x)
    (z : Nat) (hz : z ∈ front h x) : z ∈ firstJ (mid ++ pay x d :: h) y := by
  obtain ⟨yd,av⟩ := shared ok a b
  obtain ⟨orig,_,zu⟩ := through a z hz
  have m := (Window.item.mp (List.mem_of_mem_drop (List.mem_of_mem_take b))).1
  have uy := (covered_start (firstJ_mem m)).2
  have prior := covered_between orig (Nat.le_trans zu uy) (Nat.le_trans (Nat.le_of_lt yd) dx)
  apply firstJ_down _ m zu
  apply survives av
  simpa [covers,Nat.not_le.mpr yd] using prior

theorem leaf_eq (a : Nat) : leafOf a = a / width 0 := by simp [leafOf,width]

theorem leaf_mono {a b : Nat} (ab : a ≤ b) : leafOf a ≤ leafOf b :=
  Nat.div_le_div_right ab

theorem floor_eq {x : Nat} (d : width 0 ∣ x) : leafOf x * width 0 = x := by
  rw [leaf_eq, Nat.div_mul_cancel d]

theorem floor_le {x y : Nat} (d : width 0 ∣ x) : leafOf x ≤ leafOf y ↔ x ≤ y := by
  rw [leaf_eq y, Nat.le_div_iff_mul_le (width_pos _),floor_eq d]

theorem floor_lt {x y : Nat} (d : width 0 ∣ y) : leafOf x < leafOf y ↔ x < y := by
  have e := floor_le (y := x) d
  omega

structure Support (a : Offer) : Prop where
  aligned : a.support.aligned
  form :
      (a.support.lo = a.dest.lo ∧ a.support.hi = a.dest.hi) ∨
      (a.support.lo + width 0 = a.dest.lo ∧ a.support.hi = a.dest.hi) ∨
      (a.support.lo = a.dest.lo ∧ a.support.hi = a.dest.hi + width 0)

theorem edge_form {u : Node} {n e : Nat} (height : u.ht = n+1)
    (div : width n ∣ e) {a : Offer} (ha : a ∈ edgeOffers u e) : Support a := by
  have ep : 0 < e := Nat.pos_of_ne_zero (by intro eq; simp [edgeOffers,eq] at ha)
  let k := u.ht - 4
  let left := atSite k (e-1)
  let right := atSite k e
  have dv := Nat.dvd_trans (width_dvd (show k ≤ n by unfold k; omega)) div
  have w := Nat.dvd_trans (width_dvd (Nat.zero_le _)) div
  have e0 := Nat.le_of_dvd ep w
  obtain ⟨l,r⟩ := at_edge ep dv
  rw [edgeOffers, if_neg (Nat.ne_of_gt ep)] at ha
  change a ∈ [⟨u,left,⟨left.lo,e + width 0⟩⟩,⟨u,right,⟨e-width 0,right.hi⟩⟩] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl
  · exact ⟨⟨(node_aligned left (Nat.zero_le _)).1, Nat.dvd_add w (Nat.dvd_refl _)⟩,
      .inr (.inr ⟨rfl,congrArg (· + width 0) l.symm⟩)⟩
  · exact ⟨⟨Nat.dvd_sub w (Nat.dvd_refl _),(node_aligned right (Nat.zero_le _)).2⟩,
      .inr (.inl ⟨(Nat.sub_add_cancel e0).trans r.symm,rfl⟩)⟩

theorem off_shape {h : List Op} {x : Nat} {a : Offer} (ha : a ∈ options h x) : Support a := by
  have aux {u : Node} (m : a ∈ owned u) : Support a := by
    rcases u with ⟨n,i⟩
    cases n with
    | zero =>
      simp [owned] at m
      subst a
      exact ⟨node_aligned (leaf i) (Nat.zero_le _),.inl ⟨rfl,rfl⟩⟩
    | succ n =>
      have both := node_aligned (Node.mk (n+1) i) (Nat.le_succ n)
      have mid := node_aligned (L n i) (Nat.le_refl n)
      simp only [owned,List.mem_append] at m
      rcases m with (l|c)|r
      · exact edge_form rfl both.1 l
      · exact edge_form rfl mid.2 c
      · exact edge_form rfl both.2 r
  exact aux (offer_spec ha).2.1

theorem previous_option {h g : List Op} {x y : Nat} {M D : Offer}
    (old : Sparse h x) (served : D ∈ options h x) (later : M ∈ options g y)
    (left : leafOf (inner h x).lo ≤ leafOf M.support.lo)
    (right : leafOf M.support.hi < leafOf D.support.hi) :
    M ∈ options h x ∧ M.support.hi < D.support.hi := by
  have lt := (floor_lt (off_shape served).aligned.2).mp right
  have sub : M.support.sub (inner h x) := ⟨(floor_le (inner_aligned h x).1).mp left,
    Nat.le_trans (Nat.le_of_lt lt) (offer_spec served).2.2.1.2⟩
  have owned' := (offer_spec later).2.1
  have geometry := owned_geometry owned'
  have inside : M.support.inside ⟨level x,0⟩ := by
    refine ⟨by simp [Node.lo],?_⟩
    simp [Node.hi]
    exact Nat.le_trans sub.2 (Nat.le_trans (inner_end old) (Nat.le_of_lt (level_spec x).1))
  obtain ⟨z,hz,zo⟩ := geometry.touches
  have zx := Nat.le_trans (Nat.le_of_lt hz.2) (Nat.le_trans sub.2 (inner_end old))
  exact ⟨actual_eligible (node_listed (geometry.subtree _ inside).2 zo zx) owned' sub,lt⟩

theorem double_price {h g : List Op} {x y : Nat} {M D M' : Offer} {s : State}
    (old : Sparse h x) (chosen : Selected s (options h x) M D)
    (later : M' ∈ options g y)
    (left : leafOf (inner h x).lo ≤ leafOf M'.support.lo)
    (right : leafOf M'.support.hi < leafOf D.support.hi) :
    2 * price s M.owner < price s M'.owner := by
  obtain ⟨mem,lt⟩ := previous_option old chosen.served later left right
  have greater : ¬ price s M'.owner ≤ 2 * price s M.owner :=
    fun bad => Nat.not_le.mpr lt (chosen.early M' mem bad)
  grind

theorem ordered {h g : List Op} {x y d : Nat} {M D : Offer}
    (served : D ∈ options h x) (cur : Sparse g y) (later : M ∈ options g y)
    (inside : D.dest.has d) (yd : y < d) :
    leafOf M.support.hi < leafOf D.support.hi := by
  have old := Nat.lt_of_lt_of_le inside.2 (offer_spec served).2.2.2.1.2
  have new := Nat.le_trans (offer_spec later).2.2.1.2 (inner_end cur)
  exact (floor_lt (off_shape served).aligned.2).mpr (by omega)
