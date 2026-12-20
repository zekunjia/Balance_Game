import Balance_Game.Window

/-! §4: eligible options in absolute coordinates. The supporting windows
use site coordinates, with exclusive upper bound. -/
namespace Balance_Game.Balance

set_option exponentiation.threshold 1024

deriving instance DecidableEq, Inhabited for Window
deriving instance Inhabited for Node

structure Offer where
  owner : Node
  dest : Node
  support : Window
  deriving DecidableEq, Repr, Inhabited

def leafOffer (i : Nat) : Offer := ⟨leaf i, leaf i, ⟨(leaf i).lo,(leaf i).hi⟩⟩

/-- Strips ending and beginning at a child edge; supports include one
incident leaf on the opposite side. There is no site to the left of 0. -/
def edgeOffers (u : Node) (edge : Nat) : List Offer :=
  if edge = 0 then [] else
    let k := u.ht - 4
    let left := atSite k (edge-1)
    let right := atSite k edge
    [⟨u,left,⟨left.lo,edge + width 0⟩⟩, ⟨u,right,⟨edge - width 0,right.hi⟩⟩]

def owned (u : Node) : List Offer :=
  match u.ht with
  | 0 => [leafOffer u.idx]
  | n+1 =>
    edgeOffers u u.lo ++ edgeOffers u (L n u.idx).hi ++ edgeOffers u u.hi

def owners (x : Nat) : List Node :=
  (List.range (level x + 1)).flatMap fun n =>
    (List.range (2^(level x - n))).map (Node.mk n)

def EligibleOffer (w : Window) (a : Offer) : Prop :=
  a.support.sub w ∧ a.support.contains a.dest ∧ Fits w a.dest a.owner

instance (w : Window) (a : Offer) : Decidable (EligibleOffer w a) := by
  unfold EligibleOffer Window.sub; infer_instance

def options (h : List Op) (x : Nat) : List Offer :=
  ((owners x).flatMap owned).filter (fun a => decide (EligibleOffer (inner h x) a))

theorem offer_spec {h : List Op} {x : Nat} {a : Offer} (m : a ∈ options h x) :
    a.owner ∈ owners x ∧ a ∈ owned a.owner ∧ EligibleOffer (inner h x) a := by
  obtain ⟨m₁,m₂⟩ := List.mem_filter.mp m
  obtain ⟨u,mu,au⟩ := List.mem_flatMap.mp m₁
  have same : a.owner = u := by
    rcases u with ⟨n,i⟩
    cases n with
    | zero => simp [owned,leafOffer,leaf] at au; rw [au]
    | succ n =>
      have aux (u : Node) (edge : Nat) (he : a ∈ edgeOffers u edge) : a.owner = u := by
        by_cases eq : edge = 0
        · simp [edgeOffers,eq] at he
        · simp [edgeOffers,eq] at he
          rcases he with rfl|rfl <;> rfl
      simp only [owned,List.mem_append] at au
      rcases au with (first|mid)|last
      · exact aux _ _ first
      · exact aux _ _ mid
      · exact aux _ _ last
  rw [same]
  exact ⟨mu,au,of_decide_eq_true m₂⟩

theorem normalize_offer {h : List Op} {x : Nat} {a : Offer} (m : a ∈ options h x) :
    normalize (inner h x) (a.dest,a.owner) = (a.dest,a.owner) := by
  exact if_pos (offer_spec m).2.2.2.2

theorem width_pos (n : Nat) : 0 < width n := Nat.lt_of_le_of_lt (Nat.zero_le _) (width_gt _)

theorem width_dvd {n m : Nat} (h : n ≤ m) : width n ∣ width m := by
  refine ⟨2^(m-n),?_⟩
  unfold width
  rw [Nat.mul_assoc (2*B) (2^n),← Nat.pow_add,Nat.add_sub_of_le h]

theorem node_aligned (v : Node) {n : Nat} (le : n ≤ v.ht) :
    width n ∣ v.lo ∧ width n ∣ v.hi :=
  ⟨Nat.dvd_mul_left_of_dvd (width_dvd le) _, Nat.dvd_mul_left_of_dvd (width_dvd le) _⟩

def Window.aligned (w : Window) : Prop := width 0 ∣ w.lo ∧ width 0 ∣ w.hi

theorem aligned_bisect (w : Window) (h : w.aligned) (xs : List Nat) (n i : Nat) :
    (w.bisect xs n i).aligned := by
  induction n generalizing i with
  | zero => exact h
  | succ n ih =>
    have cut := (node_aligned (L n i) (Nat.zero_le _)).2
    simp only [Window.bisect]
    split
    · exact ih _
    · split
      · exact ih _
      · split
        · exact ⟨h.1,cut⟩
        · exact ⟨cut,h.2⟩

theorem inner_aligned (h : List Op) (x : Nat) : (inner h x).aligned :=
  aligned_bisect _ ⟨(node_aligned (atSite 0 (low (firstJ h x))) (Nat.zero_le _)).2,
    (node_aligned (atSite 0 (high (firstJ h x))) (Nat.zero_le _)).1⟩ _ _ _

theorem named_leaf_inside {h : List Op} {x : Nat} (sel : Sparse h x)
    {a : Nat} (mem : a ∈ names h x) : (inner h x).contains (atSite 0 a) := by
  obtain ⟨⟨l,el⟩,⟨r,er⟩⟩ := inner_aligned h x
  have hit := (sel.in_window a mem).2
  have low : l * width 0 ≤ a := by rw [Nat.mul_comm,← el]; exact hit.1
  have high : a < r * width 0 := by rw [Nat.mul_comm,← er]; exact hit.2
  unfold Window.contains
  rw [el,er,Nat.mul_comm _ l,Nat.mul_comm _ r]
  exact ⟨Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le (width_pos 0)).mpr low),
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (width_pos 0)).mpr high))⟩

theorem named_leaf_option {h : List Op} {x : Nat} (sel : Sparse h x)
    {a : Nat} (mem : a ∈ names h x) :
    leafOffer (a / width 0) ∈ options h x := by
  let i := a / width 0
  have ax := (covered_start (sel.in_window a mem).1).2
  have fit : i < 2^(level x) := by
    apply (Nat.div_lt_iff_lt_mul (width_pos 0)).mpr
    rw [Nat.mul_comm, width, Nat.pow_zero,Nat.mul_one]
    exact Nat.lt_of_le_of_lt ax (level_spec x).1
  have incl : leaf i ∈ owners x := List.mem_flatMap.mpr
    ⟨0, List.mem_range.mpr (Nat.succ_pos _), List.mem_map.mpr ⟨i,List.mem_range.mpr fit,rfl⟩⟩
  have hit : (inner h x).contains (leaf i) := named_leaf_inside sel mem
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨leaf i,incl,?_⟩,decide_eq_true ?_⟩
  · simp [owned,leaf,i]
  · exact ⟨hit,⟨Nat.le_refl _,Nat.le_refl _⟩,hit,Nat.le_add_right _ _,Nat.le_add_right _ _,
      Nat.le_add_right _ _⟩

theorem options_nonempty {h : List Op} {x : Nat} (sel : Sparse h x) : options h x ≠ [] := by
  have pos : 0 < (names h x).length := by rw [sel.named]; decide
  obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp pos
  exact List.ne_nil_of_mem (named_leaf_option sel ha)

end Balance_Game.Balance
