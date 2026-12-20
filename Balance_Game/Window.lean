import Balance_Game.Allocation

/-!
§6 Step 2: extracting the first J starts, selecting a heavy half-window,
and performing finite dense search. Windows are represented as half-open
site intervals whose endpoints lie on block boundaries.
-/

namespace Balance_Game.Balance

open Letter Op

set_option exponentiation.threshold 1024

structure Window where
  lo : Nat
  hi : Nat
  deriving Repr

def Window.has (w : Window) (a : Nat) := w.lo ≤ a ∧ a < w.hi
instance (w : Window) (a : Nat) : Decidable (w.has a) := by unfold Window.has; infer_instance
def Window.inside (w : Window) (u : Node) := u.lo ≤ w.lo ∧ w.hi ≤ u.hi
def Window.contains (w : Window) (u : Node) := w.lo ≤ u.lo ∧ u.hi ≤ w.hi
instance (w : Window) (u : Node) : Decidable (w.contains u) := by unfold Window.contains; infer_instance
def Window.sub (w v : Window) := v.lo ≤ w.lo ∧ w.hi ≤ v.hi
def Window.items (w : Window) (xs : List Nat) := xs.filter (fun a => decide (w.has a))
def Window.num (w : Window) (xs : List Nat) := (w.items xs).length

def atSite (ht a : Nat) : Node := ⟨ht, a / width ht⟩

theorem here (k a) : (atSite k a).has a :=
  ((atSite k a).div_iff a).mpr rfl

theorem Window.item {w : Window} {xs : List Nat} {a : Nat} :
    a ∈ w.items xs ↔ a ∈ xs ∧ w.has a := by simp [items]

theorem Window.cap {xs : List Nat} (nd : xs.Nodup) (w : Window) :
    w.num xs ≤ w.hi - w.lo := by
  have b : (w.items xs).length ≤ (List.range' w.lo (w.hi-w.lo)).length := by
    apply count_le (List.filter_sublist.nodup nd)
    intro a ha
    obtain ⟨_,hl,hr⟩ := Window.item.mp ha
    rw [List.mem_range'_1]
    omega
  simpa [Window.num] using b

theorem settled_distinct {h : List Op} {s : Select} (prev : Settled s h) :
    (starts h).Nodup := by
  induction prev with
  | nil => simp [starts]
  | rel _ fresh ih => simp [starts, starts_iff, fresh, ih]
  | answer _ _ _ _ _ _ ih => exact ih

theorem settled_covers {h : List Op} {s : Select} (prev : Settled s h) (x : Nat) :
    (covers x h).Nodup := by
  induction prev with
  | nil => simp [covers]
  | @rel h a _ fresh ih =>
    have no : a ∉ covers x h := fun hb => fresh ((starts_iff h a).mp (covered_start hb).1)
    by_cases ax : a ≤ x <;> simp [covers, ax, no, ih]
  | @answer h y d _ _ _ _ _ _ ih =>
    by_cases dx : d ≤ x <;> simp [covers, dx, ih]

def firstJ (h : List Op) (x : Nat) : List Nat :=
  ((covers x h).mergeSort (fun a b => decide (a ≤ b))).take J

theorem firstJ_mem {h : List Op} {x a : Nat} (ha : a ∈ firstJ h x) : a ∈ covers x h :=
  List.mem_mergeSort.mp (List.mem_of_mem_take ha)

theorem firstJ_sorted (h : List Op) (x : Nat) : (firstJ h x).Pairwise (· ≤ ·) := by
  have p := List.sorted_mergeSort (le := fun (a b : Nat) => decide (a ≤ b))
    (by intro a b c; simp; omega) (by intro a b; simp; omega) (covers x h)
  exact (List.Pairwise.imp (fun e => of_decide_eq_true e) p).sublist (List.take_sublist ..)

theorem firstJ_length {h : List Op} {x : Nat} (high : J ≤ depth h x) :
    (firstJ h x).length = J := by
  simp [firstJ,Nat.min_eq_left (show J ≤ (covers x h).length from high)]

theorem firstJ_nodup {h : List Op} {s : Select} (prev : Settled s h) (x : Nat) :
    (firstJ h x).Nodup := by
  apply (List.take_sublist ..).nodup
  exact (List.mergeSort_perm _ _).symm.nodup (settled_covers prev x)

def front (xs : List Nat) := (xs.take (J-t)).take 2
def middle (xs : List Nat) := (xs.take (J-t)).drop 2
def back (xs : List Nat) := xs.drop (J-t)

theorem decompose (xs : List Nat) :
    front xs ++ middle xs ++ back xs = xs := by simp [front,middle,back]

def low (xs : List Nat) := (front xs).max?.getD 0
def high (xs : List Nat) := (back xs).min?.getD 0

def window (xs : List Nat) : Window := ⟨(atSite 0 (low xs)).hi,(atSite 0 (high xs)).lo⟩

theorem lengths {xs : List Nat} (len : xs.length = J) :
    (front xs).length = 2 ∧ (middle xs).length = J-t-2 ∧ (back xs).length = t := by
  simp only [front,middle,back,List.length_take,List.length_drop,len]
  decide

theorem low_spec {xs : List Nat} (len : xs.length = J) :
    low xs ∈ front xs ∧ ∀ a, a ∈ front xs → a ≤ low xs := by
  unfold low
  cases e : (front xs).max? with
  | none => have := (lengths len).1; simp [List.max?_eq_none_iff.mp e] at this
  | some a => exact List.max?_eq_some_iff.mp e

theorem high_spec {xs : List Nat} (len : xs.length = J) :
    high xs ∈ back xs ∧ ∀ a, a ∈ back xs → high xs ≤ a := by
  unfold high
  cases e : (back xs).min? with
  | none =>
    have h := (lengths len).2.2
    rw [List.min?_eq_none_iff.mp e,List.length_nil] at h
    exact False.elim ((by decide : 0 ≠ t) h)
  | some a => exact List.min?_eq_some_iff.mp e

theorem middle_sorted {xs : List Nat} (len : xs.length = J)
    (ord : xs.Pairwise (· ≤ ·)) :
    ∀ a, a ∈ middle xs → low xs ≤ a ∧ a ≤ high xs := by
  intro a ha
  have sorted : (front xs ++ middle xs ++ back xs).Pairwise (· ≤ ·) := by
    rw [decompose]; exact ord
  obtain ⟨left,_,all⟩ := List.pairwise_append.mp sorted
  exact ⟨(List.pairwise_append.mp left).2.2 _ (low_spec len).1 a ha,
    all a (List.mem_append_right _ ha) _ (high_spec len).1⟩

theorem front_in {xs : List Nat} {a : Nat} (h : a ∈ front xs) : a ∈ xs :=
  List.mem_of_mem_take (List.mem_of_mem_take h)

theorem back_in {xs : List Nat} {a : Nat} (h : a ∈ back xs) : a ∈ xs :=
  List.mem_of_mem_drop h

theorem middle_in {xs : List Nat} {a : Nat} (h : a ∈ middle xs) : a ∈ xs :=
  List.mem_of_mem_take (List.mem_of_mem_drop h)

theorem count_middle (u v : Node) (ys : List Nat)
    (bounds : ∀ a, a ∈ ys → u.lo ≤ a ∧ a < v.hi) :
    ys.length ≤ u.num ys + v.num ys + (Window.mk u.hi v.lo).num ys := by
  induction ys with
  | nil => simp
  | cons a ys ih =>
    obtain ⟨lo,hi⟩ := bounds a (by simp)
    have old := ih (fun b hb => bounds b (by simp [hb]))
    rw [Node.num_cons,Node.num_cons,List.length_cons]
    have upd : (Window.mk u.hi v.lo).num (a::ys) =
        (Window.mk u.hi v.lo).num ys +
        if (Window.mk u.hi v.lo).has a then 1 else 0 := by
      by_cases hit : (Window.mk u.hi v.lo).has a <;> simp [Window.num,Window.items,hit]
    rw [upd]
    have cover : u.has a ∨ v.has a ∨ (Window.mk u.hi v.lo).has a := by
      simp only [Node.has, Window.has]; omega
    clear upd
    by_cases hu : u.has a <;> by_cases hv : v.has a <;>
      by_cases hw : (Window.mk u.hi v.lo).has a <;> simp [hu,hv,hw] at cover ⊢ <;> omega

theorem count_window {xs : List Nat} (len : xs.length = J)
    (ord : xs.Pairwise (· ≤ ·)) (nd : xs.Nodup) :
    24 * B ≤ (window xs).num xs := by
  let u := atSite 0 (low xs)
  let v := atSite 0 (high xs)
  have nd' : (middle xs).Nodup :=
    (List.drop_sublist ..).nodup ((List.take_sublist ..).nodup nd)
  have ct := count_middle u v (middle xs) (by
    intro a ha
    obtain ⟨left,right⟩ := middle_sorted len ord a ha
    exact ⟨Nat.le_trans (here _ _).1 left, Nat.lt_of_le_of_lt right (here _ _).2⟩)
  have more : (Window.mk u.hi v.lo).num (middle xs) ≤ (window xs).num xs := by
    apply count_le (List.filter_sublist.nodup nd')
    intro a ha
    obtain ⟨m,hit⟩ := Window.item.mp ha
    exact Window.item.mpr ⟨middle_in m,hit⟩
  have lu : u.num (middle xs) ≤ 2*B := by simpa [u,atSite,width] using u.capacity nd'
  have lv : v.num (middle xs) ≤ 2*B := by simpa [v,atSite,width] using v.capacity nd'
  have size : 24 * B + 2*B + 2*B ≤ J-t-2 := by decide
  rw [(lengths len).2.1] at ct
  omega

theorem ends {x : Nat} {h : List Op} (depthX : J ≤ depth h x) :
    (window (firstJ h x)).hi ≤ x := by
  have mem := back_in (high_spec (firstJ_length depthX)).1
  exact Nat.le_trans (here 0 _).1 (covered_start (firstJ_mem mem)).2

theorem interior_of_window {v : Node} {h : List Op} {s : Select} {x : Nat}
    (prev : Settled s h) (depthX : J ≤ depth h x)
    (contained : (window (firstJ h x)).contains v) : Interior v h x := by
  have len := firstJ_length depthX
  refine ⟨⟨_, firstJ_mem (front_in (low_spec len).1), Nat.lt_of_lt_of_le (here 0 _).2 contained.1⟩, ?_⟩
  rw [← (lengths len).2.2]
  apply count_le ((List.drop_sublist ..).nodup (firstJ_nodup prev x))
  intro b hb
  have le := Nat.le_trans contained.2
    (Nat.le_trans (here 0 _).1 ((high_spec len).2 b hb))
  exact List.mem_filter.mpr ⟨firstJ_mem (back_in hb),decide_eq_true le⟩

/-! ### Least containing ancestor and a heavy intersection -/

def Window.bisect (w : Window) (xs : List Nat) : Nat → Nat → Window
  | 0, _ => w
  | n+1, i =>
    let cut := (L n i).hi
    if w.hi ≤ cut then w.bisect xs n (2*i)
    else if cut ≤ w.lo then w.bisect xs n (2*i+1)
    else
      let a := Window.mk w.lo cut
      let b := Window.mk cut w.hi
      if b.num xs ≤ a.num xs then a else b

theorem split_window {w : Window} {c : Nat} (lc : w.lo ≤ c) (cr : c ≤ w.hi)
    (xs : List Nat) :
    w.num xs = (Window.mk w.lo c).num xs + (Window.mk c w.hi).num xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have upd (v : Window) :
        v.num (a::xs) = v.num xs + if v.has a then 1 else 0 := by
      by_cases hit : v.has a <;> simp [Window.num,Window.items,hit]
    rw [upd,upd,upd]
    split <;> split <;> split <;> simp only [Window.has] at * <;> omega

def Enclosed (w : Window) :=
  ∃ u : Node, w.inside u ∧ width u.ht ≤ 2*(w.hi-w.lo)

theorem edge_enclosed {n i : Nat} {w : Window} (inside : w.inside ⟨n,i⟩)
    (touch : w.lo = (Node.mk n i).lo ∨ w.hi = (Node.mk n i).hi)
    (big : 2*B ≤ w.hi - w.lo) : Enclosed w := by
  induction n generalizing i with
  | zero => exact ⟨⟨0,i⟩, inside, by simp [width]; omega⟩
  | succ n ih =>
    obtain ⟨l,mid,r⟩ := split_geometry n i
    have pl := (L n i).pos
    have pr := (R n i).pos
    obtain ⟨wl,wr⟩ := inside
    by_cases a : w.hi ≤ (L n i).hi
    · exact ih (i := 2*i) ⟨show (L n i).lo ≤ w.lo by omega,a⟩
        (Or.inl (show w.lo = (L n i).lo by omega))
    by_cases b : (R n i).lo ≤ w.lo
    · exact ih (i := 2*i+1) ⟨b,show w.hi ≤ (R n i).hi by omega⟩
        (Or.inr (show w.hi = (R n i).hi by omega))
    have ls : (L n i).hi = (L n i).lo + width n := (L n i).span
    have rs : (R n i).hi = (R n i).lo + width n := (R n i).span
    refine ⟨⟨n+1,i⟩,⟨wl,wr⟩,?_⟩
    change width (n+1) ≤ _
    rw [width, Nat.pow_succ, ← Nat.mul_assoc]
    change width n * 2 ≤ _
    omega

structure Heavy (xs : List Nat) (w v : Window) : Prop where
  sub : v.sub w
  many : 12*B ≤ v.num xs
  tight : Enclosed v

theorem bisect_ok {n i : Nat} {xs : List Nat} {w : Window} (nd : xs.Nodup)
    (many : 24*B ≤ w.num xs) (inside : w.inside ⟨n,i⟩) :
    Heavy xs w (w.bisect xs n i) := by
  have need : 2*B < w.hi - w.lo := Nat.lt_of_lt_of_le (by decide : 2*B < 24*B)
    (Nat.le_trans many (Window.cap nd w))
  induction n generalizing i with
  | zero =>
    obtain ⟨wl,wr⟩ := inside
    have len : (Node.mk 0 i).hi = (Node.mk 0 i).lo + 2*B := by
      rw [Node.span]; simp [width]
    omega
  | succ n ih =>
    obtain ⟨l,mid,r⟩ := split_geometry n i
    obtain ⟨wl,wr⟩ := inside
    simp only [Window.bisect]
    split
    next a => exact ih (i := 2*i) ⟨show (L n i).lo ≤ w.lo by omega,a⟩
    next a =>
      split
      next b =>
        exact ih (i := 2*i+1) ⟨show (R n i).lo ≤ w.lo by omega,show w.hi ≤ (R n i).hi by omega⟩
      next b =>
        have eq := split_window (w := w) (c := (L n i).hi) (by omega) (by omega) xs
        have lower : 2*B ≤ 12*B := by decide
        split
        next le =>
          have count : 12*B ≤ (Window.mk w.lo (L n i).hi).num xs := by omega
          refine ⟨⟨Nat.le_refl _,Nat.le_of_lt (Nat.lt_of_not_ge a)⟩,count,?_⟩
          exact edge_enclosed (i := 2*i) (n := n)
            ⟨show (L n i).lo ≤ w.lo by omega,Nat.le_refl _⟩ (.inr rfl)
            (Nat.le_trans lower (Nat.le_trans count (Window.cap nd _)))
        next gt =>
          have count : 12*B ≤ (Window.mk (L n i).hi w.hi).num xs := by omega
          refine ⟨⟨Nat.le_of_lt (Nat.lt_of_not_ge b),Nat.le_refl _⟩,count,?_⟩
          exact edge_enclosed (i := 2*i+1) (n := n)
            ⟨Nat.le_of_eq mid.symm, show w.hi ≤ (R n i).hi by omega⟩ (.inl mid)
            (Nat.le_trans lower (Nat.le_trans count (Window.cap nd _)))

def inner (h : List Op) (x : Nat) :=
  (window (firstJ h x)).bisect (firstJ h x) (level x) 0

theorem inner_ok {s : Select} {h : List Op} {x : Nat}
    (prev : Settled s h) (depthX : J ≤ depth h x) :
    Heavy (firstJ h x) (window (firstJ h x)) (inner h x) := by
  have nd := firstJ_nodup prev x
  apply bisect_ok nd (count_window (firstJ_length depthX) (firstJ_sorted h x) nd)
  refine ⟨by simp [Node.lo],?_⟩
  simp [Node.hi]
  exact Nat.le_trans (ends depthX) (Nat.le_of_lt (level_spec x).1)

theorem within_window {v : Node} {w z : Window} (sub : w.sub z) (inW : w.contains v) :
    z.contains v := ⟨Nat.le_trans sub.1 inW.1,Nat.le_trans inW.2 sub.2⟩

theorem inner_height {s : Select} {h : List Op} {x m : Nat} {v : Node}
    (prev : Settled s h) (depthX : J ≤ depth h x) (fit : x < width m)
    (inW : (inner h x).contains v) : v.ht ≤ m := by
  have below := Nat.le_trans (within_window (inner_ok prev depthX).sub inW).2 (ends depthX)
  have big : width v.ht ≤ v.hi := by rw [Node.span]; omega
  by_cases ht : v.ht ≤ m
  · exact ht
  · have smaller : width m ≤ width v.ht := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide : 0 < 2) (Nat.le_of_not_ge ht))
    omega

/-- In ascending height then site order, enumerating nodes that contain
at least one of the first J starts. Repetitions do not affect find?. -/
def nodes (h : List Op) (x : Nat) : List Node :=
  (List.range (level x + 1)).flatMap fun n => (firstJ h x).map (atSite n)

def dense? (h : List Op) (x : Nat) : Option Node :=
  (nodes h x).find? (fun u => decide ((inner h x).contains u ∧ t ≤ u.num (firstJ h x)))

theorem dense_found {h : List Op} {s : Select} {x : Nat} {v : Node}
    (prev : Settled s h) (e : dense? h x = some v) :
    (inner h x).contains v ∧ t ≤ v.num (covers x h) := by
  unfold dense? at e
  have pf := List.find?_some e
  have hit : (inner h x).contains v ∧ t ≤ v.num (firstJ h x) :=
    of_decide_eq_true pf
  exact ⟨hit.1,Nat.le_trans hit.2 (Node.num_le (firstJ_nodup prev x)
    (fun _ mem incl => ⟨firstJ_mem mem,incl⟩))⟩

theorem no_dense {h : List Op} {s : Select} {x : Nat} (prev : Settled s h)
    (depthX : J ≤ depth h x) (noneFound : dense? h x = none) (v : Node)
    (inside : (inner h x).contains v) : v.num (firstJ h x) < t := by
  apply Nat.lt_of_not_ge
  intro many
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < t) many
  unfold Node.num at pos
  obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp pos
  obtain ⟨m,hit⟩ := List.mem_filter.mp ha
  have av : v.has a := of_decide_eq_true hit
  have listed : v ∈ nodes h x := List.mem_flatMap.mpr
    ⟨v.ht,List.mem_range.mpr (Nat.lt_succ_of_le
      (inner_height prev depthX (level_spec x).1 inside)),
      List.mem_map.mpr ⟨a,m,Node.unique (here _ _) av rfl⟩⟩
  exact List.find?_eq_none.mp noneFound v listed (decide_eq_true ⟨inside,many⟩)

def names (h : List Op) (x : Nat) : List Nat :=
  (((inner h x).items (firstJ h x)).drop (8*B)).take B

/-- These are exactly the sparse hypotheses needed by the variation
argument, with a stronger density guarantee than 9B. -/
structure Sparse (h : List Op) (x : Nat) : Prop where
  interior : (inner h x).sub (window (firstJ h x))
  tight : Enclosed (inner h x)
  many : 12*B ≤ (inner h x).num (firstJ h x)
  thin : ∀ v, (inner h x).contains v → v.num (firstJ h x) < t
  named : (names h x).length = B
  distinct : (names h x).Nodup
  in_window : ∀ a, a ∈ names h x → a ∈ covers x h ∧ (inner h x).has a

theorem sparse_condition {h : List Op} {s : Select} {x : Nat} (prev : Settled s h)
    (depthX : J ≤ depth h x) (noneFound : dense? h x = none) : Sparse h x := by
  obtain ⟨sub,many,encl⟩ := inner_ok prev depthX
  refine ⟨sub,encl,many,no_dense prev depthX noneFound,?_,?_,?_⟩
  · unfold names
    rw [List.length_take, List.length_drop]
    unfold Window.num at many
    omega
  · exact (List.take_sublist ..).nodup ((List.drop_sublist ..).nodup
      (List.filter_sublist.nodup (firstJ_nodup prev x)))
  · intro a ha
    obtain ⟨m,aw⟩ := Window.item.mp (List.mem_of_mem_drop (List.mem_of_mem_take ha))
    exact ⟨firstJ_mem m,aw⟩

/-! ### Supplying a sparse route

Proposals are pairs (destination, owner). Only sparse requests consult
the proposal function. Validate the geometric requirements for §6; a
malformed proposal is replaced by a leaf within the window. There is no
assumption that a fallback policy satisfies the analytical funding bound.
-/

abbrev Route := List Op → Nat → Node × Node

def Fits (w : Window) (v u : Node) : Prop :=
  w.contains v ∧ u.ht ≤ v.ht + 4 ∧ u.lo ≤ v.lo + width u.ht ∧ v.hi ≤ u.hi + width u.ht

instance (w : Window) (v u : Node) : Decidable (Fits w v u) := by
  unfold Fits; infer_instance

def normalize (w : Window) (p : Node × Node) : Node × Node :=
  if Fits w p.1 p.2 then p
  else
    let v := atSite 0 (w.lo + 2*B)
    (v,v)

theorem normalize_ok {xs : List Nat} {w : Window} (nd : xs.Nodup)
    (many : 12*B ≤ w.num xs) (p : Node × Node) :
    Fits w (normalize w p).1 (normalize w p).2 := by
  unfold normalize
  split
  next ok => exact ok
  next =>
    let v := atSite 0 (w.lo + 2*B)
    have size := Nat.le_trans many (Window.cap nd w)
    have hv : v.has (w.lo + 2*B) := here _ _
    have len : v.hi = v.lo + 2*B := by rw [Node.span]; simp [width,v,atSite]
    obtain ⟨l,r⟩ := hv
    change Fits w v v
    exact ⟨⟨by omega, by omega⟩,by omega,by omega,by omega⟩

def choose (p : Route) : Select := fun h x =>
  match dense? h x with
  | some v => (v,false)
  | none => ((normalize (inner h x) (p h x)).1,true)

def owner (p : Route) : Owner := fun h x => (normalize (inner h x) (p h x)).2

theorem choose_geometric (p : Route) : Geometric (choose p) (owner p) := by
  intro m h prev fit x loc depthX
  obtain ⟨sub,many,_⟩ := inner_ok prev depthX
  cases e : dense? h x with
  | some v =>
    obtain ⟨inside,count⟩ := dense_found prev e
    refine ⟨?_,?_,?_,?_⟩
    · simpa [choose,e] using interior_of_window prev depthX (within_window sub inside)
    · simpa [choose,e] using inner_height prev depthX loc inside
    · simp [choose,e,count]
    · simp [choose,e]
  | none =>
    obtain ⟨inside,sz,l,r⟩ := normalize_ok (firstJ_nodup prev x) many (p h x)
    have ht := inner_height prev depthX loc inside
    refine ⟨?_,?_,?_,?_⟩
    · simpa [choose,e] using interior_of_window prev depthX (within_window sub inside)
    · simpa [choose,e] using ht
    · simp [choose,e]
    · simp only [choose,owner,e]
      exact fun _ => ⟨ht,sz,l,r⟩

def SparseFunded (p : Route) :=
  ∀ h, Settled (choose p) h → ∀ x, J ≤ depth h x → Sparse h x →
    Funded (choose p) (owner p) h x

theorem all_funded {p : Route} (fund : SparseFunded p) (h : List Op)
    (prev : Settled (choose p) h) :
    ∀ x, J ≤ depth h x → Funded (choose p) (owner p) h x := by
  have prior : ∀ v : Node, uses (choose p) (owner p) h v * (2^24 * (v.ht+1)^2) ≤ 4*B*2^v.ht := by
    induction prev with
    | nil => intro v; simp [uses]
    | rel prev _ ih => exact ih
    | @answer h x d prev high _ _ _ _ ih =>
      cases e : dense? h x with
      | none => exact fund h prev x high (sparse_condition prev high e)
      | some v => intro u; simpa [uses,choose,e] using ih u
  intro x high
  cases e : dense? h x with
  | none => exact fund h prev x high (sparse_condition prev high e)
  | some v => intro u; simpa [uses,choose,e] using prior u

theorem balance_of_sparse (p : Route) (fund : SparseFunded p) :
    Wins J (strategy J (allocate (choose p))) :=
  balance_of_funding (choose_geometric p) (all_funded fund)

#print axioms balance_of_sparse

end Balance_Game.Balance
