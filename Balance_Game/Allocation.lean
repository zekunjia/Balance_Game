import Balance_Game.Balance

/-!
Finite board replay and the placement argument for §6. Nodes are indexed by
height and position; their *site* intervals are half open. The auxiliary
account for active releases at the last site permits a one-step induction on
discrepancy, rather than induction back to the last payment.
-/

namespace Balance_Game.Balance

open Letter Op

set_option exponentiation.threshold 1024

def B : Nat := 2^300
def t : Nat := 4 * B
def width (n : Nat) := (2 * B) * 2^n

theorem width_gt (n : Nat) : n < width n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have e : width (n+1) = width n * 2 := by simp [width, Nat.pow_succ, Nat.mul_assoc]
    rw [e]
    omega

def extent : List Op → Nat
  | [] => 0
  | release a :: h => max (extent h) a
  | pay x d :: h => max (max (extent h) x) d

def boards (r : Nat) := (List.range (r+1)).filter (fun n => decide (r < width n))
def level (r : Nat) : Nat := (boards r).min?.getD r

theorem level_spec (r : Nat) : r < width (level r) ∧ ∀ n, r < width n → level r ≤ n := by
  have iff (m : Nat) : m ∈ boards r ↔ m ≤ r ∧ r < width m := by
    simp [boards, Nat.lt_succ_iff]
  have mem := (iff r).mpr ⟨Nat.le_refl _, width_gt r⟩
  unfold level
  cases e : (boards r).min? with
  | none => simp [List.min?_eq_none_iff.mp e] at mem
  | some v =>
    obtain ⟨hv,least⟩ := List.min?_eq_some_iff.mp e
    obtain ⟨vr, fit⟩ := (iff v).mp hv
    refine ⟨fit, ?_⟩
    intro n hn
    change v ≤ n
    by_cases nr : n ≤ r
    · exact least n ((iff n).mpr ⟨nr,hn⟩)
    · omega

def AllocatorOn (m : Nat) (f : Alloc) : Prop :=
  ∀ h, AllocPlay J f h → extent h < width m →
    ∀ x, x < width m → J ≤ depth h x →
    Legal (erase h) (some (f h x)) ∧ f h x ≤ x ∧
      ∃ b, b ∈ covers x h ∧ b ≤ f h x

def Coherent (F : Nat → Alloc) : Prop :=
  ∀ m n, m ≤ n → ∀ h, AllocPlay J (F m) h → extent h < width m →
    ∀ x, x < width m → J ≤ depth h x → F m h x = F n h x

/-- On each request the finite rule is selected from the history alone. -/
def replayAlloc (F : Nat → Alloc) : Alloc :=
  fun h x => F (level (max (extent h) x)) h x

theorem replay_on_board {F : Nat → Alloc} (agree : Coherent F)
    {h : List Op} (play : AllocPlay J (replayAlloc F) h)
    {m : Nat} (fits : extent h < width m) : AllocPlay J (F m) h := by
  induction play generalizing m with
  | empty => exact .empty
  | rel prev fresh ih =>
    exact .rel (ih (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) fits)) fresh
  | @spend h x prev high ih =>
    let r := max (extent h) x
    have rm : r < width m := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) fits
    have hl := (level_spec r).1
    have old := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hl
    have loc := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hl
    have eq : replayAlloc F h x = F m h x :=
      agree _ m ((level_spec r).2 m rm) h (ih old) old x loc high
    rw [eq]
    exact .spend (ih (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) rm)) high

theorem infinite_of_finite {F : Nat → Alloc} (agree : Coherent F)
    (finite : ∀ m, AllocatorOn m (F m)) : AllocatorOK J (replayAlloc F) := by
  intro h play x high
  have fit := (level_spec (max (extent h) x)).1
  have old := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) fit
  exact finite _ h (replay_on_board agree play old) old x
    (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) fit) high

theorem balance_of_finite {F : Nat → Alloc} (agree : Coherent F)
    (finite : ∀ m, AllocatorOn m (F m)) :
    Wins J (strategy J (replayAlloc F)) :=
  balance_of_allocator _ (infinite_of_finite agree finite)

/-! ### Physical tree and site counts -/

structure Node where
  ht : Nat
  idx : Nat
  deriving DecidableEq, Repr

def Node.lo (v : Node) := v.idx * width v.ht
def Node.hi (v : Node) := (v.idx + 1) * width v.ht
def Node.has (v : Node) (a : Nat) := v.lo ≤ a ∧ a < v.hi
instance (v : Node) (a : Nat) : Decidable (v.has a) := by unfold Node.has; infer_instance
def Node.within (v u : Node) := u.lo ≤ v.lo ∧ v.hi ≤ u.hi
def Node.num (v : Node) (xs : List Nat) := (xs.filter fun b => decide (v.has b)).length
def far (v : Node) (xs : List Nat) := xs.filter fun b => decide (v.hi ≤ b)

def Interior (v : Node) (h : List Op) (x : Nat) : Prop :=
  (∃ b, b ∈ covers x h ∧ b < v.lo) ∧ t ≤ (far v (covers x h)).length

theorem Node.span (v : Node) : v.hi = v.lo + width v.ht := by
  simp [hi, lo, Nat.succ_mul]

theorem Node.pos (v : Node) : v.lo < v.hi := by
  have := width_gt v.ht
  rw [span]; omega

theorem Node.enlarge {u v : Node} {a : Nat} (av : v.has a) (vu : v.within u) : u.has a :=
  ⟨Nat.le_trans vu.1 av.1, Nat.lt_of_lt_of_le av.2 vu.2⟩

theorem Node.div_iff (v : Node) (a : Nat) :
    v.has a ↔ a / width v.ht = v.idx := by
  have pos : 0 < width v.ht := Nat.lt_of_le_of_lt (Nat.zero_le _) (width_gt _)
  rw [Node.has, Node.lo, Node.hi, ← Nat.le_div_iff_mul_le pos, ← Nat.div_lt_iff_lt_mul pos]
  omega

theorem Node.ancestor {u v : Node} (vu : v.ht ≤ u.ht) {a : Nat}
    (av : v.has a) (au : u.has a) : v.within u := by
  have fac : width u.ht = width v.ht * 2^(u.ht - v.ht) := by
    rw [width, width, Nat.mul_assoc (2*B) (2^v.ht), ← Nat.pow_add, Nat.add_sub_of_le vu]
  have move (z : Nat) (zv : v.has z) : u.has z := by
    rw [Node.div_iff, fac, ← Nat.div_div_eq_div_mul, (v.div_iff _).mp zv]
    rw [Node.div_iff, fac, ← Nat.div_div_eq_div_mul, (v.div_iff _).mp av] at au
    exact au
  have left := (move v.lo ⟨Nat.le_refl _, v.pos⟩).1
  have pos := v.pos
  have right := (move (v.hi - 1) ⟨by omega, by omega⟩).2
  exact ⟨left, by omega⟩

def L (n i : Nat) : Node := ⟨n, 2*i⟩
def R (n i : Nat) : Node := ⟨n, 2*i + 1⟩

theorem split_geometry (n i : Nat) :
    (Node.mk (n+1) i).lo = (L n i).lo ∧ (L n i).hi = (R n i).lo ∧
    (Node.mk (n+1) i).hi = (R n i).hi := by
  have e : width (n+1) = 2 * width n := by simp [width, Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]
  simp only [L, R, Node.lo, Node.hi, e, ← Nat.mul_assoc]
  rw [Nat.mul_comm i 2, show (i + 1)*2 = 2*i + 1 + 1 by omega]
  exact ⟨rfl,trivial,rfl⟩

theorem split_has (n i a : Nat) :
    (Node.mk (n+1) i).has a ↔ (L n i).has a ∨ (R n i).has a := by
  obtain ⟨l,mid,r⟩ := split_geometry n i
  have pl := (L n i).pos
  have pr := (R n i).pos
  unfold Node.has
  omega

theorem split_num (n i : Nat) (xs : List Nat) :
    (Node.mk (n+1) i).num xs = (L n i).num xs + (R n i).num xs := by
  induction xs with
  | nil => simp [Node.num]
  | cons a xs ih =>
    have dis : (L n i).has a → ¬ (R n i).has a := by
      have mid := (split_geometry n i).2.1
      unfold Node.has; omega
    unfold Node.num at *
    by_cases hl : (L n i).has a <;> by_cases hr : (R n i).has a <;>
      simp [split_has, hl, hr] at * <;> omega

theorem count_le {xs ys : List Nat} (nd : xs.Nodup)
    (sub : ∀ a, a ∈ xs → a ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons z xs ih =>
    obtain ⟨left,right,rfl⟩ := List.append_of_mem (sub z (by simp))
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    have bound := ih (ys := left ++ right) nd' (by
      intro a ha
      have h := sub a (by simp [ha])
      have ne : a ≠ z := by intro e; rw [e] at ha; exact fresh ha
      simpa [ne] using h)
    simp at bound ⊢; omega

theorem Node.num_cons (u : Node) (z : Nat) (xs : List Nat) :
    u.num (z::xs) = u.num xs + if u.has z then 1 else 0 := by
  by_cases h : u.has z <;> simp [num, h]

theorem Node.num_le {xs ys : List Nat} {u v : Node} (nd : xs.Nodup)
    (sub : ∀ a, a ∈ xs → u.has a → a ∈ ys ∧ v.has a) : u.num xs ≤ v.num ys := by
  unfold num
  apply count_le (List.filter_sublist.nodup nd)
  intro a ha
  simp at ha ⊢
  exact sub a ha.1 ha.2

theorem Node.capacity {xs : List Nat} (u : Node) (nd : xs.Nodup) :
    u.num xs ≤ width u.ht := by
  have s : u.num xs ≤ (List.range' u.lo (width u.ht)).length := by
    apply count_le (List.filter_sublist.nodup nd)
    intro a ha
    have h := (List.mem_filter.mp ha).2
    simp [Node.has, Node.span] at h
    simpa using h
  simpa using s

def spent : List Op → List Nat
  | [] => []
  | release _ :: h => spent h
  | pay _ d :: h => d :: spent h

def dead (h : List Op) := (starts h).filter fun b => decide (b ∉ covers b h)

theorem spent_iff (h : List Op) (a : Nat) : a ∈ spent h ↔ (D,a) ∈ erase h := by
  induction h with
  | nil => simp [spent, erase]
  | cons op h ih => cases op <;> simp [spent, erase, ih]

theorem starts_iff (h : List Op) (a : Nat) : a ∈ starts h ↔ (A,a) ∈ erase h := by
  induction h with
  | nil => simp [starts, erase]
  | cons op h ih => cases op <;> simp [starts, erase, ih]

theorem starts_nodup {h : List Op} {f : Alloc} (play : AllocPlay J f h) :
    (starts h).Nodup := by
  induction play with
  | empty => simp [starts]
  | rel _ fresh ih => simp [starts, starts_iff, fresh, ih]
  | spend _ _ ih => exact ih

theorem covers_nodup {h : List Op} {f : Alloc} (play : AllocPlay J f h) (x : Nat) :
    (covers x h).Nodup := by
  induction play with
  | empty => simp [covers]
  | @rel h a _ fresh ih =>
    have out : a ∉ covers x h := fun hit => fresh ((starts_iff h a).mp (covered_start hit).1)
    by_cases ha : a ≤ x <;> simp [covers, ha, out, ih]
  | @spend h y _ _ ih =>
    by_cases hd : f h y ≤ x <;> simp [covers, hd, ih]

theorem dead_iff {h : List Op} {a : Nat} :
    a ∈ dead h ↔ a ∈ starts h ∧ a ∉ covers a h := by simp [dead]

theorem dead_nodup {h : List Op} {f : Alloc} (play : AllocPlay J f h) :
    (dead h).Nodup := List.filter_sublist.nodup (starts_nodup play)

theorem dead_pay {h : List Op} {x d b : Nat} (mem : b ∈ dead h) :
    b ∈ dead (pay x d :: h) := by
  obtain ⟨s,hb⟩ := dead_iff.mp mem
  by_cases db : d ≤ b <;> simp [dead_iff, starts, covers, db, s, hb]

theorem dead_rel {h : List Op} {a b : Nat} (fresh : (A,a) ∉ erase h) (mem : b ∈ dead h) :
    b ∈ dead (release a :: h) := by
  obtain ⟨s,hb⟩ := dead_iff.mp mem
  have ne : b ≠ a := fun eq => fresh (by rw [← eq, ← starts_iff]; exact s)
  by_cases ab : a ≤ b <;> simp [dead_iff, starts, covers, ab, ne, s, hb]

theorem dead_growth {h : List Op} {f : Alloc} (play : AllocPlay J f h)
    (u : Node) (x d : Nat) : u.num (dead h) ≤ u.num (dead (pay x d :: h)) :=
  Node.num_le (dead_nodup play) (fun _ mem hy => ⟨dead_pay mem,hy⟩)

/-- Starts strictly to the right of the destination are new permanent losses
in every ancestor extending beyond the cut. We count them disjointly. -/
theorem dead_jump {h : List Op} {f : Alloc} (play : AllocPlay J f h)
    {u v : Node} {x d : Nat} (vd : v.has d) (ud : u.has d) (large : x < u.hi)
    (fund : t ≤ (far v (covers x h)).length) :
    u.num (dead h) + t ≤ u.num (dead (pay x d :: h)) := by
  let old := (dead h).filter (fun b => decide (u.has b))
  let new := far v (covers x h)
  have info (b) (mb : b ∈ new) : b ∈ covers x h ∧ v.hi ≤ b := by
    simpa [new, far] using mb
  have nd : (old ++ new).Nodup := by
    refine List.nodup_append.mpr ⟨List.filter_sublist.nodup (dead_nodup play),
      List.filter_sublist.nodup (covers_nodup play x), ?_⟩
    intro b mb c mc eq
    subst c
    have cover := (info b mc).1
    have absent := (dead_iff.mp (List.mem_filter.mp mb).1).2
    exact absent (covered_between cover (Nat.le_refl _) (covered_start cover).2)
  have bound : (old ++ new).length ≤ u.num (dead (pay x d :: h)) := by
    apply count_le nd
    intro b mb
    rcases List.mem_append.mp mb with m | m
    · obtain ⟨mem,inside⟩ := List.mem_filter.mp m
      exact List.mem_filter.mpr ⟨dead_pay mem,inside⟩
    · obtain ⟨cover,right⟩ := info b m
      obtain ⟨start,bx⟩ := covered_start cover
      have db := Nat.le_trans (Nat.le_of_lt vd.2) right
      have lost : b ∈ dead (pay x d :: h) := by simp [dead_iff, starts, covers, db, start]
      exact List.mem_filter.mpr ⟨lost, decide_eq_true
        (show u.has b from ⟨Nat.le_trans ud.1 db,Nat.lt_of_le_of_lt bx large⟩)⟩
  rw [List.length_append] at bound
  exact Nat.le_trans (Nat.add_le_add_left fund _) bound

/-- The extra reserve in the strengthened invariant counts active intervals
at the last site of a node. -/
def active (u : Node) (h : List Op) := u.num (covers (u.hi-1) h)

theorem active_dense {h : List Op} {f : Alloc} (play : AllocPlay J f h)
    {u v : Node} {x : Nat} (vu : v.within u) (right : u.hi - 1 ≤ x)
    (many : t ≤ v.num (covers x h)) : t ≤ active u h := by
  apply Nat.le_trans many
  apply Node.num_le (covers_nodup play x)
  intro b mem bv
  have bu := Node.enlarge bv vu
  have by' : b ≤ u.hi - 1 := Nat.le_sub_one_of_lt bu.2
  exact ⟨covered_between mem by' right, bu⟩

theorem active_pay {u : Node} {h : List Op} {d x : Nat} (ud : u.has d) :
    active u (pay x d :: h) = 0 := by
  have hd := Nat.le_sub_one_of_lt ud.2
  simp [active, covers, hd, Node.num]

theorem active_weak (u : Node) (h : List Op) (x d : Nat) :
    active u (pay x d :: h) ≤ active u h := by
  by_cases hit : d ≤ u.hi - 1
  · simp [active, covers, hit, Node.num]
  · simp [active, covers, hit]

theorem active_rel (u : Node) (h : List Op) (a : Nat) :
    active u (release a :: h) = active u h + if u.has a then 1 else 0 := by
  by_cases hit : a ≤ u.hi - 1
  · simp [active, covers, hit, Node.num_cons]
  · have out : ¬u.has a := fun e => hit (Nat.le_sub_one_of_lt e.2)
    simp [active, covers, hit, out]

/-! ### Fractional service, represented exactly in units of 1/(t·2^m). -/

abbrev Select := List Op → Nat → Node × Bool

def weight (m : Nat) := 2^m
def unit (m : Nat) := t * weight m

def leaf (i : Nat) : Node := ⟨0,i⟩
def increment (m : Nat) (choice : Node × Bool) (i : Nat) : Nat :=
  if choice.2 && decide (choice.1.has (leaf i).lo) then
    t * 2^(m - choice.1.ht) else 0

def mass (m : Nat) (s : Select) : List Op → Nat → Nat
  | [], _ => 0
  | release _ :: h, i => mass m s h i
  | pay x _ :: h, i => mass m s h i + increment m (s h x) i

def sumTree (w : Nat → Nat) : Nat → Nat → Nat
  | 0, i => w i
  | n+1, i => sumTree w n (2*i) + sumTree w n (2*i + 1)

def Node.total (u : Node) (w : Nat → Nat) := sumTree w u.ht u.idx

theorem split_total (n i : Nat) (w : Nat → Nat) :
    (Node.mk (n+1) i).total w = (L n i).total w + (R n i).total w := rfl

theorem total_add (u : Node) (w z : Nat → Nat) :
    u.total (fun i => w i + z i) = u.total w + u.total z := by
  rcases u with ⟨n,i⟩
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [Node.total, sumTree] at *
    rw [ih, ih]
    omega

theorem halves (n i : Nat) :
    (L n i).within ⟨n+1,i⟩ ∧ (R n i).within ⟨n+1,i⟩ := by
  obtain ⟨l,mid,r⟩ := split_geometry n i
  have pl := (L n i).pos
  have pr := (R n i).pos
  unfold Node.within
  omega

theorem Node.trans {u v w : Node} (uv : u.within v) (vw : v.within w) : u.within w :=
  ⟨Nat.le_trans vw.1 uv.1, Nat.le_trans uv.2 vw.2⟩

theorem Node.at_lo (u : Node) : u.has u.lo := ⟨Nat.le_refl _, u.pos⟩

theorem Node.unique {u v : Node} {d : Nat} (du : u.has d) (dv : v.has d)
    (ht : u.ht = v.ht) : u = v := by
  have same := (u.div_iff d).mp du
  rw [ht, (v.div_iff d).mp dv] at same
  cases u; cases v
  simp at ht same ⊢
  exact ⟨ht, same.symm⟩

theorem total_constant (u : Node) (w : Nat → Nat) (c : Nat)
    (eq : ∀ i, u.has (leaf i).lo → w i = c) : u.total w = c * 2^u.ht := by
  rcases u with ⟨n,i⟩
  induction n generalizing i with
  | zero => simpa [Node.total, sumTree] using eq i (leaf i).at_lo
  | succ n ih =>
    rw [split_total, L, R, ih _ (fun j hj => eq j (Node.enlarge hj (halves n i).1)),
      ih _ (fun j hj => eq j (Node.enlarge hj (halves n i).2))]
    simp [Nat.pow_succ, Nat.mul_two, Nat.mul_add]

theorem ancestor_total {u v : Node} (vu : v.within u) (lt : v.ht ≤ u.ht) (w : Nat → Nat) :
    v.total w ≤ u.total w := by
  rcases u with ⟨n,i⟩
  induction n generalizing i with
  | zero =>
    have eq := Node.unique v.at_lo (Node.enlarge v.at_lo vu) (Nat.eq_zero_of_le_zero lt)
    rw [eq]; exact Nat.le_refl _
  | succ n ih =>
    have mem := Node.enlarge v.at_lo vu
    by_cases same : v.ht = n+1
    · rw [Node.unique v.at_lo mem same]; exact Nat.le_refl _
    · have low : v.ht ≤ n := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne lt same)
      rw [split_total]
      rcases (split_has n i _).mp mem with l | r
      · exact Nat.le_trans (ih (2*i) (Node.ancestor low v.at_lo l) low) (Nat.le_add_right _ _)
      · exact Nat.le_trans (ih (2*i+1) (Node.ancestor low v.at_lo r) low) (Nat.le_add_left _ _)

theorem distribution {m : Nat} {u v : Node} (low : v.ht ≤ m) (vu : v.within u)
    (lt : v.ht ≤ u.ht) : unit m ≤ u.total (increment m (v,true)) := by
  apply Nat.le_trans _ (ancestor_total vu lt _)
  rw [total_constant v _ (t * 2^(m-v.ht)) (by
    intro i inside
    simp [increment, inside]), Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel low]
  exact Nat.le_refl _

theorem pending_mass (m : Nat) (s : Select) (h : List Op) (x d : Nat) (u : Node) :
    u.total (mass m s (pay x d :: h)) =
      u.total (mass m s h) + u.total (increment m (s h x)) := by
  exact total_add u (mass m s h) (increment m (s h x))

/-! ### Deterministic descent to a physical leaf -/

def descent (good : Node → Prop) [DecidablePred good] : Nat → Nat → Nat
  | 0, i => i
  | n+1, i =>
    if good (L n i) then descent good n (2*i)
    else descent good n (2*i+1)

theorem descent_spec (good : Node → Prop) [DecidablePred good]
    (branch : ∀ n i, good ⟨n+1,i⟩ → good (L n i) ∨ good (R n i)) (v : Node)
    (ok : good v) :
    let ℓ := leaf (descent good v.ht v.idx)
    ℓ.within v ∧ good ℓ ∧ ∀ u : Node, ℓ.within u → u.ht ≤ v.ht → good u := by
  rcases v with ⟨n,i⟩
  induction n generalizing i with
  | zero =>
    refine ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, ok, ?_⟩
    intro u inU ht
    have e : u = leaf i := Node.unique (Node.enlarge (leaf i).at_lo inU) (leaf i).at_lo
      (Nat.eq_zero_of_le_zero ht)
    rw [e]
    exact ok
  | succ n ih =>
    have step (q : Nat) (sub : (Node.mk n q).within ⟨n+1,i⟩) (h : good ⟨n,q⟩) :
        let ℓ := leaf (descent good n q)
        ℓ.within ⟨n+1,i⟩ ∧ good ℓ ∧ ∀ u : Node, ℓ.within u → u.ht ≤ n+1 → good u := by
      obtain ⟨inside, valid, path⟩ := ih q h
      have top := Node.trans inside sub
      refine ⟨top, valid, ?_⟩
      intro u sub' ht
      by_cases eq : u.ht = n+1
      · rw [Node.unique (Node.enlarge (leaf (descent good n q)).at_lo sub')
          (Node.enlarge (leaf (descent good n q)).at_lo top) eq]
        exact ok
      · exact path u sub' (show u.ht ≤ n by omega)
    simp only [descent]
    split
    next h => exact step _ (halves n i).1 h
    next h => exact step _ (halves n i).2 ((branch n i ok).resolve_left h)

/-! ### Negative discrepancy, and the boundary-selection algorithm -/

def charge (m : Nat) (h : List Op) (u : Node) := u.num (spent h) * unit m

def funds (m : Nat) (h : List Op) (w : Nat → Nat) (u : Node) :=
  u.num (starts h) * weight m + u.num (dead h) * weight m + u.total w

/-- Strengthening the paper's strict bound by subtracting the active reserve
does not change what the actual rule does. -/
def Budget (m : Nat) (s : Select) (h : List Op) :=
  ∀ u, charge m h u + active u h * weight m < funds m h (mass m s h) u + unit m

def pending (m : Nat) (s : Select) (h : List Op) (x : Nat) := mass m s (pay x 0 :: h)

def Negative (m : Nat) (s : Select) (h : List Op) (x : Nat) (u : Node) :=
  charge m h u < funds m h (pending m s h x) u

instance (m : Nat) (s : Select) (h : List Op) (x : Nat) :
    DecidablePred (Negative m s h x) := by
  intro u
  unfold Negative; infer_instance

theorem neg_branch (m : Nat) (s : Select) (h : List Op) (x n i : Nat)
    (ok : Negative m s h x ⟨n+1,i⟩) :
    Negative m s h x (L n i) ∨ Negative m s h x (R n i) := by
  simp only [Negative, charge, funds] at *
  simp only [split_num, split_total, Nat.add_mul] at ok
  omega

def siteIndex (m : Nat) (s : Select) (h : List Op) (x : Nat) :=
  descent (Negative m s h x) (s h x).1.ht (s h x).1.idx

/-- Iterate lazily through positions congruent to 2 modulo 16. The
astronomical size B/8 is only a fuel bound, never an allocated list. -/
def free (used : List Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | n+1, a => if a ∈ used then free used n (a+16) else some a

theorem free_some {used : List Nat} {n a d : Nat} (eq : free used n a = some d) :
    d ∉ used ∧ ∃ i, i < n ∧ d = a + 16*i := by
  induction n generalizing a with
  | zero => simp [free] at eq
  | succ n ih =>
    by_cases h : a ∈ used
    · rw [free, if_pos h] at eq
      obtain ⟨out,i,lt,e⟩ := ih eq
      exact ⟨out, i+1, by omega, by omega⟩
    · rw [free, if_neg h] at eq
      cases eq
      exact ⟨h,0,Nat.succ_pos _,by simp⟩

theorem free_none {used : List Nat} {n a : Nat} (eq : free used n a = none) :
    ∀ i, i < n → a + 16*i ∈ used := by
  induction n generalizing a with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    by_cases h : a ∈ used
    · rw [free, if_pos h] at eq
      cases i with
      | zero => simpa using h
      | succ i =>
        rw [show a + 16*(i+1) = a + 16 + 16*i by omega]
        exact ih eq i (by omega)
    · simp [free, h] at eq

def boundary (h : List Op) (i : Nat) :=
  (free (spent h) (B/8) ((leaf i).lo + 2)).getD 0

def place (m : Nat) (s : Select) : Alloc :=
  fun h x => boundary h (siteIndex m s h x)

theorem marker {i b : Nat} (hb : b < B/8) :
    let d := (leaf i).lo + 2 + 16*b
    (leaf i).has d ∧ d % 16 = 2 := by
  have span : (leaf i).hi = (leaf i).lo + 2*B := by
    rw [Node.span]; simp [width, leaf]
  have mod : (leaf i).lo % 16 = 0 := by
    have cw : width 0 % 16 = 0 := by decide
    change (i * width 0) % 16 = 0
    rw [Nat.mul_mod, cw]; simp
  dsimp only
  unfold Node.has
  omega

theorem boundary_ok {i : Nat} {h : List Op} (room : (leaf i).num (spent h) < B/8) :
    Legal (erase h) (some (boundary h i)) ∧ (leaf i).has (boundary h i) ∧
    boundary h i % 16 = 2 := by
  unfold boundary
  cases eq : free (spent h) (B/8) ((leaf i).lo+2) with
  | none =>
    have bound : (List.range' ((leaf i).lo+2) (B/8) 16).length ≤ (leaf i).num (spent h) := by
      apply count_le (List.nodup_range' 16)
      intro a ha
      obtain ⟨b,hb,hb'⟩ := List.mem_range'.mp ha
      have e : a = (leaf i).lo + 2 + 16*b := by omega
      rw [e]
      exact List.mem_filter.mpr ⟨free_none eq b hb,decide_eq_true (marker hb).1⟩
    rw [List.length_range'] at bound
    omega
  | some d =>
    obtain ⟨out,b,hb,rfl⟩ := free_some eq
    have facts := marker (i := i) hb
    rw [spent_iff] at out
    exact ⟨⟨by have := facts.2; simp only [Option.getD_some]; omega, out⟩,facts⟩

theorem room_left {m : Nat} {s : Select} {h : List Op} {f : Alloc} {x i : Nat}
    (play : AllocPlay J f h) (neg : Negative m s h x (leaf i))
    (bound : pending m s h x i < (B/256)*unit m) :
    (leaf i).num (spent h) < B/8 := by
  have p := (leaf i).capacity (starts_nodup play)
  have e := (leaf i).capacity (dead_nodup play)
  have cap : (leaf i).num (starts h) + (leaf i).num (dead h) ≤ t := by
    have w : width (leaf i).ht = 2*B := by simp [width,leaf]
    unfold t; omega
  have paid := Nat.mul_le_mul_right (weight m) cap
  rw [Nat.add_mul] at paid
  change _ ≤ unit m at paid
  have mass_eq : (leaf i).total (pending m s h x) = pending m s h x i := rfl
  have small : (1 + B/256) * unit m ≤ (B/8) * unit m :=
    Nat.mul_le_mul_right _ (by decide)
  rw [Nat.add_mul, Nat.one_mul] at small
  unfold Negative charge funds at neg
  rw [mass_eq] at neg
  apply Nat.lt_of_not_ge
  intro full
  have := Nat.mul_le_mul_right (unit m) full
  omega

/-! ### Local requirements on the choice of dense or sparse destinations -/

/-- Includes only the previous requests; no boundary at a pending destination
is ever assumed available. Membership and mod-16 are recorded explicitly. -/
inductive Settled (s : Select) : List Op → Prop
  | nil : Settled s []
  | rel {h a} : Settled s h → (A,a) ∉ erase h → Settled s (release a :: h)
  | answer {h x d} : Settled s h → J ≤ depth h x → Legal (erase h) (some d) →
    d ≤ x → (s h x).1.has d → d % 16 = 2 → Settled s (pay x d :: h)

/-- These are obligations *before* any actual integral payment. The last
inequality is (6.5) in scaled units; the other fields express Step 2. -/
structure Ready (m : Nat) (s : Select) (h : List Op) (x : Nat) : Prop where
  interior : Interior (s h x).1 h x
  height : (s h x).1.ht ≤ m
  dense : (s h x).2 = false → t ≤ (s h x).1.num (covers x h)
  bound : ∀ i, pending m s h x i < (B/256)*unit m

def SelectOK (m : Nat) (s : Select) :=
  ∀ h, Settled s h → extent h < width m →
    ∀ x, x < width m → J ≤ depth h x → Ready m s h x

theorem Interior.last {v : Node} {h : List Op} {x : Nat} (ok : Interior v h x) :
    v.hi ≤ x := by
  have many := ok.2
  have pos : 0 < t := by decide
  have ne : far v (covers x h) ≠ [] := fun eq => by simp [eq] at many; omega
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ ne
  have fact : b ∈ covers x h ∧ v.hi ≤ b := by simpa [far] using hb
  exact Nat.le_trans fact.2 (covered_start fact.1).2

theorem Budget.start (m : Nat) (s : Select) : Budget m s [] := by
  intro u
  have w : 0 < weight m := Nat.pow_pos (by decide)
  have pos : 0 < unit m := Nat.mul_pos (by decide : 0 < t) w
  have emp : charge m [] u = 0 := by simp [charge,spent,Node.num]
  have zero : active u [] = 0 := by simp [active,covers,Node.num]
  rw [emp,zero,Nat.zero_mul]; omega

theorem Budget.rel {m : Nat} {s : Select} {h : List Op} {f : Alloc}
    (b : Budget m s h) (play : AllocPlay J f h) {a : Nat} (fresh : (A,a) ∉ erase h) :
    Budget m s (release a :: h) := by
  intro u
  have old := b u
  have monotone : u.num (dead h) * weight m ≤ u.num (dead (release a :: h)) * weight m :=
    Nat.mul_le_mul_right _ (Node.num_le (dead_nodup play) (fun _ mb ub => ⟨dead_rel fresh mb,ub⟩))
  have mass_eq : mass m s (release a :: h) = mass m s h := rfl
  unfold funds charge at old ⊢
  rw [mass_eq, active_rel, spent, starts, Node.num_cons, Nat.add_mul, Nat.add_mul]
  omega

theorem pending_growth (m : Nat) (s : Select) (h : List Op) (x : Nat) (u : Node) :
    funds m h (mass m s h) u ≤ funds m h (pending m s h x) u := by
  unfold funds pending
  rw [pending_mass]; omega

/-- A destination and any ancestor ending by x have negative discrepancy;
a sparse destination in fact gives this for *every* ancestor. -/
theorem ancestor_neg {m : Nat} {s : Select} {h : List Op} {f : Alloc} {x : Nat}
    (play : AllocPlay J f h) (b : Budget m s h) (ready : Ready m s h x)
    {u : Node} (sub : (s h x).1.within u) (ht : (s h x).1.ht ≤ u.ht)
    (ends : (s h x).2 = false → u.hi-1 ≤ x) : Negative m s h x u := by
  have old := b u
  unfold Negative
  cases e : (s h x).2 with
  | false =>
    have enough : unit m ≤ active u h * weight m :=
      Nat.mul_le_mul_right _ (active_dense play sub (ends e) (ready.dense e))
    have grow := pending_growth m s h x u
    omega
  | true =>
    have enough : unit m ≤ u.total (increment m (s h x)) := by
      have f := distribution ready.height sub ht
      have same : ((s h x).1,true) = s h x := by rw [← e]
      rw [same] at f
      exact f
    unfold funds at old ⊢
    unfold pending
    rw [pending_mass]
    omega

theorem descent_ok {m : Nat} {s : Select} {h : List Op} {f : Alloc} {x : Nat}
    (play : AllocPlay J f h) (b : Budget m s h) (ready : Ready m s h x) :
    let ℓ := leaf (siteIndex m s h x)
    ℓ.within (s h x).1 ∧ Negative m s h x ℓ ∧
      ∀ u : Node, ℓ.within u → u.ht ≤ (s h x).1.ht → Negative m s h x u := by
  have top := ready.interior.last
  exact descent_spec _ (neg_branch m s h x) _ (ancestor_neg play b ready
    ⟨Nat.le_refl _, Nat.le_refl _⟩ (Nat.le_refl _) (by intro; omega))

theorem old_new_funds {m : Nat} {s : Select} {h : List Op} {f : Alloc}
    (play : AllocPlay J f h) (u : Node) (x d : Nat) :
    funds m h (pending m s h x) u ≤
      funds m (pay x d :: h) (mass m s (pay x d :: h)) u := by
  have grow := Nat.mul_le_mul_right (weight m) (dead_growth play u x d)
  have me : mass m s (pay x d :: h) = pending m s h x := rfl
  unfold funds
  rw [me, starts]
  omega

theorem Budget.after {m : Nat} {s : Select} {h : List Op} {f : Alloc} {x d : Nat}
    (b : Budget m s h) (play : AllocPlay J f h) (ready : Ready m s h x)
    (inLeaf : (leaf (siteIndex m s h x)).has d) :
    Budget m s (pay x d :: h) := by
  intro u
  have old := b u
  have new := old_new_funds (m := m) (s := s) play u x d
  have step : charge m (pay x d :: h) u = charge m h u + if u.has d then unit m else 0 := by
    by_cases hit : u.has d <;> simp [charge, spent, Node.num_cons, hit, Nat.add_mul]
  rw [step]
  by_cases hit : u.has d
  · rw [if_pos hit, active_pay hit, Nat.zero_mul, Nat.add_zero]
    obtain ⟨contained,_,path⟩ := descent_ok play b ready
    have dest := Node.enlarge inLeaf contained
    by_cases neg : Negative m s h x u
    · unfold Negative at neg
      omega
    · have tall : (s h x).1.ht < u.ht := by
        apply Nat.lt_of_not_ge
        intro below
        exact neg (path u (Node.ancestor (Nat.zero_le _) inLeaf hit) below)
      have over : x < u.hi := by
        apply Nat.lt_of_not_ge
        intro ends
        exact neg (ancestor_neg play b ready (Node.ancestor (Nat.le_of_lt tall) dest hit)
          (Nat.le_of_lt tall) (by intro; omega))
      have jump := Nat.mul_le_mul_right (weight m)
        (dead_jump play dest hit over ready.interior.2)
      rw [Nat.add_mul] at jump
      change _ + unit m ≤ _ at jump
      have grow := pending_growth m s h x u
      have me : mass m s (pay x d :: h) = pending m s h x := rfl
      unfold funds at old grow ⊢
      rw [me,starts]
      omega
  · rw [if_neg hit, Nat.add_zero]
    have less := Nat.mul_le_mul_right (weight m) (active_weak u h x d)
    have grow := pending_growth m s h x u
    omega

/-- A legal pending request is placed at an eligible unused boundary, and
both the historical and discrepancy invariants are restored. -/
theorem place_correct {m : Nat} {s : Select} {h : List Op} {x : Nat}
    (play : AllocPlay J (place m s) h) (past : Settled s h) (b : Budget m s h)
    (high : J ≤ depth h x) (ready : Ready m s h x) :
    let d := place m s h x
    Legal (erase h) (some d) ∧ d ≤ x ∧ (∃ z, z ∈ covers x h ∧ z ≤ d) ∧
      Settled s (pay x d :: h) ∧ Budget m s (pay x d :: h) := by
  obtain ⟨contained,neg,_⟩ := descent_ok play b ready
  obtain ⟨legal,inside,mark⟩ := boundary_ok (room_left play neg (ready.bound _))
  have dest := Node.enlarge inside contained
  have dx := Nat.le_trans (Nat.le_of_lt dest.2) ready.interior.last
  obtain ⟨z,mem,left⟩ := ready.interior.1
  exact ⟨legal,dx,⟨z,mem,Nat.le_trans (Nat.le_of_lt left) dest.1⟩,
    .answer past high legal dx dest mark, b.after play ready inside⟩

theorem round_invariant {m : Nat} {s : Select} (ok : SelectOK m s)
    {h : List Op} (play : AllocPlay J (place m s) h) (fit : extent h < width m) :
    Settled s h ∧ Budget m s h := by
  induction play with
  | empty => exact ⟨.nil,Budget.start _ _⟩
  | rel play fresh ih =>
    obtain ⟨prev,b⟩ := ih (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) fit)
    exact ⟨.rel prev fresh,b.rel play fresh⟩
  | @spend h x play high ih =>
    have both : max (extent h) x < width m := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) fit
    have old := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) both
    obtain ⟨prev,b⟩ := ih old
    have ready := ok h prev old x (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) both) high
    exact (place_correct play prev b high ready).2.2.2

theorem finite_of_selection {m : Nat} {s : Select} (ok : SelectOK m s) :
    AllocatorOn m (place m s) := by
  intro h play fit x loc high
  obtain ⟨prev,b⟩ := round_invariant ok play fit
  obtain ⟨legal,dx,wit,_⟩ := place_correct play prev b high (ok h prev fit x loc high)
  exact ⟨legal,dx,wit⟩

/-! ### Changing the root

Given a single history-dependent choice of destination in absolute
coordinates, enlarging the board multiplies all quantities compared in the
descent by a common positive integer. No separate compatibility hypothesis
on the payment rule is needed.
-/

theorem weight_add (m k : Nat) : weight (m+k) = weight m * weight k := Nat.pow_add ..

theorem inc_scale {m : Nat} (k : Nat) {c : Node × Bool} (ht : c.1.ht ≤ m) (i : Nat) :
    increment (m+k) c i = increment m c i * weight k := by
  unfold increment
  split
  · rw [show m+k-c.1.ht = m-c.1.ht+k by omega, Nat.pow_add, ← Nat.mul_assoc]
    rfl
  · simp

theorem mass_scale {m : Nat} {s : Select} (ok : SelectOK m s)
    {h : List Op} (prev : Settled s h) (fit : extent h < width m) (k i : Nat) :
    mass (m+k) s h i = mass m s h i * weight k := by
  induction prev with
  | nil => simp [mass]
  | rel prev fresh ih => exact ih (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) fit)
  | @answer h x d prev high _ _ _ _ ih =>
    have both : max (extent h) x < width m := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) fit
    have old := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) both
    have ready := ok h prev old x (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) both) high
    rw [mass, mass, ih old, inc_scale k ready.height, Nat.add_mul]

theorem total_mul (u : Node) (w : Nat → Nat) (k : Nat) :
    u.total (fun i => w i * k) = u.total w * k := by
  rcases u with ⟨n,i⟩
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [Node.total, sumTree] at *
    rw [ih, ih, Nat.add_mul]

theorem negative_scale {m : Nat} {s : Select} (ok : SelectOK m s)
    {h : List Op} (prev : Settled s h) (fit : extent h < width m)
    {x : Nat} (ready : Ready m s h x) (k : Nat) (u : Node) :
    Negative (m+k) s h x u ↔ Negative m s h x u := by
  have pm : pending (m+k) s h x = fun i => pending m s h x i * weight k := by
    funext i
    rw [pending, pending, mass, mass, mass_scale ok prev fit, inc_scale k ready.height, Nat.add_mul]
  have eq₁ : charge (m+k) h u = charge m h u * weight k := by
    simp [charge,unit,weight_add,Nat.mul_assoc]
  have eq₂ : funds (m+k) h (pending (m+k) s h x) u =
      funds m h (pending m s h x) u * weight k := by
    rw [pm, funds, funds, total_mul, weight_add, Nat.add_mul, Nat.add_mul]
    simp [Nat.mul_assoc]
  unfold Negative
  rw [eq₁,eq₂]
  exact Nat.mul_lt_mul_right (Nat.pow_pos (by decide : 0 < 2))

theorem descent_ext (p q : Node → Prop) [DecidablePred p] [DecidablePred q]
    (eq : ∀ u, p u ↔ q u) (n i : Nat) : descent p n i = descent q n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    by_cases hp : p (L n i)
    · rw [descent, descent, if_pos hp, if_pos ((eq _).mp hp)]
      exact ih _
    · rw [descent, descent, if_neg hp, if_neg (mt (eq _).mpr hp)]
      exact ih _

theorem placement_coherent {s : Select} (ok : ∀ m, SelectOK m s) :
    Coherent (fun m => place m s) := by
  intro m n le h play fit x loc high
  obtain ⟨prev,_⟩ := round_invariant (ok m) play fit
  have ready := ok m h prev fit x loc high
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  exact congrArg (boundary h) (descent_ext _ _
    (fun u => (negative_scale (ok m) prev fit ready k u).symm) _ _)

def allocate (s : Select) : Alloc := replayAlloc fun m => place m s

theorem allocation_of_selection {s : Select} (ok : ∀ m, SelectOK m s) :
    AllocatorOK J (allocate s) :=
  infinite_of_finite (placement_coherent ok) (fun m => finite_of_selection (ok m))

theorem balance_of_selection {s : Select} (ok : ∀ m, SelectOK m s) :
    Wins J (strategy J (allocate s)) :=
  balance_of_allocator _ (allocation_of_selection ok)

/-! ### From the funded owner estimate (6.4) to the leaf bound (6.5) -/

abbrev Owner := List Op → Nat → Node

def uses (s : Select) (o : Owner) : List Op → Node → Nat
  | [], _ => 0
  | release _ :: h, v => uses s o h v
  | pay x _ :: h, v =>
      uses s o h v + if (s h x).2 = true ∧ o h x = v then 1 else 0

def Funded (s : Select) (o : Owner) (h : List Op) (x : Nat) :=
  ∀ v : Node, uses s o (pay x 0 :: h) v * (2^24 * (v.ht+1)^2) ≤ 4*B*2^v.ht

/-- The support may extend past the owner's edge by at most one owner
length. The dispatched strip has at least a sixteenth of its length. -/
structure Strip (m : Nat) (v u : Node) : Prop where
  fit : v.ht ≤ m
  large : u.ht ≤ v.ht + 4
  left : u.lo ≤ v.lo + width u.ht
  right : v.hi ≤ u.hi + width u.ht

def Strips (m : Nat) (s : Select) (o : Owner) : List Op → Prop
  | [] => True
  | release _ :: h => Strips m s o h
  | pay x _ :: h => Strips m s o h ∧ ((s h x).2 = true → Strip m (s h x).1 (o h x))

def center (n i : Nat) := (leaf i).lo / width n

theorem neighbors {m : Nat} {v u : Node} (shape : Strip m v u) {i : Nat}
    (hit : v.has (leaf i).lo) :
    u.idx = center u.ht i - 1 ∨ u.idx = center u.ht i ∨ u.idx = center u.ht i + 1 := by
  let a := (leaf i).lo
  let k := center u.ht i
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) (width_gt u.ht)
  have al : k * width u.ht ≤ a := Nat.div_mul_le_self _ _
  have ar : a < (k+1) * width u.ht := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have hh := shape.left
  have rr := shape.right
  change u.idx * width u.ht ≤ _ at hh
  change v.hi ≤ (u.idx+1)*width u.ht + width u.ht at rr
  have ha : v.lo ≤ a := hit.1
  have hb : a < v.hi := hit.2
  have upper : k < u.idx+2 := by
    apply Nat.lt_of_mul_lt_mul_right (a := width u.ht)
    rw [Nat.succ_mul (u.idx + 1)]
    omega
  have lower : u.idx < k+2 := by
    apply Nat.lt_of_mul_lt_mul_right (a := width u.ht)
    rw [Nat.succ_mul (k + 1)]
    omega
  change u.idx = k-1 ∨ u.idx = k ∨ u.idx = k+1
  omega

theorem strip_size {m : Nat} {v u : Node} (shape : Strip m v u) :
    (t * 2^(m-v.ht)) * 2^u.ht ≤ 16 * unit m := by
  have small := shape.large
  have fits := shape.fit
  have exp : m-v.ht + u.ht ≤ m+4 := by omega
  have h := Nat.mul_le_mul_left t (Nat.pow_le_pow_right (by decide : 0 < 2) exp)
  rw [Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm _ (2^4)] at h
  exact h

def partialMass (m : Nat) (s : Select) (o : Owner) (i n : Nat) : List Op → Nat
  | [] => 0
  | release _ :: h => partialMass m s o i n h
  | pay x _ :: h => partialMass m s o i n h +
      if (o h x).ht < n then increment m (s h x) i else 0

def atHeight (m : Nat) (s : Select) (o : Owner) (i n : Nat) : List Op → Nat
  | [] => 0
  | release _ :: h => atHeight m s o i n h
  | pay x _ :: h => atHeight m s o i n h +
      if (o h x).ht = n then increment m (s h x) i else 0

theorem full_partial {m : Nat} {s : Select} {o : Owner} {h : List Op} (i : Nat)
    (sh : Strips m s o h) : partialMass m s o i (m+5) h = mass m s h i := by
  induction h with
  | nil => rfl
  | cons op h ih =>
    cases op with
    | release a => exact ih sh
    | pay x d =>
      rw [partialMass,mass,ih sh.1]
      cases e : (s h x).2 with
      | false => simp [increment,e]
      | true =>
        have big := (sh.2 e).large
        have lim := (sh.2 e).fit
        rw [if_pos (show (o h x).ht < m+5 by omega)]

theorem zero_partial (m : Nat) (s : Select) (o : Owner) (h : List Op) (i : Nat) :
    partialMass m s o i 0 h = 0 := by
  induction h with
  | nil => rfl
  | cons op h ih => cases op <;> simp [partialMass,ih]

theorem next_partial (m : Nat) (s : Select) (o : Owner) (h : List Op) (i n : Nat) :
    partialMass m s o i (n+1) h =
      partialMass m s o i n h + atHeight m s o i n h := by
  induction h with
  | nil => rfl
  | cons op h ih =>
    cases op with
    | release a => exact ih
    | pay x d =>
      simp only [partialMass,atHeight,ih]
      split <;> split <;> split <;> omega

def cluster (s : Select) (o : Owner) (h : List Op) (i n : Nat) :=
  uses s o h ⟨n, center n i - 1⟩ + uses s o h ⟨n, center n i⟩ +
    uses s o h ⟨n, center n i + 1⟩

theorem cluster_growth (s : Select) (o : Owner) (h : List Op) (i n x d : Nat) :
    cluster s o h i n ≤ cluster s o (pay x d :: h) i n := by
  unfold cluster
  simp only [uses]
  omega

theorem cluster_hit {m : Nat} {s : Select} {o : Owner} {h : List Op} {x d i : Nat}
    (sp : (s h x).2 = true) (shape : Strip m (s h x).1 (o h x))
    (hit : (s h x).1.has (leaf i).lo) :
    cluster s o h i (o h x).ht + 1 ≤ cluster s o (pay x d :: h) i (o h x).ht := by
  have nbh := neighbors shape hit
  unfold cluster
  simp only [uses,sp,true_and]
  generalize o h x = u at *
  rcases u with ⟨n,k⟩
  simp only [Node.mk.injEq, true_and] at *
  split <;> split <;> split <;> omega

theorem height_contribution {m : Nat} {s : Select} {o : Owner} {h : List Op} (i n : Nat)
    (sh : Strips m s o h) :
    atHeight m s o i n h * 2^n ≤ cluster s o h i n * (16 * unit m) := by
  induction h with
  | nil => simp [atHeight]
  | cons op h ih =>
    cases op with
    | release a => exact ih sh
    | pay x d =>
      have old := ih sh.1
      have weak := Nat.mul_le_mul_right (16 * unit m) (cluster_growth s o h i n x d)
      rw [atHeight, Nat.add_mul]
      by_cases hn : (o h x).ht = n
      · subst n
        rw [if_pos rfl]
        by_cases active : (s h x).2 = true ∧ (s h x).1.has (leaf i).lo
        · have shape := sh.2 active.1
          have bound := strip_size shape
          have grow := Nat.mul_le_mul_right (16 * unit m)
            (cluster_hit (d := d) active.1 shape active.2)
          rw [Nat.add_mul, Nat.one_mul] at grow
          rw [increment, if_pos (by simp [active.1, active.2])]
          omega
        · have zero : increment m (s h x) i = 0 := by simp [increment, active]
          rw [zero, Nat.zero_mul, Nat.add_zero]
          exact Nat.le_trans old weak
      · rw [if_neg hn, Nat.zero_mul, Nat.add_zero]
        exact Nat.le_trans old weak

theorem height_bound {m : Nat} {s : Select} {o : Owner} {h : List Op} {x : Nat} (i n : Nat)
    (sh : Strips m s o (pay x 0 :: h)) (fund : Funded s o h x) :
    atHeight m s o i n (pay x 0 :: h) * 2^24 * (n+1)^2 ≤ 192 * B * unit m := by
  let src := pay x 0 :: h
  let C := cluster s o src i n
  let k := 2^24 * (n+1)^2
  have bound : C * k ≤ 12 * B * 2^n := by
    dsimp only [C, cluster, src, k]
    rw [Nat.add_mul, Nat.add_mul]
    have f (j) : uses s o src ⟨n,j⟩ * k ≤ 4*B*2^n := fund ⟨n,j⟩
    have total := Nat.add_le_add (Nat.add_le_add (f (center n i - 1)) (f (center n i)))
      (f (center n i + 1))
    rw [show 12*B*2^n = 4*B*2^n + 4*B*2^n + 4*B*2^n by
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]]
    exact total
  have inc := Nat.mul_le_mul_right k (height_contribution i n sh)
  have cap := Nat.mul_le_mul_right (16*unit m) bound
  rw [Nat.mul_right_comm _ (2^n), Nat.mul_right_comm _ (16 * unit m)] at inc
  rw [Nat.mul_right_comm _ (2^n)] at cap
  have result := Nat.le_of_mul_le_mul_right (Nat.le_trans inc cap)
    (Nat.pow_pos (by decide : 0 < 2))
  rw [Nat.mul_assoc _ (2^24)]
  rw [show 192 * B * unit m = 12 * B * (16 * unit m) by
    rw [← Nat.mul_assoc, Nat.mul_right_comm 12 B 16]]
  exact result

/-- The finite telescope in (6.5), without division or infinite series:
if the (n+1)-st summand is at most K/(n+1)^2, then the first n+1
summands total at most 2K-K/(n+1). -/
theorem telescope (f : Nat → Nat) (K : Nat) (zero : f 0 = 0)
    (step : ∀ n, ∃ a, f (n+1) = f n + a ∧ a * (n+1)^2 ≤ K)
    (n : Nat) : f (n+1) * (n+1) + K ≤ (K+K)*(n+1) := by
  induction n with
  | zero =>
    obtain ⟨a,e,h⟩ := step 0
    simp [zero] at h e
    simp [e,h]
  | succ n ih =>
    obtain ⟨a,e,h⟩ := step (n+1)
    let j := n+1
    have pos := Nat.succ_pos n
    have a' : a*(j+1)*j ≤ K := by
      rw [Nat.pow_two, ← Nat.mul_assoc] at h
      exact Nat.le_trans (Nat.mul_le_mul_left (a*(j+1)) (Nat.le_succ _)) h
    have ih' := Nat.mul_le_mul_right (j+1) ih
    change (f j * j + K) * (j+1) ≤ (K+K)*j*(j+1) at ih'
    rw [Nat.add_mul, Nat.mul_right_comm (f j), Nat.mul_right_comm (K+K), Nat.mul_succ K] at ih'
    rw [e]
    apply Nat.le_of_mul_le_mul_right _ pos
    change ((f j + a)*(j+1) + K)*j ≤ (K+K)*(j+1)*j
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
    omega

theorem leaf_bound {m : Nat} {s : Select} {o : Owner} {h : List Op} {x : Nat}
    (sh : Strips m s o (pay x 0 :: h)) (fund : Funded s o h x) (i : Nat) :
    pending m s h x i < (B/256)*unit m := by
  let f := fun n => partialMass m s o i n (pay x 0 :: h) * 2^24
  let K := 192 * B * unit m
  have telescoped := telescope f K (by simp [f, zero_partial]) (by
    intro n
    refine ⟨atHeight m s o i n (pay x 0 :: h) * 2^24, ?_, height_bound i n sh fund⟩
    simp [f,next_partial,Nat.add_mul]) (m+4)
  have approx : f (m+5) ≤ K + K := Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.le_add_right _ _) telescoped) (Nat.succ_pos _)
  dsimp only [f,K] at approx
  rw [full_partial _ sh, ← Nat.add_mul] at approx
  have strict : 192*B + 192*B < (B/256)*2^24 := by decide
  have pos : 0 < unit m :=
    Nat.mul_pos (by decide : 0 < t) (Nat.pow_pos (by decide : 0 < 2))
  have done := Nat.lt_of_le_of_lt approx (Nat.mul_lt_mul_of_pos_right strict pos)
  rw [Nat.mul_right_comm (B/256)] at done
  exact Nat.lt_of_mul_lt_mul_right done

structure Eligible (m : Nat) (s : Select) (o : Owner) (h : List Op) (x : Nat) : Prop where
  interior : Interior (s h x).1 h x
  height : (s h x).1.ht ≤ m
  dense : (s h x).2 = false → t ≤ (s h x).1.num (covers x h)
  strip : (s h x).2 = true → Strip m (s h x).1 (o h x)

def Geometric (s : Select) (o : Owner) :=
  ∀ m h, Settled s h → extent h < width m →
    ∀ x, x < width m → J ≤ depth h x → Eligible m s o h x

theorem strips_of_geometry {s : Select} {o : Owner} (geo : Geometric s o)
    {m : Nat} {h : List Op} (prev : Settled s h) (fit : extent h < width m) :
    Strips m s o h := by
  induction prev with
  | nil => trivial
  | rel _ _ ih => exact ih (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) fit)
  | @answer h x d prev high _ _ _ _ ih =>
    have both : max (extent h) x < width m := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) fit
    have old := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) both
    exact ⟨ih old,(geo m h prev old x (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) both) high).strip⟩

theorem selection_of_funding {s : Select} {o : Owner} (geo : Geometric s o)
    (fund : ∀ h, Settled s h → ∀ x, J ≤ depth h x → Funded s o h x) :
    ∀ m, SelectOK m s := by
  intro m h prev fit x loc high
  have e := geo m h prev fit x loc high
  exact ⟨e.interior,e.height,e.dense,
    leaf_bound ⟨strips_of_geometry geo prev fit, e.strip⟩ (fund h prev x high)⟩

theorem balance_of_funding {s : Select} {o : Owner} (geo : Geometric s o)
    (fund : ∀ h, Settled s h → ∀ x, J ≤ depth h x → Funded s o h x) :
    Wins J (strategy J (allocate s)) :=
  balance_of_selection (selection_of_funding geo fund)

#print axioms balance_of_funding

end Balance_Game.Balance
