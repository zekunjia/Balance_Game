import Balance_Game.Options

/-! Geometric facts used by the crossed-edge price estimate, §4. -/
namespace Balance_Game.Balance

theorem width_mono {n m : Nat} (lt : n ≤ m) : width n ≤ width m :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) lt)

theorem width_succ (n : Nat) : width (n+1) = width n * 2 := by
  simp [width, Nat.pow_succ, Nat.mul_assoc]

theorem at_edge {e k : Nat} (pos : 0 < e) (div : width k ∣ e) :
    (atSite k (e-1)).hi = e ∧ (atSite k e).lo = e := by
  obtain ⟨i,h⟩ := div
  rw [Nat.mul_comm] at h
  have ip : 0 < i := Nat.pos_of_ne_zero (by intro iz; simp [iz] at h; omega)
  have hi : (Node.mk k (i-1)).hi = e := by
    unfold Node.hi
    rw [Nat.sub_add_cancel ip]
    exact h.symm
  have lv : (Node.mk k (i-1)).has (e-1) := by
    have := (Node.mk k (i-1)).pos
    unfold Node.has; omega
  have lo : (Node.mk k i).lo = e := h.symm
  have rv : (Node.mk k i).has e := by rw [← lo]; exact Node.at_lo _
  rw [Node.unique (here k (e-1)) lv rfl, Node.unique (here k e) rv rfl]
  exact ⟨hi,lo⟩

structure Shape (u : Node) (a : Offer) : Prop where
  own : a.owner = u
  dest : a.support.contains a.dest
  large : u.ht ≤ a.dest.ht + 4
  left : u.lo ≤ a.dest.lo + width u.ht
  right : a.dest.hi ≤ u.hi + width u.ht
  touches : ∃ z, a.support.has z ∧ u.has z
  subtree : ∀ v, a.support.inside v → u.within v ∧ u.ht ≤ v.ht

theorem incident {u : Node} {e : Nat} {w : Window}
    (pos : 0 < e) (l : u.lo ≤ e) (r : e ≤ u.hi)
    (before : w.has (e-1)) (after : w.has e) : ∃ z, w.has z ∧ u.has z := by
  by_cases eq : e = u.lo
  · exact ⟨e,after,by rw [eq]; exact u.at_lo⟩
  · exact ⟨e-1,before,⟨by omega,by omega⟩⟩

theorem incident_subtree {u : Node} {n e : Nat} {w : Window}
    (height : u.ht = n+1) (pos : 0 < e) (div : width n ∣ e)
    (l : u.lo ≤ e) (r : e ≤ u.hi)
    (before : w.has (e-1)) (after : w.has e) {v : Node}
    (inside : w.inside v) : u.within v ∧ u.ht ≤ v.ht := by
  have embed (z : Nat) (hz : w.has z) : v.has z :=
    ⟨Nat.le_trans inside.1 hz.1,Nat.lt_of_lt_of_le hz.2 inside.2⟩
  have above : u.ht ≤ v.ht := by
    by_cases ok : u.ht ≤ v.ht
    · exact ok
    have dv := Nat.dvd_trans (width_dvd (show v.ht ≤ n by omega)) div
    have eq := (at_edge pos dv).1
    rw [Node.unique (here v.ht _) (embed _ before) rfl] at eq
    have impossible := (embed _ after).2
    omega
  obtain ⟨z,zw,zu⟩ := incident pos l r before after
  exact ⟨Node.ancestor above zu (embed _ zw),above⟩

theorem edge_geometry {u : Node} {a : Offer} {n e : Nat} (height : u.ht = n+1)
    (l : u.lo ≤ e) (r : e ≤ u.hi) (div : width n ∣ e)
    (ha : a ∈ edgeOffers u e) : Shape u a := by
  have ep : 0 < e := Nat.pos_of_ne_zero (by intro eq; simp [edgeOffers,eq] at ha)
  let k := u.ht-4
  let v := atSite k (e-1)
  let z := atSite k e
  have dv := Nat.dvd_trans (width_dvd (show k ≤ n by unfold k; omega)) div
  have he : v.hi = e := (at_edge ep dv).1
  have hz : z.lo = e := (at_edge ep dv).2
  have lenv : v.hi = v.lo + width k := v.span
  have lenz : z.hi = z.lo + width k := z.span
  have small := width_mono (show k ≤ u.ht by unfold k; omega)
  have pl := v.pos
  have pr := z.pos
  have wid := width_pos 0
  have large : u.ht ≤ k+4 := by unfold k; omega
  rw [edgeOffers, if_neg (Nat.ne_of_gt ep)] at ha
  change a ∈ [⟨u,v,⟨v.lo,e + width 0⟩⟩,⟨u,z,⟨e-width 0,z.hi⟩⟩] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl
  · let w := Window.mk v.lo (e+width 0)
    have before : w.has (e-1) := ⟨show v.lo ≤ e-1 by omega,show e-1 < e+width 0 by omega⟩
    have after : w.has e := ⟨show v.lo ≤ e by omega,show e < e+width 0 by omega⟩
    exact ⟨rfl,⟨Nat.le_refl _,show v.hi ≤ e+width 0 by omega⟩,large,
      show u.lo ≤ v.lo + width u.ht by omega,show v.hi ≤ u.hi + width u.ht by omega,
      incident ep l r before after,fun _ => incident_subtree height ep div l r before after⟩
  · let w := Window.mk (e-width 0) z.hi
    have before : w.has (e-1) := ⟨show e-width 0 ≤ e-1 by omega,show e-1 < z.hi by omega⟩
    have after : w.has e := ⟨show e-width 0 ≤ e by omega,show e < z.hi by omega⟩
    exact ⟨rfl,⟨show e-width 0 ≤ z.lo by omega,Nat.le_refl _⟩,large,
      show u.lo ≤ z.lo + width u.ht by omega,show z.hi ≤ u.hi + width u.ht by omega,
      incident ep l r before after,fun _ => incident_subtree height ep div l r before after⟩

theorem owned_geometry {u : Node} {a : Offer} (ha : a ∈ owned u) : Shape u a := by
  rcases u with ⟨n,i⟩
  cases n with
  | zero =>
    simp [owned] at ha
    subst a
    exact ⟨rfl,⟨Nat.le_refl _,Nat.le_refl _⟩,Nat.zero_le _,Nat.le_add_right _ _,
      Nat.le_add_right _ _,⟨_,(leaf i).at_lo,(leaf i).at_lo⟩,fun _ hv => ⟨hv,Nat.zero_le _⟩⟩
  | succ n =>
    let v := Node.mk (n+1) i
    have div := node_aligned v (Nat.le_succ n)
    have mid := (node_aligned (L n i) (Nat.le_refl n)).2
    simp only [owned,List.mem_append] at ha
    rcases ha with (left|middle)|right
    · exact edge_geometry rfl (Nat.le_refl _) (Nat.le_of_lt v.pos) div.1 left
    · have hv : v.lo ≤ (L n i).lo ∧ (L n i).hi ≤ v.hi := (halves n i).1
      exact edge_geometry rfl (Nat.le_trans hv.1 (Nat.le_of_lt (L n i).pos)) hv.2 mid middle
    · exact edge_geometry rfl (Nat.le_of_lt v.pos) (Nat.le_refl _) div.2 right

theorem actual_eligible {a : Offer} {u : Node} {h : List Op} {x : Nat}
    (listed : u ∈ owners x) (option : a ∈ owned u) (inside : a.support.sub (inner h x)) :
    a ∈ options h x := by
  have sh := owned_geometry option
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨u,listed,option⟩,decide_eq_true ?_⟩
  unfold EligibleOffer
  rw [sh.own]
  exact ⟨inside,sh.dest,within_window inside sh.dest,sh.large,sh.left,sh.right⟩

def Node.up (v : Node) : Node := ⟨v.ht+1,v.idx/2⟩

theorem children (v : Node) :
    v = L v.ht v.up.idx ∨ v = R v.ht v.up.idx := by
  rcases v with ⟨n,i⟩
  simp [Node.up,L,R]; omega

theorem child_edges (v : Node) :
    (v.lo = v.up.lo ∨ v.lo = (L v.ht v.up.idx).hi) ∧
    (v.hi = (L v.ht v.up.idx).hi ∨ v.hi = v.up.hi) ∧ v.within v.up := by
  obtain ⟨a,b,c⟩ := split_geometry v.ht v.up.idx
  have left : v.up.lo = (L v.ht v.up.idx).lo := a
  have right : v.up.hi = (R v.ht v.up.idx).hi := c
  rcases children v with hl | hr
  · exact ⟨.inl ((congrArg Node.lo hl).trans left.symm),.inl (congrArg Node.hi hl),
      (show v.within v.up from
        ⟨Nat.le_of_eq (left.trans (congrArg Node.lo hl).symm), by
          have high := (halves v.ht v.up.idx).1.2
          exact Nat.le_trans (Nat.le_of_eq (congrArg Node.hi hl)) high⟩)⟩
  · exact ⟨.inr ((congrArg Node.lo hr).trans b.symm),.inr
      ((congrArg Node.hi hr).trans right.symm),
      ⟨Nat.le_trans (halves v.ht v.up.idx).2.1 (Nat.le_of_eq (congrArg Node.lo hr).symm),
        Nat.le_of_eq ((congrArg Node.hi hr).trans right.symm)⟩⟩

theorem child_offer {v : Node} {a : Offer} {e : Nat} (edge : e = v.lo ∨ e = v.hi)
    (m : a ∈ edgeOffers v.up e) : a ∈ owned v.up := by
  obtain ⟨l,r,_⟩ := child_edges v
  change a ∈ edgeOffers v.up v.up.lo ++ edgeOffers v.up (L v.ht v.up.idx).hi ++
    edgeOffers v.up v.up.hi
  simp only [List.mem_append]
  rcases edge with h | h
  · rcases l with e₁ | e₂
    · exact .inl (.inl (by rwa [← e₁,← h]))
    · exact .inl (.inr (by rwa [← e₂,← h]))
  · rcases r with e₁ | e₂
    · exact .inl (.inr (by rwa [← e₁,← h]))
    · exact .inr (by rwa [← e₂,← h])

theorem gap {p q w : Nat} (hp : w ∣ p) (hq : w ∣ q) (lt : p < q) :
    p + w ≤ q := by
  obtain ⟨a,rfl⟩ := hp
  obtain ⟨b,rfl⟩ := hq
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left lt))

theorem node_listed {u : Node} {x z : Nat} (h : u.ht ≤ level x)
    (hit : u.has z) (zx : z ≤ x) : u ∈ owners x := by
  have loc : u.idx < 2^(level x - u.ht) := by
    rw [← (u.div_iff z).mp hit]
    apply (Nat.div_lt_iff_lt_mul (width_pos _)).mpr
    have eq : 2^(level x - u.ht) * width u.ht = width (level x) := by
      rw [Nat.mul_comm, width,width,Nat.mul_assoc (2*B) (2^u.ht),← Nat.pow_add,
        Nat.add_sub_of_le h]
    rw [eq]
    exact Nat.lt_of_le_of_lt zx (level_spec x).1
  exact List.mem_flatMap.mpr ⟨u.ht,List.mem_range.mpr (Nat.lt_succ_of_le h),
    List.mem_map.mpr ⟨u.idx,List.mem_range.mpr loc,rfl⟩⟩

theorem inner_end {h : List Op} {x : Nat} (sel : Sparse h x) :
    (inner h x).hi ≤ x := by
  apply Nat.le_trans sel.interior.2
  unfold window high
  cases eq : (back (firstJ h x)).min? with
  | none => simp [Node.lo,atSite]
  | some b =>
    exact Nat.le_trans (here 0 b).1 (covered_start (firstJ_mem (back_in (List.min?_mem eq)))).2

theorem cross_height {w : Window} {v u : Node} (meet : ∃ z, w.has z ∧ v.has z)
    (cross : ¬w.inside v) (inside : w.inside u) : v.ht+1 ≤ u.ht := by
  apply Nat.succ_le_of_lt
  apply Nat.lt_of_not_ge
  intro smaller
  obtain ⟨z,hw,hv⟩ := meet
  have hu : u.has z := ⟨Nat.le_trans inside.1 hw.1, Nat.lt_of_lt_of_le hw.2 inside.2⟩
  have sub := Node.ancestor smaller hu hv
  exact cross ⟨Nat.le_trans sub.1 inside.1, Nat.le_trans inside.2 sub.2⟩

theorem cross_location {w : Window} {v : Node} (meet : ∃ z, w.has z ∧ v.has z)
    (cross : ¬w.inside v) : ∃ e, (e = v.lo ∨ e = v.hi) ∧ w.lo < e ∧ e < w.hi := by
  obtain ⟨z,⟨wl,wr⟩,⟨vl,vr⟩⟩ := meet
  unfold Window.inside at cross
  by_cases hl : w.lo < v.lo
  · exact ⟨v.lo,.inl rfl,hl,by omega⟩
  · exact ⟨v.hi,.inr rfl,by omega,by omega⟩

theorem strip_room {v : Node} {w : Window} {e : Nat}
    (big : width v.ht ≤ w.hi - w.lo) (l : w.lo + width 0 ≤ e) :
    w.lo + width (v.up.ht - 4) ≤ e ∨ e + width (v.up.ht - 4) ≤ w.hi := by
  by_cases tiny : v.ht ≤ 3
  · have eq : v.up.ht - 4 = 0 := by simp [Node.up]; omega
    exact .inl (by rw [eq]; exact l)
  · have e' : v.up.ht - 4 + 3 = v.ht := by simp [Node.up]; omega
    have large : width v.ht = width (v.up.ht - 4) * 8 := by
      rw [width, width, Nat.mul_assoc (2*B) (2^(v.up.ht-4)),
        show (8:Nat) = 2^3 by decide, ← Nat.pow_add, e']
    omega

/-- Any node crossed by the active window affords an eligible strip
owned by its parent. Therefore any minimum among eligible options costs
at most the price at the parent. -/
theorem crossed_edge {h : List Op} {x : Nat} {v : Node} (sel : Sparse h x)
    (meet : ∃ z, (inner h x).has z ∧ v.has z)
    (cross : ¬ (inner h x).inside v) : ∃ a ∈ options h x, a.owner = v.up := by
  let w := inner h x
  have endX : w.hi ≤ x := inner_end sel
  have root : w.inside ⟨level x,0⟩ := by
    refine ⟨by simp [Node.lo],?_⟩
    simp [Node.hi]
    exact Nat.le_trans endX (Nat.le_of_lt (level_spec x).1)
  have parent_mem : v.up ∈ owners x := by
    obtain ⟨z,zw,zv⟩ := meet
    exact node_listed (u := v.up) (cross_height ⟨z,zw,zv⟩ cross root)
      (Node.enlarge zv (child_edges v).2.2) (Nat.le_trans (Nat.le_of_lt zw.2) endX)
  have size : width v.ht ≤ w.hi - w.lo := by
    obtain ⟨u,inside,big⟩ := sel.tight
    have sm := width_mono (cross_height meet cross inside)
    rw [width_succ] at sm
    change width u.ht ≤ 2 * (w.hi - w.lo) at big
    omega
  obtain ⟨e,edge,el,er⟩ := cross_location meet cross
  have div : width v.ht ∣ e := by
    obtain ⟨left,right⟩ := node_aligned v (Nat.le_refl _)
    rcases edge with eq|eq
    · rwa [eq]
    · rwa [eq]
  have base := Nat.dvd_trans (width_dvd (Nat.zero_le _)) div
  have l : w.lo + width 0 ≤ e := gap (inner_aligned h x).1 base el
  have r : e + width 0 ≤ w.hi := gap base (inner_aligned h x).2 er
  have ep : 0 < e := Nat.lt_of_le_of_lt (Nat.zero_le _) el
  let k := v.up.ht - 4
  have fit : k ≤ v.ht := by unfold k; simp [Node.up]
  obtain ⟨before,after⟩ := at_edge ep (Nat.dvd_trans (width_dvd fit) div)
  rcases strip_room (v := v) size l with a | b
  · let left := atSite k (e-1)
    let offer : Offer := ⟨v.up,left,⟨left.lo,e+width 0⟩⟩
    have owned' : offer ∈ owned v.up := child_offer edge (by
      simp [edgeOffers,Nat.ne_of_gt ep,offer,left,k])
    have cut : left.lo + width (v.up.ht-4) = e := left.span.symm.trans before
    have incl : w.lo ≤ left.lo := by omega
    exact ⟨offer,actual_eligible parent_mem owned' ⟨incl,r⟩,rfl⟩
  · let right := atSite k e
    let offer : Offer := ⟨v.up,right,⟨e-width 0,right.hi⟩⟩
    have owned' : offer ∈ owned v.up := child_offer edge (by
      simp [edgeOffers,Nat.ne_of_gt ep,offer,right,k])
    have cut : right.hi = e + width (v.up.ht-4) :=
      right.span.trans (congrArg (· + width k) after)
    have incl : right.hi ≤ w.hi := by omega
    exact ⟨offer,actual_eligible parent_mem owned'
      ⟨show w.lo ≤ e - width 0 by omega,incl⟩,rfl⟩

/-- Multiplicity used in the sublist count. -/
theorem six_options (u : Node) : (owned u).length ≤ 6 := by
  have max2 (n : Node) (e : Nat) : (edgeOffers n e).length ≤ 2 := by
    by_cases zero : e = 0 <;> simp [edgeOffers,zero]
  rcases u with ⟨n,i⟩
  cases n with
  | zero => simp [owned]
  | succ n =>
    simp only [owned,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add (max2 _ _) (max2 _ _)) (max2 _ _)

#print axioms crossed_edge

end Balance_Game.Balance
