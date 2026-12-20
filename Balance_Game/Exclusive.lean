import Balance_Game.Turn

namespace Balance_Game.Exclusive
open Balance_Game.Decision Balance_Game.Balance Balance_Game.Funding Balance_Game.Price

variable {m v w : Node} {u : Nat} {s c : State}

private theorem bounded (only : ¬(m.within v ↔ v.has u)) : v.ht ≤ common m u := by
  apply Nat.le_of_not_lt
  intro lt
  have top := (level_spec (max m.hi u)).1
  have span := width_mono (Nat.le_of_lt lt)
  unfold common at *
  have pos := m.pos
  have a : m.hi < width v.ht := by omega
  have b : u < width v.ht := by omega
  apply only
  rcases v with ⟨n,i⟩
  cases i with
  | zero => simp [Node.has, Node.within, Node.lo, Node.hi] at *; omega
  | succ i =>
    have z : width n ≤ (i+1) * width n := by rw [Nat.succ_mul]; omega
    simp only [Node.has, Node.within, Node.lo, Node.hi] at *
    omega

private theorem member (only : ¬(m.within v ↔ v.has u)) {a} (p : v.has a) :
    v ∈ path m u a := by
  apply List.mem_map.mpr
  exact ⟨v.ht,List.mem_range.mpr (Nat.lt_succ_of_le (bounded only)),
    Node.unique (here _ _) p rfl⟩

private theorem first {R : Node → Node → Prop} {l : List Node} {f : Node → Bool}
    (order : l.Pairwise R) (vs : l.find? f = some v) (mem : w ∈ l)
    (fw : f w = true) : w = v ∨ R v w := by
  obtain ⟨_,a,b,rfl,es⟩ := List.find?_eq_some_iff_append.mp vs
  rcases List.mem_append.mp mem with m|m
  · have := es _ m; simp [fw] at this
  rcases List.mem_cons.mp m with e|h
  · exact .inl e
  exact .inr ((List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).1 w h)

private theorem sorted (m : Node) (u a : Nat) :
    (path m u a).Pairwise (fun v w => v.ht < w.ht) :=
  List.pairwise_map.mpr List.pairwise_lt_range

private theorem memM (h : onM s c m u v) : v ∈ path m u m.lo :=
  member (fun e => h.2.1 (e.mp h.1)) (Node.enlarge m.at_lo h.1)

private theorem memX (h : onX s c m u v) : v ∈ (path m u u).reverse :=
  List.mem_reverse.mpr (member (fun e => h.1 (e.mpr h.2.1)) h.2.1)

private theorem noM (e : left? s c m u = none) (h : onM s c m u w) : False :=
  List.find?_eq_none.mp e _ (memM h) (decide_eq_true h)

private theorem noX (e : right? s c m u = none) (h : onX s c m u w) : False :=
  List.find?_eq_none.mp e _ (memX h) (decide_eq_true h)

def Clean (s c : State) (m d : Node) :=
  ∀ w : Node, ¬(m.within w ↔ d.within w) → ¬marked s c w

theorem leaf_iff : (atSite 0 u).within w ↔ w.has u :=
  ⟨Node.enlarge (here 0 u),fun h => Node.ancestor (Nat.zero_le _) (here 0 u) h⟩

theorem site {a : Offer} (live : u < a.support.hi)
    (e : (target s c a u).2 = false) : Clean s c a.owner (atSite 0 u) := by
  unfold target at e
  simp only [if_pos live] at e
  cases l : left? s c a.owner u with
  | some v => simp [l] at e
  | none =>
    cases r : right? s c a.owner u with
    | some v => simp [l,r] at e
    | none =>
      intro w h markedW
      rw [leaf_iff] at h
      by_cases m : a.owner.within w
      · exact noM l (w:=w) ⟨m,fun z => h (iff_of_true m z),markedW⟩
      · exact noX r (w:=w) ⟨m,by by_cases p : w.has u; exact p; exact (h (iff_of_false m p)).elim,markedW⟩


private theorem left (e : left? s c m u = some v) : m.within v ∧ Clean s c m v := by
  unfold left? at e
  have sel := List.find?_some e
  have h : onM s c m u v := of_decide_eq_true sel
  refine ⟨h.1,?_⟩
  intro w sep hw
  have yes : m.within w := by
    by_cases mw : m.within w
    · exact mw
    · exact (sep ⟨fun p => (mw p).elim, Node.trans h.1⟩).elim
  have no : ¬v.within w := fun p => sep (iff_of_true yes p)
  have vw := Node.enlarge m.at_lo h.1
  have ww := Node.enlarge m.at_lo yes
  have lt : w.ht < v.ht := Nat.lt_of_not_ge (fun le => no (Node.ancestor le vw ww))
  have on : onM s c m u w := ⟨yes,fun z =>
    h.2.1 (Node.enlarge z (Node.ancestor (Nat.le_of_lt lt) ww vw)),hw⟩
  rcases first (sorted _ _ _) e (memM on) (decide_eq_true on) with eq|lt'
  · subst w; omega
  · omega

private theorem parent_below (h : v.within w) (ne : v ≠ w) : (parent v).within w := by
  have le := height h
  have atw := Node.enlarge v.at_lo h
  have lt : v.ht ≠ w.ht := fun ht => ne (Node.unique v.at_lo atw ht)
  exact Node.ancestor (by simp [parent]; omega) (Node.enlarge v.at_lo (up v)) atw



private theorem right (l : left? s c m u = none) (e : right? s c m u = some v) :
    ¬m.within v ∧ Clean s c m (parent v) := by
  unfold right? at e
  have sel := List.find?_some e
  have h : onX s c m u v := of_decide_eq_true sel
  refine ⟨h.1,?_⟩
  intro w sep hw
  by_cases mw : m.within w
  · have not_in : ¬w.has u := by
      intro yes
      have lt : v.ht < w.ht :=
        Nat.lt_of_not_ge (fun le => h.1 (Node.trans mw (Node.ancestor le yes h.2.1)))
      have strict := parent_below (Node.ancestor (Nat.le_of_lt lt) h.2.1 yes)
        (fun eq => Nat.ne_of_lt lt (congrArg Node.ht eq))
      exact sep (iff_of_true mw strict)
    exact noM l (w:=w) ⟨mw,not_in,hw⟩
  · have inW : (parent v).within w := by
      by_cases q : (parent v).within w
      · exact q
      exact (sep (iff_of_false mw q)).elim
    have on : onX s c m u w := ⟨mw,Node.enlarge h.2.1 (Node.trans (up _) inW),hw⟩
    have lt := height inW
    change v.ht + 1 ≤ w.ht at lt
    have order : (path m u u).reverse.Pairwise (fun v w => w.ht < v.ht) :=
      List.pairwise_reverse.mpr (sorted _ _ _)
    rcases first order e (memX on) (decide_eq_true on) with eq|lt'
    · subst w; omega
    · omega

theorem variation {a : Offer} (e : target s c a u = (v,true)) :
    Clean s c a.owner (if a.owner.within v then v else parent v) := by
  unfold target at e
  dsimp only at e
  split at e
  · cases l : left? s c a.owner u with
    | some b =>
      simp [l] at e
      subst b
      rw [if_pos (left l).1]
      exact (left l).2
    | none =>
      cases r : right? s c a.owner u with
      | none => simp [l,r] at e
      | some b =>
        simp [l,r] at e
        subst b
        rw [if_neg (right l r).1]
        exact (right l r).2
  · simp at e


end Balance_Game.Exclusive
