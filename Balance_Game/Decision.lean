import Balance_Game.Price
import Balance_Game.Options

namespace Balance_Game.Decision
open Balance_Game.Balance Balance_Game.Funding Balance_Game.Price

def scan (cost : Offer → Rat) (z : Offer) : List Offer → Offer
  | [] => z
  | a :: t => let b := scan cost z t; if cost a ≤ cost b then a else b

theorem scan_spec (c : Offer → Rat) (z : Offer) (xs : List Offer) :
    scan c z xs ∈ z :: xs ∧ ∀ a ∈ z :: xs, c (scan c z xs) ≤ c a := by
  induction xs with
  | nil => simp [scan,Rat.le_refl]
  | cons x t ih =>
    obtain ⟨mem,least⟩ := ih
    rw [scan]
    split
    · rename_i e
      refine ⟨by simp, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact Rat.le_trans e (least _ (by simp))
      rcases List.mem_cons.mp ha with rfl|ha
      · exact Rat.le_refl
      exact Rat.le_trans e (least _ (List.mem_cons_of_mem _ ha))
    · rename_i e
      constructor
      · simp only [List.mem_cons] at *
        grind
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact least _ (by simp)
        rcases List.mem_cons.mp ha with rfl|ha
        · exact Rat.le_total.resolve_left e
        exact least _ (List.mem_cons_of_mem _ ha)

def best (c : Offer → Rat) (xs : List Offer) := scan c (xs.headD default) xs

theorem best_spec (c : Offer → Rat) {xs : List Offer} (h : xs ≠ []) :
    best c xs ∈ xs ∧ ∀ a ∈ xs, c (best c xs) ≤ c a := by
  obtain ⟨m,l⟩ := scan_spec c (xs.headD default) xs
  refine ⟨?_,fun a ha => l a (by simp [ha])⟩
  rcases List.mem_cons.mp m with e | t
  · unfold best; rw [e]; cases xs <;> simp_all
  exact t

def low (s : State) (xs : List Offer) := best (fun o => price s o.owner) xs

def pool (s : State) (xs : List Offer) :=
  xs.filter fun o => decide (price s o.owner ≤ 2 * price s (low s xs).owner)

def serve (s : State) (xs : List Offer) := best (fun o => o.support.hi) (pool s xs)

structure Selected (s : State) (xs : List Offer) (m d : Offer) : Prop where
  minMem : m ∈ xs
  served : d ∈ xs
  least : ∀ a ∈ xs, price s m.owner ≤ price s a.owner
  cheap : price s d.owner ≤ 2 * price s m.owner
  early : ∀ a ∈ xs, price s a.owner ≤ 2 * price s m.owner → d.support.hi ≤ a.support.hi

private theorem twice {a : Rat} (h : 0 < a) : a ≤ 2 * a := by grind

theorem selected (s : State) {xs : List Offer} (h : xs ≠ []) :
    Selected s xs (low s xs) (serve s xs) := by
  obtain ⟨mem,l⟩ := best_spec (fun o => price s o.owner) h
  have ins : low s xs ∈ pool s xs := List.mem_filter.mpr
    ⟨mem, decide_eq_true (twice (price_pos _ _))⟩
  have ne := List.ne_nil_of_mem ins
  obtain ⟨m,a⟩ := best_spec (fun o => (o.support.hi : Rat)) ne
  obtain ⟨mx,mle⟩ := List.mem_filter.mp m
  exact ⟨mem,mx,l,of_decide_eq_true mle,fun b hb e =>
    Rat.natCast_le_natCast.mp (a b (List.mem_filter.mpr ⟨hb,decide_eq_true e⟩))⟩

end Balance_Game.Decision
