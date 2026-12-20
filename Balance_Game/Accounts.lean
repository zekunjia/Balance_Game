import Balance_Game.Variation
import Balance_Game.FundingState

/-! Bridge §4 → §5. The table is a log of the actual input to each
account. One site takes at most one charge at a request. All transfers to
a given variation account in one request are combined into one row.
No cumulative charge bounds occur among the hypotheses. -/
namespace Balance_Game.Accounts

open Balance_Game.Variation Balance_Game.Funding
open Balance_Game.Balance (Node)

def block (u : Node) : Forest.Block := ⟨u.ht,u.idx⟩

def sites (v : Node) : List Nat :=
  if v.ht = 0 then List.range' v.lo (v.hi-v.lo) else []

theorem site_mem {v : Node} {u : Nat} : u ∈ sites v ↔ v.ht = 0 ∧ v.has u := by
  unfold sites
  split
  · rw [List.mem_range'_1]
    unfold Balance.Node.has
    omega
  · simp [*]

theorem site_count (v : Node) : (sites v).length ≤ 2 * Balance.B := by
  by_cases eq : v.ht = 0
  · simp [sites,eq,v.span,Balance.width]
  · simp [sites,eq]

def rows {α : Type} (a : Nat → Option α) : Nat → List α
  | 0 => []
  | n+1 => (a n).toList ++ rows a n

theorem mem_rows {α : Type} {a : Nat → Option α} {e : α} {n : Nat} :
    e ∈ rows a n ↔ ∃ i < n, a i = some e := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    rw [rows,List.mem_append,ih]
    simp only [Option.mem_toList]
    constructor
    · rintro (now|⟨i,hi,mem⟩)
      · exact ⟨n,by omega,now⟩
      · exact ⟨i,by omega,mem⟩
    · rintro ⟨i,hi,mem⟩
      by_cases eq : i = n
      · exact .inl (eq ▸ mem)
      · exact .inr ⟨i,by omega,mem⟩

theorem pairs {α : Type} {a : Nat → Option α} {n : Nat} {p : α → α → Prop}
    (ordered : ∀ i j, i < j → j < n → ∀ x y, a i = some x → a j = some y → p y x) :
    (rows a n).Pairwise p := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    have old := ih fun i j ij jn => ordered i j ij (by omega)
    rw [rows]
    cases eq : a n with
    | none => exact old
    | some y =>
      refine List.pairwise_cons.mpr ⟨?_,old⟩
      intro x hx
      obtain ⟨i,hi,mem⟩ := mem_rows.mp hx
      exact ordered i n hi (by omega) x y mem eq

def cost {α : Type} (amount : α → Rat) (row : Option α) := (row.map amount).getD 0

theorem incr {α : Type} (a : Nat → Option α) (amount : α → Rat) (n : Nat) :
    ((rows a (n+1)).map amount).sum = ((rows a n).map amount).sum + cost amount (a n) := by
  rw [rows]
  cases a n <;> simp [cost] <;> grind

structure Table where
  site : Nat → Nat → Option SiteUse
  mark : Node → Nat → Option Event

structure Recorded (I : Nat → Input) (N : Nat) (t : Table) : Prop where
  siteStep : ∀ i, i < N → ∀ v, (I i).site v =
    ((sites v).map fun u => cost SiteUse.amount (t.site u i)).sum
  markStep : ∀ i, i < N → ∀ v, (I i).charge v = cost Event.amount (t.mark v i)
  siteLocal : ∀ u i, i < N → ∀ e, t.site u i = some e → e.Local u
  sitePairs : ∀ u i j, i < j → j < N → ∀ x y,
    t.site u i = some x → t.site u j = some y → SiteUse.Follows u y x
  markLocal : ∀ v i, i < N → ∀ e, t.mark v i = some e →
    e.Local (block v) (process I i v).variation
  markPairs : ∀ v i j, i < j → j < N → ∀ x y,
    t.mark v i = some x → t.mark v j = some y → Event.Follows y x


variable {I : Nat → Input} {N n : Nat} {t : Table}

theorem monotone_variation (I : Nat → Input) (v : Node) (n : Nat) :
    (process I n v).variation ≤ (process I (n+1) v).variation := by
  rw [process,step_spec]
  simp only [adjust]
  exact (fun (x y : Rat) => show x ≤ x + absR y by have := absR_nonneg y; grind) _ _

theorem variation_le {i n : Nat} (I : Nat → Input) (v : Node) (h : i ≤ n) :
    (process I i v).variation ≤ (process I n v).variation := by
  induction h with
  | refl => exact Rat.le_refl
  | step _ ih => exact Rat.le_trans ih (monotone_variation I v _)

private theorem sum_add (p q : Nat → Rat) (xs : List Nat) :
    (xs.map fun u => p u + q u).sum = (xs.map p).sum + (xs.map q).sum := by
  induction xs with
  | nil => simp; grind
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih]; grind

theorem Recorded.siteSum (r : Recorded I N t) (n : Nat) (le : n ≤ N) (v : Node) :
    (process I n v).site =
      ((sites v).map fun u => ((rows (t.site u) n).map SiteUse.amount).sum).sum := by
  induction n with
  | zero =>
    simp only [process,initial,rows,List.map_nil,List.sum_nil]
    generalize sites v = xs
    induction xs with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons,List.sum_cons,← ih,Rat.zero_add]
  | succ n ih =>
    rw [process,step_spec]
    simp only [adjust, incr, sum_add]
    rw [ih (by omega),r.siteStep n le]

theorem Recorded.markSum (r : Recorded I N t) (n : Nat) (le : n ≤ N) (v : Node) :
    (process I n v).spent = charge (rows (t.mark v) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [process,step_spec]
    simp only [adjust, charge, incr]
    rw [ih (by omega),r.markStep n le]
    rfl

theorem Recorded.siteBound (r : Recorded I N t) (n : Nat) (le : n ≤ N) (v : Node) :
    (process I n v).site ≤ principal v := by
  rw [r.siteSum n le]
  by_cases ht : v.ht = 0
  · have eq : principal v = 2 * (Balance.B : Rat) := by
      simp [principal,ht,P,Rat.natCast_mul]
    rw [eq]
    apply leaf_bound (fun u => rows (t.site u) n) (site_count v)
    · intro u _ e mem
      obtain ⟨i,hi,x⟩ := mem_rows.mp mem
      exact r.siteLocal u i (by omega) e x
    · intro u _
      exact pairs fun i j ij jn => r.sitePairs u i j ij (by omega)
  · simp [sites, ht, principal, Rat.le_refl]

theorem Recorded.variationBound (r : Recorded I N t) (n : Nat) (lt : n < N) (v : Node) :
    (process I (n+1) v).spent ≤ (T v.ht : Rat) * (process I n v).variation := by
  rw [r.markSum _ lt]
  apply variation_bound (v:=block v) (V:=(process I n v).variation)
  · exact variation_le (i:=0) I v (Nat.zero_le n)
  · intro e mem
    obtain ⟨i,hi,x⟩ := mem_rows.mp mem
    have loc := r.markLocal v i (by omega) e x
    exact { loc with upto := Rat.le_trans loc.upto (variation_le I v (by omega)) }
  · exact pairs fun i j ij jn => r.markPairs v i j ij (by omega)

end Balance_Game.Accounts
