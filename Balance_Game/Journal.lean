import Balance_Game.Timing
import Balance_Game.Growth
import Balance_Game.MarkLog

namespace Balance_Game.Replay
open Balance_Game.Balance Balance_Game.Funding Balance_Game.Price Balance_Game.Decision Balance_Game.Turnover Balance_Game.Variation
open Balance_Game.Balance.Op

structure Good (a : Turn) : Prop where
  prefixOk : Settled pick a.h
  sparse : Sparse a.h a.x
  state : a.s = now a.h
  base : a.cut = now (trim a.x a.h)

def Before (a : Turn) (h : List Op) :=
  ∃ mid d, h = mid ++ pay a.x d :: a.h ∧ a.d.dest.has d

def Earlier (a b : Turn) := Before a b.h

theorem prior {a : Turn} {h : List Op} (e : Before a h) (o : Op) : Before a (o :: h) := by
  obtain ⟨mid,d,rfl,w⟩ := e
  exact ⟨o :: mid,d,rfl,w⟩

structure Booked (h : List Op) : Prop where
  good : ∀ a ∈ log h, Good a
  earlier : (log h).Pairwise Earlier
  paid : ∀ a ∈ log h, Before a h

theorem booked {h : List Op} (p : Settled pick h) : Booked h := by
  induction p with
  | nil => exact ⟨by simp [log],by simp [log],by simp [log]⟩
  | rel _ _ ih => exact ⟨ih.good,ih.earlier,fun a m => prior (ih.paid a m) _⟩
  | @answer h x d prev high _ _ inside _ ih =>
    cases e : dense? h x with
    | some v =>
      have eq : log (pay x d :: h) = log h := by simp [log,e]
      constructor <;> rw [eq]
      · exact ih.good
      · exact ih.earlier
      · exact fun a m => prior (ih.paid a m) _
    | none =>
      have eq : log (pay x d :: h) = log h ++ [plan h x] := by simp [log,e]
      have ss := sparse_condition prev high e
      rw [destination ss e] at inside
      constructor <;> rw [eq]
      · intro a mem
        rcases List.mem_append.mp mem with m|m
        · exact ih.good _ m
        rw [List.mem_singleton.mp m]
        exact ⟨prev,ss,rfl,rfl⟩
      · apply List.pairwise_append.mpr
        refine ⟨ih.earlier,by simp,?_⟩
        intro a m b mb
        rw [List.mem_singleton.mp mb]
        exact ih.paid _ m
      · intro a mem
        rcases List.mem_append.mp mem with m|m
        · exact prior (ih.paid a m) _
        rw [List.mem_singleton.mp m]
        exact ⟨[],d,rfl,inside⟩

private theorem divDouble {p q l : Rat} (gt : 2 * p < q) (pos : 0 < l) :
    2 * (p / l) ≤ q / l := by
  rw [← Rat.not_lt, Rat.div_lt_iff pos, Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt pos),
    Rat.not_lt]
  exact Rat.le_of_lt gt

variable {a b : Turn}

theorem Good.nn (h : Good a) (v : Node) : 0 ≤ (a.cut v).variation := by
  rw [h.base]; exact variation_nn _ _

theorem comparePrice (ha : Good a) (hb : Good b) {mid : List Op} {d : Nat}
    (eq : b.h = mid ++ pay a.x d :: a.h) (av : Avoid b.x mid) (lt : b.x < d)
    (gt : 2 * price a.s a.m.owner < price a.s b.m.owner)
    {r : Node} (clean : Exclusive.Clean b.s b.cut b.m.owner r) :
    PriceUpdate (price a.s a.m.owner / product a.s r) (price b.s b.m.owner / product b.s r) := by
  apply Growth.update a.s b.s b.m.owner r _ (divDouble gt (product_pos _ _))
  intro v sep
  apply close _ _ (clean v sep)
  · rw [ha.state,hb.state,eq,← List.singleton_append,← List.append_assoc]
    exact span _ _ _
  · rw [hb.base,ha.state,eq,avoids lt av]
    exact trim_le _ _ _


private theorem exceeds {a b c r i : Rat} (nn : 0 ≤ r)
    (lo : i ≤ r*a) (hi : r*b < i+1) (mark : 1 ≤ r*(b-c)) : ¬a ≤ c := by
  intro le
  have := Rat.mul_le_mul_of_nonneg_left le nn
  grind

theorem mark_pair (ha : Good a) (hb : Good b) (prev : Earlier a b)
    (v : Node) (p q : Variation.Event) (hp : a.mark v = some p) (hq : b.mark v = some q) :
    Event.Follows q p := by
  obtain ⟨mid,d,eq,payIn⟩ := prev
  obtain ⟨u,_,ru,rfl⟩ := a.markInfo hp
  obtain ⟨z,_,rz,rfl⟩ := b.markInfo hq
  have split : (a.s v).variation ≤ (b.cut v).variation ∨ b.x < d ∧ Avoid b.x mid := by
    rw [ha.state,hb.base,eq]
    exact cutoff
  have A := a.choices ha.sparse
  have B := b.choices hb.sparse
  constructor
  · exact split.imp_right (fun h => ordered A.served hb.sparse B.minMem payIn h.1)
  · intro idx test left right
    have lo := (a.indexBounds v u (ha.nn _) (a.markPath ru).2.2).1
    have hi := (b.indexBounds v z (hb.nn _) (b.markPath rz).2.2).2
    rw [idx] at lo
    obtain ⟨lt,av⟩ := split.resolve_left (exceeds (scale_nn _) lo hi (b.markPath rz).2.2)
    have gt := double_price ha.sparse A B.minMem left right
    have same : (a.m.owner.within v) = (b.m.owner.within v) := by
      simp only [Turn.entry,decide_eq_decide] at test
      exact propext test
    change PriceUpdate (a.markRatio v) (b.markRatio v)
    unfold Turn.markRatio
    simp only [same]
    exact comparePrice ha hb eq av lt gt (Exclusive.variation rz)


end Balance_Game.Replay
