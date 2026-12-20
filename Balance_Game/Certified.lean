import Balance_Game.Timeline
import Balance_Game.Flow
import Balance_Game.FundingProof

namespace Balance_Game.Replay
set_option exponentiation.threshold 1024
open Balance_Game.Balance Balance_Game.Funding Balance_Game.Price Balance_Game.Decision Balance_Game.Turnover Balance_Game.Variation
open Balance_Game.Balance.Op

def trace (l : List Turn) : Accounts.Table :=
  ⟨fun u n => (atTime l n).site u, fun v n => (atTime l n).mark v⟩

structure ReadyLog (l : List Turn) : Prop where
  synced : Synced l
  good : ∀ a ∈ l, Good a
  earlier : l.Pairwise Earlier

namespace ReadyLog
variable {l : List Turn} (h : ReadyLog l)
include h

theorem item {i : Nat} (hi : i < l.length) : Good (atTime l i) := by
  rw [atTime, dif_pos hi]
  exact h.good _ (List.getElem_mem hi)

theorem seq {i j : Nat} (ij : i < j) (lt : j < l.length) :
    Earlier (atTime l i) (atTime l j) := by
  have hi := Nat.lt_trans ij lt
  unfold atTime
  rw [dif_pos hi,dif_pos lt]
  exact (List.pairwise_iff_getElem.mp h.earlier) i j hi lt ij

theorem recorded : Accounts.Recorded (inputs l) l.length (trace l) := by
  constructor
  · exact fun i hi v => (atTime l i).siteStep (h.item hi).sparse v
  · exact fun i _ v => (atTime l i).markStep v
  · exact fun u i hi => (atTime l i).siteLocal (h.item hi).prefixOk (h.item hi).sparse u
  · intro u i j ij lt x y oi oj
    have ha := h.item (Nat.lt_trans ij lt)
    have hb := h.item lt
    obtain ⟨mid,d,eq,inside⟩ := h.seq ij lt
    apply (atTime l i).sitePairs (atTime l j) ha.sparse hb.sparse hb.prefixOk eq inside u x y oi oj
    intro av yd live site gt
    exact comparePrice ha hb eq av yd gt (Exclusive.site live site)
  · intro v i hi e eq
    rw [h.synced i hi]
    exact (atTime l i).markLocal (h.item hi).sparse ((h.item hi).nn _) eq
  · intro v i j ij lt
    exact mark_pair (h.item (Nat.lt_trans ij lt)) (h.item lt) (h.seq ij lt) v

theorem valid : Valid (inputs l) (fun i => (atTime l i).outgoing)
    (fun i => (atTime l i).incoming) (fun i => (atTime l i).inside) l.length := by
  constructor
  · exact fun i _ v => (atTime l i).debit_nn v
  · exact h.recorded.siteBound
  · exact h.recorded.variationBound
  · exact fun i _ v => Flow.internalNonneg _ _ v (atTime l i).recipients
  · exact fun i _ v => (atTime l i).out_nn v
  · exact fun i _ v => (atTime l i).in_nn v
  · exact fun i hi => (atTime l i).cross_bound (h.item hi).sparse
  · intro i hi v
    rw [h.synced i hi]
    exact (atTime l i).no_exports (h.item hi).sparse v
  · intro i hi v
    rw [h.synced i hi]
    simp only [inputs,Turn.input,Turn.outgoing,Turn.inside]
    exact Flow.sends (atTime l i).s (atTime l i).d.owner v (atTime l i).recipients ((atTime l i).size (h.item hi).sparse)
  · intro i hi v
    rw [h.synced i hi]
    unfold inputs
    rw [Turn.joined]
    exact Flow.receives (atTime l i).s (atTime l i).d.owner v (atTime l i).recipients

end ReadyLog

theorem pending {h : List Op} {x : Nat} (prev : Settled pick h) (sel : Sparse h x) :
    ReadyLog (log h ++ [plan h x]) := by
  have logOk := booked prev
  constructor
  · exact extend_sync (syncLog h) (stateOf h)
  · intro a ha
    rcases List.mem_append.mp ha with m|m
    · exact logOk.good a m
    rw [List.mem_singleton.mp m]
    exact ⟨prev,sel,rfl,rfl⟩
  · refine List.pairwise_append.mpr ⟨logOk.earlier,by simp,?_⟩
    intro a ha b hb
    rw [List.mem_singleton.mp hb]
    exact logOk.paid a ha

end Balance_Game.Replay
