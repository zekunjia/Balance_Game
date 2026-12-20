import Balance_Game.Journal
import Balance_Game.Sites

namespace Balance_Game.Replay
open Balance_Game.Balance Balance_Game.Funding Balance_Game.Price Balance_Game.Decision Balance_Game.Turnover Balance_Game.Variation
open Balance_Game.Balance.Op

def atTime (l : List Turn) (n : Nat) : Turn :=
  if h : n < l.length then l[n] else plan [] 0
def inputs (l : List Turn) (n : Nat) := (atTime l n).input

theorem snoc_left {l : List Turn} {a : Turn} {i : Nat} (lt : i < l.length) :
    atTime (l ++ [a]) i = atTime l i := by
  unfold atTime
  rw [dif_pos (by simp; omega),dif_pos lt,List.getElem_append_left lt]

theorem snoc_right (l : List Turn) (a : Turn) : atTime (l ++ [a]) l.length = a := by
  unfold atTime
  rw [dif_pos (by simp), List.getElem_append_right (Nat.le_refl _)]
  simp

theorem stable (l : List Turn) (a : Turn) (i : Nat) (le : i ≤ l.length) :
    process (inputs (l ++ [a])) i = process (inputs l) i := by
  induction i with
  | zero => rw [process,process]
  | succ n ih =>
    rw [process,process,ih (by omega)]
    simp only [inputs,snoc_left (a:=a) (l:=l) (i:=n) le]

theorem last (l : List Turn) (a : Turn) :
    process (inputs (l ++ [a])) (l ++ [a]).length =
      step (process (inputs l) l.length) a.input := by
  rw [List.length_append,List.length_singleton,process,stable _ _ _ (Nat.le_refl _)]
  simp only [inputs,snoc_right]

theorem stateOf (h : List Op) :
    process (inputs (log h)) (log h).length = now h := by
  induction h with
  | nil => rw [now]; rfl
  | cons o h ih =>
    cases o with
    | release a => rw [now]; exact ih
    | pay x d =>
      rw [now,log]
      split
      · exact ih
      · rw [last,ih]; rfl

def Synced (l : List Turn) :=
  ∀ n, n < l.length → process (inputs l) n = (atTime l n).s

theorem extend_sync {l : List Turn} {a : Turn} (syn : Synced l)
    (tail : process (inputs l) l.length = a.s) : Synced (l ++ [a]) := by
  intro n hn
  rw [List.length_append,List.length_singleton] at hn
  rw [stable _ _ _ (Nat.le_of_lt_succ hn)]
  by_cases lt : n < l.length
  · rw [snoc_left lt,syn n lt]
  · rw [show n = l.length by omega,snoc_right,tail]

theorem syncLog (h : List Op) : Synced (log h) := by
  induction h with
  | nil => intro n hn; simp [log] at hn
  | cons o h ih =>
    cases o with
    | release a => exact ih
    | pay x d =>
      rw [log]
      split
      · exact ih
      exact extend_sync ih (stateOf h)

end Balance_Game.Replay
