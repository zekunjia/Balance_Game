import Balance_Game.Turn
import Balance_Game.Turnover

/-! A history is newest first. For the multiplier calculation only sparse
requests are entered into the chronological journal; the cut, in contrast,
is taken at the last qualifying payment, sparse or not. -/
namespace Balance_Game.Replay
open Balance_Game.Balance Balance_Game.Funding Balance_Game.Price Balance_Game.Decision Balance_Game.Turnover
open Balance_Game.Balance.Op

def trim (y : Nat) : List Op → List Op
  | [] => []
  | release _ :: h => trim y h
  | pay x d :: h => if d ≤ y then pay x d :: h else trim y h

theorem suffix (y : Nat) (h : List Op) : ∃ m, h = m ++ trim y h := by
  induction h with
  | nil => exact ⟨[],rfl⟩
  | cons op h ih =>
    obtain ⟨m,e⟩ := ih
    cases op with
    | release a => exact ⟨release a :: m,congrArg (release a :: ·) e⟩
    | pay x d =>
      by_cases le : d ≤ y
      · exact ⟨[],by simp [trim,le]⟩
      · exact ⟨pay x d :: m, by simp only [trim,if_neg le,List.cons_append]; exact congrArg _ e⟩

theorem length_trim (y : Nat) (h : List Op) : (trim y h).length ≤ h.length := by
  obtain ⟨m,e⟩ := suffix y h
  have := congrArg List.length e
  rw [List.length_append] at this
  omega

def now (h : List Op) : State :=
  match h with
  | [] => initial
  | release _ :: p => now p
  | pay x _ :: p =>
    if (dense? p x).isSome then now p
    else step (now p) (Turn.mk p x (now p) (now (trim x p))).input
termination_by h.length
decreasing_by all_goals simp <;> exact Nat.lt_succ_of_le (length_trim _ _)

def plan (h : List Op) (x : Nat) := Turn.mk h x (now h) (now (trim x h))
def route : Route := fun h x => (plan h x).dispatch
def pick : Select := choose route

def log : List Op → List Turn
  | [] => []
  | release _ :: h => log h
  | pay x _ :: h =>
    if (dense? h x).isSome then log h else log h ++ [plan h x]

theorem counts (h : List Op) (v : Node) (ok : Settled pick h) :
    (now h v).count = uses pick (owner route) h v := by
  induction ok with
  | nil => rw [now]; rfl
  | rel _ _ ih => rw [now]; exact ih
  | @answer h x d prev high _ _ _ _ ih =>
    rw [now,uses]
    cases e : dense? h x with
    | some _ => simp only [pick,choose,e,Option.isSome,if_true]; simp [pick] at ih; simp [ih]
    | none =>
      have sel := sparse_condition prev high e
      have norm := normalize_offer ((plan h x).choices sel).served
      change normalize (inner h x) (route h x) = (route h x) at norm
      simp only [Option.isSome, Bool.false_eq_true, if_false]
      rw [step_spec]
      simp only [adjust,ih,pick,choose,e,owner,norm,true_and]
      rfl

theorem destination {h : List Op} {x : Nat} (sel : Sparse h x) (e : dense? h x = none) :
    (pick h x).1 = (plan h x).d.dest := by
  unfold pick choose
  rw [e]
  exact congrArg Prod.fst (normalize_offer ((plan h x).choices sel).served)

end Balance_Game.Replay
