import Balance_Game.Replay
import Balance_Game.Exclusive

namespace Balance_Game.Replay
open Balance_Game.Balance Balance_Game.Funding Balance_Game.Price Balance_Game.Decision Balance_Game.Turnover Balance_Game.Variation
open Balance_Game.Balance.Op

def Between (a b : State) (v : Node) :=
  (a v).variation ≤ (b v).variation ∧
  mult a v - mult b v ≤ (b v).variation - (a v).variation ∧
  mult b v - mult a v ≤ (b v).variation - (a v).variation

private theorem triangle {a b c f g k : Rat} (hab : a ≤ b ∧ f-g ≤ b-a ∧ g-f ≤ b-a)
    (e : c = b + absR (k-g)) : a ≤ c ∧ f-k ≤ c-a ∧ k-f ≤ c-a := by
  have := absR_lower (k-g)
  have := absR_upper (k-g)
  have := absR_nonneg (k-g)
  grind

theorem extend {a b : State} {v : Node} (h : Between a b v) (i : Input) :
    Between a (step b i) v := by
  apply triangle h
  simp only [mult,step_spec b i v,adjust]

theorem span (h p : List Op) (v : Node) : Between (now h) (now (p ++ h)) v := by
  induction p with
  | nil =>
    exact (fun (a f : Rat) => show a ≤ a ∧ f-f ≤ a-a ∧ f-f ≤ a-a by grind) _ _
  | cons op p ih =>
    cases op with
    | release a => rw [List.cons_append, now]; exact ih
    | pay x d =>
      rw [List.cons_append,now]
      split
      · exact ih
      · exact extend ih _

theorem trim_le (y : Nat) (h : List Op) (v : Node) :
    (now (trim y h) v).variation ≤ (now h v).variation := by
  obtain ⟨m,e⟩ := suffix y h
  exact (congrArg (fun a => (now a v).variation) e.symm) ▸ (span (trim y h) m v).1

theorem variation_nn (h : List Op) (v : Node) : 0 ≤ (now h v).variation := by
  have h' := (span [] h v).1
  rw [now,List.append_nil] at h'
  exact h'

theorem cutoff {h mid : List Op} {d x y : Nat} {v : Node} :
    (now h v).variation ≤ (now (trim y (mid ++ pay x d :: h)) v).variation ∨
    y < d ∧ Avoid y mid := by
  induction mid with
  | nil =>
    by_cases le : d ≤ y
    · left
      simp only [List.nil_append,trim,if_pos le]
      exact (span h [pay x d] v).1
    · exact .inr ⟨by omega,trivial⟩
  | cons op mid ih =>
    cases op with
    | release a => exact ih
    | pay z b =>
      by_cases le : b ≤ y
      · left
        simp only [List.cons_append,trim,if_pos le]
        have h1 := (span h (pay z b :: mid ++ [pay x d]) v).1
        simpa using h1
      · simp only [List.cons_append,trim,if_neg le,Avoid]
        rcases ih with a|⟨a,b⟩
        · exact .inl a
        · exact .inr ⟨a,by omega,b⟩

theorem avoids {h mid : List Op} {d x y : Nat} (yd : y < d) (av : Avoid y mid) :
    trim y (mid ++ pay x d :: h) = trim y h := by
  induction mid with
  | nil => simp [trim,Nat.not_le.mpr yd]
  | cons op mid ih =>
    cases op with
    | release a => exact ih av
    | pay z b =>
      rw [List.cons_append,trim,if_neg (Nat.not_le.mpr av.1)]
      exact ih av.2


theorem scale_nn (h : Nat) : 0 ≤ scale h :=
  Rat.mul_nonneg (by decide) (square _)

private theorem scaled {a b c r f g : Rat}
    (nn : 0 ≤ r) (ca : c ≤ a) (fg : f-g ≤ b-a) (gf : g-f ≤ b-a) (nm : ¬1 ≤ r*(b-c)) :
    r*(f-g) ≤ 1 ∧ r*(g-f) ≤ 1 := by
  have := Rat.mul_le_mul_of_nonneg_left (show f-g ≤ b-c by grind) nn
  have := Rat.mul_le_mul_of_nonneg_left (show g-f ≤ b-c by grind) nn
  grind

theorem close {a b c : State} {v : Node} (h : Between a b v)
    (ca : (c v).variation ≤ (a v).variation) (nm : ¬marked b c v) :
    scale v.ht * (mult a v - mult b v) ≤ 1 ∧ scale v.ht * (mult b v - mult a v) ≤ 1 :=
  scaled (scale_nn _) ca h.2.1 h.2.2 nm


end Balance_Game.Replay
