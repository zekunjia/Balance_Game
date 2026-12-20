import Balance_Game.Parameters
import Balance_Game.Rooms

/-! Height-indexed children, finite summation, and counting every endpoint
debit in the subtree containing its payer. -/
namespace Balance_Game.Tree
open Balance_Game.Forest Balance_Game.Rooms Balance_Game.Rank

theorem rat_le_eq {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl

theorem tsum_mono {f g : Nat → Rat} {n} (h : ∀ j, j < n → f j ≤ g j) :
    total f n ≤ total g n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    rw [total,total]
    have := ih (fun i l => h i (by omega))
    have := h n (by omega)
    grind

theorem tsum_at {f g : Nat → Rat} {n j : Nat} {a : Rat} (hj : j < n)
    (he : g j = f j + a) (h : ∀ i, i < n → i ≠ j → g i = f i) :
    total g n = total f n + a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total,total]
    by_cases e : n = j
    · have lo := tsum_mono (n:=n) (g:=g) (f:=f) (fun i l => rat_le_eq (h i (by omega) (by omega)).symm)
      have hi := tsum_mono (n:=n) (f:=g) (g:=f) (fun i l => rat_le_eq (h i (by omega) (by omega)))
      subst n; grind
    · have := ih (by omega) (fun i l => h i (by omega))
      rw [h n (by omega) e]
      grind

theorem tsum_gain {f g : Nat → Rat} {n j : Nat} (hj : j < n)
    (he : f j + 1 ≤ g j) (h : ∀ i, i < n → f i ≤ g i) :
    total f n + 1 ≤ total g n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total,total]
    have hs : ∀ i, i < n → f i ≤ g i := fun i l => h i (by omega)
    by_cases e : n = j
    · have := tsum_mono hs; subst n; grind
    · have := ih (by omega) hs
      have := h n (by omega)
      grind

open Classical in
noncomputable def kid (v : Block) (j : Nat) : Block :=
  if h : ∃ w, Child v w ∧ w.h = j then h.choose else ⟨j,0⟩

theorem kid_height (v : Block) (j : Nat) : (kid v j).h = j := by
  unfold kid
  split
  · rename_i h; exact h.choose_spec.2
  · rfl

theorem kid_eq {v w : Block} (h : Child v w) : kid v w.h = w := by
  have e : ∃ u, Child v u ∧ u.h = w.h := ⟨w,h,rfl⟩
  rw [kid, dif_pos e]
  exact Child.same_height e.choose_spec.1 h e.choose_spec.2

open Classical in
noncomputable def item (f : Block → Rat) (v : Block) (j : Nat) :=
  if Child v (kid v j) then f (kid v j) else 0

noncomputable def kidsum (f : Block → Rat) (v : Block) := total (item f v) v.h

theorem here {v w : Block} (f : Block → Rat) (c : Child v w) :
    item f v w.h = f w := by
  unfold item
  rw [if_pos (show Child v (kid v w.h) by rw [kid_eq c]; exact c), kid_eq c]

theorem mono_kids {f g : Block → Rat} {v : Block}
    (less : ∀ w, Child v w → f w ≤ g w) : kidsum f v ≤ kidsum g v := by
  apply tsum_mono
  intro j _
  unfold item
  split
  · exact less _ (by assumption)
  · exact Rat.le_refl

theorem kids_nonneg {f : Block → Rat} {v : Block} (hp : ∀ w, Child v w → 0 ≤ f w) :
    0 ≤ kidsum f v := by
  have : ∀ n, total (fun _ => 0) n = 0 := by
    intro n; induction n <;> simp_all [total] <;> grind
  rw [← this v.h]
  apply tsum_mono
  intro j _
  unfold item
  split
  · exact hp _ (by assumption)
  · exact Rat.le_refl

theorem kids_delta {f g : Block → Rat} {v w : Block}
    (ch : Child v w) (eq : ∀ u, Child v u → u ≠ w → g u = f u) :
    kidsum g v = kidsum f v + (g w - f w) := by
  apply tsum_at ch.1
  · rw [here _ ch, here _ ch]
    grind
  intro j _ ne
  unfold item
  split
  · exact eq _ (by assumption) (by intro e; exact ne ((kid_height _ _).symm.trans (congrArg Block.h e)))
  · rfl

noncomputable def accum (d : Ledger) : Nat → Block → Rat
  | 0, _ => 0
  | n+1, v => (d v : Rat) + kidsum (accum d n) v

noncomputable def mass (d : Ledger) (v : Block) := accum d (v.h+1) v

theorem stable (d : Ledger) (n : Nat) (v : Block) (h : v.h < n) :
    accum d n v = mass d v := by
  induction n using Nat.strongRecOn generalizing v with
  | ind n ih =>
    cases n with
    | zero => omega
    | succ n =>
      have a (m : Nat) (hm : v.h ≤ m) (b : m ≤ n) :
          kidsum (accum d m) v = kidsum (mass d) v := by
        have goal : item (accum d m) v = item (mass d) v := by
          funext j; unfold item
          split
          · rename_i ch
            have cg := ch.1
            exact ih m (by omega) _ (by omega)
          · rfl
        unfold kidsum
        rw [goal]
      unfold mass
      rw [accum, accum, a n (by omega) (by omega), a v.h (by omega) (by omega)]

theorem mass_eq (d : Ledger) (v : Block) :
    mass d v = (d v : Rat) + kidsum (mass d) v := by
  rw [← stable d (v.h+1) v (by omega),accum]
  have goal : item (accum d v.h) v = item (mass d) v := by
    funext j; unfold item
    split
    · rename_i ch; exact stable d v.h _ ch.1
    · rfl
  unfold kidsum; rw [goal]

theorem mass_mono {d e : Ledger} (le : ∀ a, d a ≤ e a) (v : Block) :
    mass d v ≤ mass e v := by
  rw [← stable d (v.h+1) v (by omega),← stable e (v.h+1) v (by omega)]
  generalize v.h+1 = n
  induction n generalizing v with
  | zero => exact Rat.le_refl
  | succ n ih =>
    rw [accum,accum]
    have h1 := Rat.natCast_le_natCast.mpr (le v)
    have h2 := mono_kids (v:=v) (f:=accum d n) (g:=accum e n) (fun w _ => ih w)
    grind

theorem gain {d e : Ledger} (le : ∀ a, d a ≤ e a) {u v : Block}
    (p : Path u v) (h : d v + 1 ≤ e v) : mass d u + 1 ≤ mass e u := by
  induction p with
  | refl v =>
    rw [mass_eq d, mass_eq e]
    have hh := Rat.natCast_le_natCast.mpr h
    rw [Rat.natCast_add] at hh
    have := mono_kids (v:=v) (f:=mass d) (g:=mass e) (fun w _ => mass_mono le w)
    grind
  | @down u w v ch _ ih =>
    have m := mass_mono le
    have ts : kidsum (mass d) u + 1 ≤ kidsum (mass e) u := by
      apply tsum_gain ch.1
      · rw [here _ ch, here _ ch]; exact ih h
      · intro j _; unfold item; split; exact m _; exact Rat.le_refl
    rw [mass_eq d, mass_eq e]
    have := Rat.natCast_le_natCast.mpr (le u)
    grind

noncomputable def smallMass (d : Ledger) (v : Block) :=
  kidsum (fun w => if Small v.h w.h then mass d w else 0) v

theorem small_mono {d e : Ledger} (le : ∀ a, d a ≤ e a) (v : Block) :
    smallMass d v ≤ smallMass e v := by
  apply mono_kids
  intro w _
  split
  · exact mass_mono le w
  · exact Rat.le_refl

theorem small_gain {d e : Ledger} (le : ∀ a, d a ≤ e a) {u w v : Block}
    (ch : Child u w) (sm : Small u.h w.h) (p : Path w v) (h : d v + 1 ≤ e v) :
    smallMass d u + 1 ≤ smallMass e u := by
  apply tsum_gain ch.1
  · rw [here _ ch, here _ ch, if_pos sm, if_pos sm]; exact gain le p h
  · intro j _; unfold item
    split
    · dsimp only
      split
      · exact mass_mono le _
      · exact Rat.le_refl
    · exact Rat.le_refl

theorem siblings {u w x : Block} (cw : Child u w) (cx : Child u x) (p : Path w x) :
    x = w := by
  rcases p.cases_bottom with eq | ⟨t,q,c⟩
  · exact eq.symm
  · have eq := c.parent_unique cx
    have := q.height
    have := cw.1
    subst t
    omega

end Balance_Game.Tree
