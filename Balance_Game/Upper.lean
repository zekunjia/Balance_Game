import Balance_Game.Pass

namespace Balance_Game.Policy
open Balance_Game.Forest Balance_Game.Rooms Balance_Game.Tree Balance_Game.Rank Balance_Game.Rounding

variable {u v w : Block} {f g : Board}

def Resolved (f : Board) (u v : Block) :=
  ∃ j g, Path u j ∧ Path j v ∧ (∀ b, Ok g b) ∧
    payments g = charge (payments f) u v ∧ funds g = pay (funds f) u v j

theorem close {z : Cell} {j : Block} {slot : Option Block} (ok : ∀ b, Ok f b)
    (pu : Path u j) (pv : Path j v) (r : Ready f g u)
    (e : Effect f g v slot) (hs : Sound u.h (sub g u) (sm g u) z)
    (le : z.s ≤ (f u).s) (hd : z.d = (g u).d + 1)
    (hw : z.w = (g u).w + 3 - (4*delta u j - outlay slot u))
    (other : ∀ b, b ≠ u → outlay slot b = 4*delta b j) : Resolved f u v := by
  have patch := update r hs (by rw [hd,r.same]; omega)
  have bound : cost (set g u z) u ≤ cost f u := by
    rw [cost_set]; exact F_mono _ le
  refine ⟨j,set g u z,pu,pv,finish patch bound ok,?_,?_⟩
  · funext b
    by_cases he : b = u
    · subst b; simp only [payments,set,hd,e.debit,unitAt,charge,if_true]; omega
    · simp [payments,set,he,e.debit,unitAt,charge]
  · funext b
    by_cases he : b = u
    · subst b; simp only [funds,set,hw,e.debitW,pay,delta,if_true]; omega
    · simp [funds,set,he,e.debitW,pay,other b he,delta]

theorem resolve (ok : ∀ b, Ok f b) (pat : Path u v) (ne : u ≠ v)
    (hc : ∀ b, charge (payments f) u v b ≤ capacity b) : Resolved f u v := by
  cases pat with
  | refl => contradiction
  | @down u w v ch path =>
    have lv : (f v).d + 1 ≤ capacity v := by
      have := hc v
      simp [charge,payments,Ne.symm ne] at this
      exact this
    have up : (f u).d + 1 ≤ capacity u := by
      have := hc u
      simp [charge,payments,ne] at this
      exact this
    obtain ⟨g,p,take⟩ := alternatives ok path lv
    let z := f u
    have a : Sound u.h (sub f u) (sm f u) z := ok u
    have hx := (a.parts (sub_pos (fun b _ => ok b))).1
    have hw := a.budget
    have ha := a.enough
    have ready := p.patch.lift ch
    let d := cost f w - cost g w
    let r := U u.h (z.x+1)-U u.h z.x
    have hd : 1 ≤ d := p.diff
    have subg : sub g u = sub f u - d := by
      have := p.patch.sum ch; dsimp [d]; grind
    have hsm : sm f u ≤ sm g u := small_mono p.patch.mono _
    obtain ⟨_,hl,bound,save,_⟩ := increments u.h hx
    by_cases small : Small u.h w.h
    · let t := {z with x := z.x-3, d := z.d+1, w := z.w-1}
      have ht : Sound u.h (sub g u) (sm g u) t := by
        refine ⟨incCap up, a.intpos, ?_,a.ceiling,?_⟩
        · simp only [raw,t,subg,Rat.natCast_add,Rat.natCast_ofNat]
          unfold raw at ha; grind
        · have := descend_gain p.patch p.eff ch small path
          simp only [t,Rat.intCast_sub,Rat.intCast_ofNat]; grind
      exact close ok (.refl u) (.down ch path) ready p.eff ht (Rat.le_refl)
        (by rw [ready.same]) (by rw [ready.same]; simp [t,z,delta,outlay]; omega)
        (by intro b h; simp [outlay,delta,h])
    by_cases low : r ≤ d
    · let t := {z with x := z.x+1, d := z.d+1, w := z.w-1}
      have ht : Sound u.h (sub g u) (sm g u) t := by
        refine ⟨incCap up, a.intpos, ?_,a.ceiling,?_⟩
        · simp only [raw,t,subg,Rat.natCast_add,Rat.natCast_ofNat]
          unfold raw at ha; unfold r at low; grind
        · simp only [t,Rat.intCast_sub,Rat.intCast_ofNat]; grind
      exact close ok (.refl u) (.down ch path) ready p.eff ht (Rat.le_refl)
        (by rw [ready.same]) (by rw [ready.same]; simp [t,z,delta,outlay]; omega)
        (by intro b h; simp [outlay,delta,h])
    · have bc : r ≤ Q w.h := Rat.le_trans bound (nonsmall small)
      have hdq : d < Q w.h := by grind
      obtain ⟨j,k,p1,p2,pat,eff,hcost⟩ := take hdq
      have rk := pat.lift ch
      have hh : R w.h * d ≤ 2*d :=
        Rat.mul_le_mul_of_nonneg_right (R_bounds w.h).2 (by grind)
      have hsk : sub k u ≤ sub f u + 2*d := by
        have := pat.sum ch
        change cost k w - cost f w ≤ R w.h * d at hcost
        grind
      have sv : 2*r ≤ U u.h z.x - U u.h (z.x-3) := save (show 1 < r by grind)
      have hm : sm f u ≤ sm k u := small_mono pat.mono _
      let t := {z with x := z.x-3, d := z.d+1, w := z.w+3}
      have ht : Sound u.h (sub k u) (sm k u) t := by
        refine ⟨incCap up, a.intpos, ?_,a.ceiling,?_⟩
        · simp only [raw,t,Rat.natCast_add,Rat.natCast_ofNat]
          unfold raw at ha; grind
        · simp only [t,Rat.intCast_add,Rat.intCast_ofNat]; grind
      exact close ok (.down ch p1) p2 rk eff ht (Rat.le_refl)
        (by rw [rk.same]) (by rw [rk.same]; simp [t,z,outlay]) (fun _ _ => rfl)

def certifiedPath : PathInvariant where
  Holds d W := ∃ f, (∀ b, Ok f b) ∧ payments f = d ∧ funds f = W
  zero := ⟨zero, zero_ok, rfl, rfl⟩
  step := by
    rintro _ _ u v ⟨f,ok,rfl,rfl⟩ path ne cap
    obtain ⟨j,g,p,q,ok',d,w⟩ := resolve ok path ne cap
    exact ⟨j,p,q,w ▸ funded ok',g,ok',d,w⟩

end Balance_Game.Policy

namespace Balance_Game.Even

/-- Theorem E. This is a function of past state and the current offer;
the existence proof makes no computability claim. -/
noncomputable def largeStrategy : Strategy :=
  strategy (Transfer.six (Rooms.rooms Policy.certifiedPath))

theorem theoremE {k : Nat} (hk : 495207706979157815694687107180134401 ≤ k) :
    Winning k largeStrategy :=
  Rooms.even_of_path Policy.certifiedPath k hk

theorem concreteWin : Winning (2^119) largeStrategy :=
  theoremE (by decide)

theorem refutation : ∃ k ≥ 4, ∃ s, Winning k s :=
  ⟨2^119, by decide, _, concreteWin⟩

end Balance_Game.Even
