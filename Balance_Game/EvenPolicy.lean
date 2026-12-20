import Balance_Game.EvenPolicyCore
import Balance_Game.EvenRoute

/-! Correctness of the explicit policy. The specification strengthens the
existence statements of Pass and Upper: the actual computed boards meet
the pass and service obligations. No search over boards is performed. -/

namespace Balance_Game.Policy
open Balance_Game.Forest Balance_Game.Rooms Balance_Game.Tree Balance_Game.Rank Balance_Game.Rounding

variable {u w v : Block} {ws : List Block} {f g : Board}

private def OptionsOK (f : Board) (u v : Block) (p : Options) :=
  Pass f p.1 u v ∧ (cost f u - cost p.1 u < Q u.h →
    Path u p.2.1 ∧ Path p.2.1 v ∧ Patch f p.2.2 u ∧
    Effect f p.2.2 v (some p.2.1) ∧
    cost p.2.2 u - cost f u ≤ R u.h * (cost f u - cost p.1 u))

private theorem leaf_ok (ok : ∀ b, Ok f b) (cap : (f v).d + 1 ≤ capacity v) :
    OptionsOK f v v (leafOptions f v) := by
  let z := f v
  have a : Sound v.h (sub f v) (sm f v) z := ok v
  have hv := a.enough
  have hw := a.budget
  have hs := a.ceiling
  have hz := (a.parts (sub_pos (fun x _ => ok x))).2.1
  obtain ⟨_,hl,_,_,hr⟩ := increments v.h hz
  let d := 1 + U v.h z.y - U v.h (z.y-3)
  have hd : 1 ≤ d := by dsimp only [d]; grind
  let t := {z with y := z.y-3, d := z.d+1, s := z.s-d, w := z.w+3}
  have h1 : Sound v.h (sub f v) (sm f v) t := by
    refine ⟨incCap cap,a.intpos,?_,?_,?_⟩
    · simp only [t,raw,Rat.natCast_add,Rat.natCast_ofNat,d]
      unfold raw at hv; grind
    · dsimp only [t]; grind
    · simp only [t,Rat.intCast_add,Rat.intCast_ofNat]; grind
  have pass : Pass f (set f v t) v v := by
    refine ⟨update (empty ok v) h1 (Nat.le_succ _),Effect.base f t rfl rfl,?_⟩
    rw [cost_set]
    exact decScore _ z.s d hd
  simp only [OptionsOK,leafOptions]
  refine ⟨pass,?_⟩
  intro small
  rw [cost_set] at small ⊢
  let score' := z.s + d
  have comp := comparison v.h (s:=z.s) hd small
    (t:=score') (by have := prior v.h hd; unfold score'; grind)
  let t' := {z with y := z.y+1, d := z.d+1, s := score', w := z.w-1}
  have h2 : Sound v.h (sub f v) (sm f v) t' := by
    refine ⟨incCap cap,a.intpos,?_,comp.1,?_⟩
    · simp only [t',raw,score',Rat.natCast_add,Rat.natCast_ofNat,d]
      unfold raw at hv; grind
    · simp only [t',Rat.intCast_sub,Rat.intCast_ofNat]; grind
  refine ⟨.refl _,.refl _, update (empty ok v) h2 (Nat.le_succ _),
    Effect.base_service f t' rfl rfl, ?_⟩
  rw [cost_set]
  exact comp.2

private theorem extend_ok (ok : ∀ b, Ok f b) (ch : Child u w) (path : Path w v)
    {prev : Block → Options} (h : OptionsOK f w v (prev w)) :
    OptionsOK f u v (extendOptions f w prev u) := by
  generalize eq : prev w = a at h
  obtain ⟨g,j,k⟩ := a
  obtain ⟨p,take⟩ := h
  simp only [OptionsOK, extendOptions, eq]
  have pass := carry_pass ok ch p
  refine ⟨pass,?_⟩
  intro low
  rw [cost_set] at low ⊢
  let z := f u
  let d := cost f w - cost g w
  let s' := z.s + Rprior u.h * d
  have a : Sound u.h (sub f u) (sm f u) z := ok u
  have hcap := a.enough
  have hw := a.budget
  have hd : 1 ≤ d := p.diff
  have hle := prior u.h hd
  have comp := comparison u.h (s:=z.s) hd low (t:=s') (by exact Rat.le_refl)
  have r := p.patch.lift ch
  have subg : sub g u = sub f u - d := by
    have := p.patch.sum ch; dsimp [d]; grind
  by_cases small : Small u.h w.h
  · rw [if_pos small]
    let t := {z with s := s', w := z.w-4}
    have ht : Sound u.h (sub g u) (sm g u) t := by
      refine ⟨a.cap,a.intpos,?_,comp.1,?_⟩
      · simp only [raw,t,s',subg]; unfold raw at hcap; grind
      · have := descend_gain p.patch p.eff ch small path
        simp only [t,Rat.intCast_sub,Rat.intCast_ofNat]; grind
    refine ⟨.refl _,.down ch path, update r ht (Nat.le_refl _),
      p.eff.here (by rw [r.same]) (by rw [r.same]),?_⟩
    rw [cost_set]; exact comp.2
  rw [if_neg small]
  by_cases high : d < Q w.h
  · rw [if_pos high]
    obtain ⟨p1,p2,patch,eff,costb⟩ := take high
    have ra := patch.lift ch
    have bound := Rat.mul_le_mul_of_nonneg_right (R_mono ch.1) (show 0 ≤ d by grind)
    have subk : sub k u ≤ sub f u + Rprior u.h * d := by
      have := patch.sum ch
      change cost k w - cost f w ≤ R w.h * d at costb
      grind
    let t := {z with s := s'}
    have ht : Sound u.h (sub k u) (sm k u) t := by
      refine ⟨a.cap,a.intpos,?_,comp.1,?_⟩
      · simp only [raw,t,s']; unfold raw at hcap; grind
      · have : sm f u ≤ sm k u := small_mono patch.mono _
        dsimp only [t]; grind
    refine ⟨.down ch p1,p2,update ra ht (Nat.le_refl _),
      eff.above (by rw [ra.same]) (by rw [ra.same]),?_⟩
    rw [cost_set]; exact comp.2
  · rw [if_neg high]
    have hc := nonsmall small
    let t := {z with s := s', i := z.i+1, w := z.w-4}
    have ht : Sound u.h (sub g u) (sm g u) t := by
      refine ⟨a.cap,?_,?_,comp.1,?_⟩
      · have := a.intpos; dsimp only [t]; grind
      · simp only [raw,t,s',subg]; unfold raw at hcap; grind
      · have : sm f u ≤ sm g u := small_mono p.patch.mono _
        simp only [t,Rat.intCast_sub,Rat.intCast_ofNat]; grind
    refine ⟨.refl _,.down ch path, update r ht (Nat.le_refl _),
      p.eff.here (by rw [r.same]) (by rw [r.same]),?_⟩
    rw [cost_set]; exact comp.2

private theorem options_ok (ok : ∀ b, Ok f b) (r : Route u ws v)
    (cap : (f v).d + 1 ≤ capacity v) : OptionsOK f u v (options f u ws) := by
  induction r with
  | refl => exact leaf_ok ok cap
  | @down u w v ws ch r ih =>
    exact extend_ok ok ch r.path (prev := ws.foldr (extendOptions f) (leafOptions f)) (ih cap)

private theorem close_result {z : Cell} {j : Block} {slot : Option Block} (ok : ∀ b, Ok f b)
    (pu : Path u j) (pv : Path j v) (r : Ready f g u)
    (e : Effect f g v slot) (hs : Sound u.h (sub g u) (sm g u) z)
    (le : z.s ≤ (f u).s) (hd : z.d = (g u).d + 1)
    (hw : z.w = (g u).w + 3 - (4*delta u j - outlay slot u))
    (other : ∀ b, b ≠ u → outlay slot b = 4*delta b j) :
    Path u j ∧ Path j v ∧ (∀ b, Ok (set g u z) b) ∧
      payments (set g u z) = charge (payments f) u v ∧
      funds (set g u z) = pay (funds f) u v j := by
  have patch := update r hs (by rw [hd,r.same]; omega)
  have bound : cost (set g u z) u ≤ cost f u := by
    rw [cost_set]; exact F_mono _ le
  refine ⟨pu,pv,finish patch bound ok,?_,?_⟩
  · funext b
    by_cases he : b = u
    · subst b; simp only [payments,set,hd,e.debit,unitAt,charge,if_true]; omega
    · simp [payments,set,he,e.debit,unitAt,charge]
  · funext b
    by_cases he : b = u
    · subst b; simp only [funds,set,hw,e.debitW,pay,delta,if_true]; omega
    · simp [funds,set,he,e.debitW,pay,other b he,delta]

/-- A single, deterministic path policy at arbitrary height. -/
theorem solve_spec (ok : ∀ b, Ok f b) (pat : Route u ws v) (ne : u ≠ v)
    (hc : ∀ b, charge (payments f) u v b ≤ capacity b) :
    let p := solve f u ws
    Path u p.1 ∧ Path p.1 v ∧ (∀ b, Ok p.2 b) ∧
      payments p.2 = charge (payments f) u v ∧ funds p.2 = pay (funds f) u v p.1 := by
  cases pat with
  | refl => contradiction
  | @down u w v ws ch rt =>
    have path := rt.path
    have lv : (f v).d + 1 ≤ capacity v := by
      have := hc v
      simp [charge,payments,Ne.symm ne] at this
      exact this
    have up : (f u).d + 1 ≤ capacity u := by
      have := hc u
      simp [charge,payments,ne] at this
      exact this
    have h := options_ok ok rt lv
    simp only [solve, List.headD_cons, List.tail_cons]
    generalize eq : options f w ws = a at h ⊢
    obtain ⟨g,j,k⟩ := a
    obtain ⟨p,take⟩ := h
    dsimp only at p take
    simp only [decideUpper]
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
    · rw [if_pos small]
      let t := {z with x := z.x-3, d := z.d+1, w := z.w-1}
      have ht : Sound u.h (sub g u) (sm g u) t := by
        refine ⟨incCap up, a.intpos, ?_,a.ceiling,?_⟩
        · simp only [raw,t,subg,Rat.natCast_add,Rat.natCast_ofNat]
          unfold raw at ha; grind
        · have := descend_gain p.patch p.eff ch small path
          simp only [t,Rat.intCast_sub,Rat.intCast_ofNat]; grind
      exact close_result ok (.refl u) (.down ch path) ready p.eff ht (Rat.le_refl)
        (by rw [ready.same]) (by rw [ready.same]; simp [delta,outlay]; omega)
        (by intro b h; simp [outlay,delta,h])
    rw [if_neg small]
    by_cases low : r ≤ d
    · rw [if_pos low]
      let t := {z with x := z.x+1, d := z.d+1, w := z.w-1}
      have ht : Sound u.h (sub g u) (sm g u) t := by
        refine ⟨incCap up, a.intpos, ?_,a.ceiling,?_⟩
        · simp only [raw,t,subg,Rat.natCast_add,Rat.natCast_ofNat]
          unfold raw at ha; unfold r at low; grind
        · simp only [t,Rat.intCast_sub,Rat.intCast_ofNat]; grind
      exact close_result ok (.refl u) (.down ch path) ready p.eff ht (Rat.le_refl)
        (by rw [ready.same]) (by rw [ready.same]; simp [delta,outlay]; omega)
        (by intro b h; simp [outlay,delta,h])
    · rw [if_neg low]
      have bc : r ≤ Q w.h := Rat.le_trans bound (nonsmall small)
      have hdq : d < Q w.h := by grind
      obtain ⟨p1,p2,pat,eff,hcost⟩ := take hdq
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
      exact close_result ok (.down ch p1) p2 rk eff ht (Rat.le_refl)
        (by rw [rk.same]) (by rw [rk.same]; simp [outlay]) (fun _ _ => rfl)

end Balance_Game.Policy
