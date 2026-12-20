import Balance_Game.Patch

namespace Balance_Game.Policy
open Balance_Game.Forest Balance_Game.Rooms Balance_Game.Tree Balance_Game.Rank Balance_Game.Rounding

variable {u v w : Block} {f g : Board}

/-! Subtree alternatives. A cell's stored score may overestimate its raw
score. In a pass we subtract exactly the certified saving. -/

structure Pass (f g : Board) (u v : Block) : Prop where
  patch : Patch f g u
  eff : Effect f g v none
  diff : 1 ≤ cost f u - cost g u

def Serve (f : Board) (u v : Block) (bound : Rat) :=
  ∃ (j : Block) (r : Board), Path u j ∧ Path j v ∧ Patch f r u ∧
    Effect f r v (some j) ∧ cost r u - cost f u ≤ bound

def Alternatives (f : Board) (u v : Block) :=
  ∃ g, Pass f g u v ∧ (cost f u - cost g u < Q u.h →
    Serve f u v (R u.h * (cost f u - cost g u)))

theorem decScore (h : Nat) (s a : Rat) (ha : 1 ≤ a) :
    1 ≤ F h s - F h (s-a) := by
  have := decrease h (s:=s) (a:=a) (by grind)
  grind

theorem prior (h : Nat) {a : Rat} (ha : 1 ≤ a) : a ≤ Rprior h * a := by
  have := Rat.mul_le_mul_of_nonneg_right (prior_bounds h).1 (Rat.le_trans (by decide) ha)
  grind

theorem incCap {v : Block} {f : Board} (cap : (f v).d + 1 ≤ capacity v) :
    (((f v).d + 1 : Nat) : Rat) ≤ P v.h := Rat.natCast_le_natCast.mpr cap

theorem lower (ok : ∀ b, Ok f b) (cap : (f v).d + 1 ≤ capacity v) :
    Alternatives f v v := by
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
  refine ⟨_,pass,?_⟩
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
  refine ⟨v,set f v t',.refl _,.refl _, update (empty ok v) h2 (Nat.le_succ _),
    Effect.base_service f t' rfl rfl, ?_⟩
  rw [cost_set]
  exact comp.2

theorem carry_pass (ok : ∀ b, Ok f b) (ch : Child u w) (p : Pass f g w v) :
    let d := cost f w - cost g w
    let z := {f u with s := (f u).s - d}
    Pass f (set g u z) u v := by
  let d := cost f w - cost g w
  let z := {f u with s := (f u).s - d}
  have a := ok u
  have r := p.patch.lift ch
  have h : Sound u.h (sub g u) (sm g u) z := by
    refine ⟨a.cap, a.intpos, ?_, ?_, ?_⟩
    · have := a.enough
      have := p.patch.sum ch
      simp only [z,raw,d]; unfold raw at *; grind
    · have := a.ceiling; have := p.diff; dsimp [z,d]; grind
    · have hm : sm f u ≤ sm g u := small_mono p.patch.mono _
      have := a.budget; dsimp [z]; grind
  refine ⟨update r h (Nat.le_refl _),
    p.eff.above (by rw [r.same]) (by rw [r.same]),?_⟩
  rw [cost_set]; exact decScore _ (f u).s d p.diff

theorem alternatives (ok : ∀ b, Ok f b) (path : Path u v)
    (cap : (f v).d + 1 ≤ capacity v) : Alternatives f u v := by
  induction path with
  | refl => exact lower ok cap
  | @down u w v ch path ih =>
    obtain ⟨g,p,take⟩ := ih cap
    have pass := carry_pass ok ch p
    refine ⟨_,pass,?_⟩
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
    · let t := {z with s := s', w := z.w-4}
      have ht : Sound u.h (sub g u) (sm g u) t := by
        refine ⟨a.cap,a.intpos,?_,comp.1,?_⟩
        · simp only [raw,t,s',subg]; unfold raw at hcap; grind
        · have := descend_gain p.patch p.eff ch small path
          simp only [t,Rat.intCast_sub,Rat.intCast_ofNat]; grind
      refine ⟨u,set g u t,.refl _,.down ch path, update r ht (Nat.le_refl _),
        p.eff.here (by rw [r.same]) (by rw [r.same]),?_⟩
      rw [cost_set]; exact comp.2
    by_cases high : d < Q w.h
    · obtain ⟨j,k,p1,p2,patch,eff,costb⟩ := take high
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
      refine ⟨j,set k u t,.down ch p1,p2,update ra ht (Nat.le_refl _),
        eff.above (by rw [ra.same]) (by rw [ra.same]),?_⟩
      rw [cost_set]; exact comp.2
    · have hc := nonsmall small
      let t := {z with s := s', i := z.i+1, w := z.w-4}
      have ht : Sound u.h (sub g u) (sm g u) t := by
        refine ⟨a.cap,?_,?_,comp.1,?_⟩
        · have := a.intpos; dsimp only [t]; grind
        · simp only [raw,t,s',subg]; unfold raw at hcap; grind
        · have : sm f u ≤ sm g u := small_mono p.patch.mono _
          simp only [t,Rat.intCast_sub,Rat.intCast_ofNat]; grind
      refine ⟨u,set g u t,.refl _,.down ch path, update r ht (Nat.le_refl _),
        p.eff.here (by rw [r.same]) (by rw [r.same]),?_⟩
      rw [cost_set]; exact comp.2

end Balance_Game.Policy
