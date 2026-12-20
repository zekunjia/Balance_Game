import Balance_Game.Invariant

namespace Balance_Game.Policy
open Balance_Game.Forest Balance_Game.Rooms Balance_Game.Tree Balance_Game.Rank Balance_Game.Rounding

variable {u v w : Block} {f g : Board}

/-- A patch may change costs under u; only the parent of u can require
a repair. Nothing above that parent has been recomputed. -/
structure Patch (f g : Board) (u : Block) : Prop where
  out : ∀ b, ¬Path u b → g b = f b
  mono : ∀ b, payments f b ≤ payments g b
  ok : ∀ b, ¬Child b u → Ok g b

structure Ready (f g : Board) (u : Block) : Prop where
  same : g u = f u
  out : ∀ b, ¬Path u b → g b = f b
  mono : ∀ b, payments f b ≤ payments g b
  ok : ∀ b, b ≠ u → Ok g b

theorem empty (ok : ∀ b, Ok f b) (u : Block) : Ready f f u :=
  ⟨rfl,fun _ _ => rfl,fun _ => Nat.le_refl _,fun b _ => ok b⟩

theorem Patch.lift (p : Patch f g w) (c : Child u w) : Ready f g u :=
  ⟨p.out u (fun q => Nat.not_le_of_lt c.1 q.height),
    fun b h => p.out b (fun q => h (.down c q)), p.mono,
    fun b ne => p.ok b (fun h => ne (h.parent_unique c))⟩

theorem Patch.sum (p : Patch f g w) (c : Child u w) :
    sub g u = sub f u + (cost g w - cost f w) := by
  apply kids_delta c
  intro b cb ne
  unfold cost; rw [p.out b (fun t => ne (siblings c cb t))]

theorem finish (p : Patch f g u) (drop : cost g u ≤ cost f u) (ok : ∀ b, Ok f b) :
    ∀ b, Ok g b := by
  intro b
  by_cases h : Child b u
  · have e := (p.lift h).same
    unfold Ok
    rw [e]
    have hs := p.sum h
    exact (ok b).relax (by grind) (small_mono p.mono _)
  · exact p.ok b h

def set (g : Board) (u : Block) (z : Cell) : Board :=
  fun b => if b = u then z else g b

theorem update (r : Ready f g u) {z : Cell}
    (a : Sound u.h (sub g u) (sm g u) z) (hd : (f u).d ≤ z.d) :
    Patch f (set g u z) u := by
  have m : ∀ b, payments g b ≤ payments (set g u z) b := by
    intro b
    by_cases e : b = u
    · subst b; simp [payments,set,r.same,hd]
    · simp [payments,set,e]
  refine ⟨fun b h => ?_,fun b => Nat.le_trans (r.mono b) (m b),?_⟩
  · have ne : b ≠ u := fun e => h (e ▸ Path.refl _)
    simp [set,ne,r.out b h]
  intro b nc
  have le : sub (set g u z) b ≤ sub g b := by
    apply mono_kids
    intro t ct
    have ne : t ≠ u := fun e => nc (e ▸ ct)
    simp only [cost,set,if_neg ne]
    exact Rat.le_refl
  have mm : sm g b ≤ sm (set g u z) b := small_mono m b
  unfold Ok
  by_cases e : b = u
  · subst b; rw [show set g u z u = z by simp [set]]
    exact a.relax le mm
  · rw [show set g u z b = g b by simp [set,e]]
    exact (r.ok b e).relax le mm

def unitAt (v b : Block) : Nat := if b = v then 1 else 0
def outlay (j : Option Block) (b : Block) : Int :=
  match j with | none => 0 | some t => 4 * delta b t

structure Effect (f g : Board) (v : Block) (j : Option Block) : Prop where
  debit : ∀ b, (g b).d = (f b).d + unitAt v b
  debitW : ∀ b, (g b).w = (f b).w + 3*delta b v - outlay j b

theorem Effect.extra {j} (e : Effect f g v j) : payments f v + 1 ≤ payments g v := by
  simp [payments,e.debit,unitAt]

theorem Effect.above {j} (e : Effect f g v j) {z : Cell}
    (hd : z.d = (g u).d) (hw : z.w = (g u).w) : Effect f (set g u z) v j := by
  constructor <;> intro a <;> by_cases h : a = u
  · subst a; simp [set,hd,e.debit]
  · simp [set,h,e.debit]
  · subst a; simp [set,hw,e.debitW]
  · simp [set,h,e.debitW]

theorem Effect.here (e : Effect f g v none) {z : Cell}
    (hd : z.d = (g u).d) (hw : z.w = (g u).w - 4) : Effect f (set g u z) v (some u) := by
  constructor <;> intro a <;> by_cases h : a = u
  · subst a; simp [set,hd,e.debit]
  · simp [set,h,e.debit]
  · subst a; simp [set,hw,e.debitW,outlay,delta]
  · simp [set,h,e.debitW,outlay,delta]

theorem Effect.base (f : Board) (z : Cell)
    (hd : z.d = (f u).d+1) (hw : z.w = (f u).w+3) : Effect f (set f u z) u none := by
  constructor <;> intro a <;> by_cases h : a = u <;>
    simp [set,h,unitAt,delta,outlay,hd,hw]

theorem Effect.base_service (f : Board) (z : Cell)
    (hd : z.d = (f u).d+1) (hw : z.w = (f u).w-1) : Effect f (set f u z) u (some u) := by
  constructor <;> intro a <;> by_cases h : a = u <;>
    simp [set,h,unitAt,delta,outlay,hd,hw] <;> omega

theorem cost_set (g : Board) (u : Block) (z : Cell) :
    cost (set g u z) u = F u.h z.s := by simp [cost,set]

theorem descend_gain (p : Patch f g w) (e : Effect f g v none) (c : Child u w)
    (h : Small u.h w.h) (z : Path w v) : sm f u + 1 ≤ sm g u :=
  small_gain p.mono c h z e.extra

end Balance_Game.Policy
