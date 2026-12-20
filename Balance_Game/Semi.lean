import Balance_Game.Unbounded
import Balance_Game.TrackStreams

namespace Balance_Game.Bare
open Balance_Game.Degrees Balance_Game.Degrees.Compiler Balance_Game.Machine

def monitor (X : Stream) : Steps :=
  fun p _ s => (scan (fun t => X t p.length) s).map fun _ => []

theorem monitor_stable (X : Stream) : Persists (monitor X) := by
  intro p w s x h t le
  simp only [monitor] at *
  cases k : scan (fun i => X i p.length) s with
  | none => simp [k] at h
  | some i => rw [scan_more k le]; rw [k] at h; exact h

instance : Tr monitor := by unfold monitor; track

theorem enumerator {X : Stream} (h : Tr X) :
    ∃ P : Turing.Program, ∀ a, (∃ t, X t a = true) ↔
      ∃ t, (Turing.clock P (Turing.unary a) [] t).state = 0 := by
  obtain ⟨P,hP⟩ := realize ((show Tr monitor by infer_instance).apply h) (monitor_stable X)
  refine ⟨P,fun a => ?_⟩
  have eq (x : Word) := hP (Turing.unary a) [] x
  simp only [monitor,Turing.unary,List.length_replicate] at eq
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨i,hi,least⟩ := leastNat (P:=fun t => X t a = true) ⟨s,hs⟩
    have e : scan (fun t => X t a) i = some i :=
      scan_spec.mpr ⟨Nat.le_refl _,hi,least⟩
    obtain ⟨t,ht⟩ := (eq []).mp ⟨i,by rw [e]; rfl⟩
    exact ⟨t,Turing.succeeds.mp ⟨[],ht⟩⟩
  · rintro ⟨s,hs⟩
    obtain ⟨x,hx⟩ := Turing.succeeds.mpr hs
    obtain ⟨n,hn⟩ := (eq x).mpr ⟨s,hx⟩
    obtain ⟨t,ht,_⟩ := Option.map_eq_some_iff.mp hn
    exact ⟨t,(scan_spec.mp ht).2.1⟩
end Balance_Game.Bare
