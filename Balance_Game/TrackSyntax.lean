import Balance_Game.TrackSyntaxDefs

namespace Balance_Game.Bare
open Balance_Game.Degrees Balance_Game.Machine

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

instance : Tr asTerm := ⟨D,fun _ _ h => ⟨_,same,h⟩⟩
instance : Tr asTest := ⟨D,fun _ _ h => ⟨_,same,h⟩⟩
instance : Tr asHeader := ⟨D,fun _ _ h => ⟨_,same,h⟩⟩

instance : Tr Term.source := by
  have k : Tr (fun (x0 : Nat) => asTerm (Term.source x0)) := by
    simp only [asTerm]
    track
  obtain ⟨d,h⟩ := k.compiled
  refine ⟨d,?_⟩
  intro x0 v0 hx0
  obtain ⟨u0,e0,h0⟩ := h x0 v0 hx0
  exact ⟨_,e0,h0⟩

instance : Tr Term.union := by
  have k : Tr (fun (x0 : Term) (x1 : Term) => asTerm (Term.union x0 x1)) := by
    simp only [asTerm]
    track
  obtain ⟨d,h⟩ := k.compiled
  refine ⟨d,?_⟩
  intro x0 v0 hx0
  obtain ⟨u0,e0,h0⟩ := h x0 v0 hx0
  refine ⟨_,e0,?_⟩
  intro x1 v1 hx1
  obtain ⟨u1,e1,h1⟩ := h0 x1 v1 hx1
  exact ⟨_,e1,h1⟩

instance : Tr Term.pad := by
  have k : Tr (fun (x0 : Bool) (x1 : Term) => asTerm (Term.pad x0 x1)) := by
    simp only [asTerm]
    track
  obtain ⟨d,h⟩ := k.compiled
  refine ⟨d,?_⟩
  intro x0 v0 hx0
  obtain ⟨u0,e0,h0⟩ := h x0 v0 hx0
  refine ⟨_,e0,?_⟩
  intro x1 v1 hx1
  obtain ⟨u1,e1,h1⟩ := h0 x1 v1 hx1
  exact ⟨_,e1,h1⟩

instance : Tr Term.strip := by
  have k : Tr (fun (x0 : Term) => asTerm (Term.strip x0)) := by
    simp only [asTerm]
    track
  obtain ⟨d,h⟩ := k.compiled
  refine ⟨d,?_⟩
  intro x0 v0 hx0
  obtain ⟨u0,e0,h0⟩ := h x0 v0 hx0
  exact ⟨_,e0,h0⟩

instance : Tr Term.serial := by
  have k : Tr (fun (x0 : Term) => asTerm (Term.serial x0)) := by
    simp only [asTerm]
    track
  obtain ⟨d,h⟩ := k.compiled
  refine ⟨d,?_⟩
  intro x0 v0 hx0
  obtain ⟨u0,e0,h0⟩ := h x0 v0 hx0
  exact ⟨_,e0,h0⟩

instance : Tr Term.reply := by
  have k : Tr (fun (x0 : Term) => asTerm (Term.reply x0)) := by
    simp only [asTerm]
    track
  obtain ⟨d,h⟩ := k.compiled
  refine ⟨d,?_⟩
  intro x0 v0 hx0
  obtain ⟨u0,e0,h0⟩ := h x0 v0 hx0
  exact ⟨_,e0,h0⟩

instance : Tr Term.priority := by
  have k : Tr (fun (x0 : Order) (x1 : Term) (x2 : Term) => asTerm (Term.priority x0 x1 x2)) := by
    simp only [asTerm]
    track
  obtain ⟨d,h⟩ := k.compiled
  refine ⟨d,?_⟩
  intro x0 v0 hx0
  obtain ⟨u0,e0,h0⟩ := h x0 v0 hx0
  refine ⟨_,e0,?_⟩
  intro x1 v1 hx1
  obtain ⟨u1,e1,h1⟩ := h0 x1 v1 hx1
  refine ⟨_,e1,?_⟩
  intro x2 v2 hx2
  obtain ⟨u2,e2,h2⟩ := h1 x2 v2 hx2
  exact ⟨_,e2,h2⟩

instance : Tr Test.always := ⟨(show Tr (asTest Test.always) by rw [asTest]; track).compiled⟩

instance : Tr Test.record := by
  have k : Tr (fun (x0 : Order) (x1 : Term) (x2 : Term) (x3 : Nat) => asTest (Test.record x0 x1 x2 x3)) := by
    simp only [asTest]
    track
  obtain ⟨d,h⟩ := k.compiled
  refine ⟨d,?_⟩
  intro x0 v0 hx0
  obtain ⟨u0,e0,h0⟩ := h x0 v0 hx0
  refine ⟨_,e0,?_⟩
  intro x1 v1 hx1
  obtain ⟨u1,e1,h1⟩ := h0 x1 v1 hx1
  refine ⟨_,e1,?_⟩
  intro x2 v2 hx2
  obtain ⟨u2,e2,h2⟩ := h1 x2 v2 hx2
  refine ⟨_,e2,?_⟩
  intro x3 v3 hx3
  obtain ⟨u3,e3,h3⟩ := h2 x3 v3 hx3
  exact ⟨_,e3,h3⟩

instance : Tr Header.literal := by
  have k : Tr (fun (x0 : Word) => asHeader (Header.literal x0)) := by
    simp only [asHeader]
    track
  obtain ⟨d,h⟩ := k.compiled
  refine ⟨d,?_⟩
  intro x0 v0 hx0
  obtain ⟨u0,e0,h0⟩ := h x0 v0 hx0
  exact ⟨_,e0,h0⟩

instance : Tr Header.base := by
  have k : Tr (fun (x0 : Nat) => asHeader (Header.base x0)) := by
    simp only [asHeader]
    track
  obtain ⟨d,h⟩ := k.compiled
  refine ⟨d,?_⟩
  intro x0 v0 hx0
  obtain ⟨u0,e0,h0⟩ := h x0 v0 hx0
  exact ⟨_,e0,h0⟩

instance : Tr Header.post := by
  have k : Tr (fun (x0 : Word) => asHeader (Header.post x0)) := by
    simp only [asHeader]
    track
  obtain ⟨d,h⟩ := k.compiled
  refine ⟨d,?_⟩
  intro x0 v0 hx0
  obtain ⟨u0,e0,h0⟩ := h x0 v0 hx0
  exact ⟨_,e0,h0⟩

instance : Tr Header.copy := ⟨(show Tr (asHeader Header.copy) by rw [asHeader]; track).compiled⟩

instance : Tr Header.project := by
  have k : Tr (fun (x0 : Bool) => asHeader (Header.project x0)) := by
    simp only [asHeader]
    track
  obtain ⟨d,h⟩ := k.compiled
  refine ⟨d,?_⟩
  intro x0 v0 hx0
  obtain ⟨u0,e0,h0⟩ := h x0 v0 hx0
  exact ⟨_,e0,h0⟩

instance : Tr Header.unpack := by
  have k : Tr (fun (x0 : Bool) => asHeader (Header.unpack x0)) := by
    simp only [asHeader]
    track
  obtain ⟨d,h⟩ := k.compiled
  refine ⟨d,?_⟩
  intro x0 v0 hx0
  obtain ⟨u0,e0,h0⟩ := h x0 v0 hx0
  exact ⟨_,e0,h0⟩

instance : Tr Header.pack := by
  have k : Tr (fun (x0 : Bool) (x1 : Bool) (x2 : Bool) => asHeader (Header.pack x0 x1 x2)) := by
    simp only [asHeader]
    track
  obtain ⟨d,h⟩ := k.compiled
  refine ⟨d,?_⟩
  intro x0 v0 hx0
  obtain ⟨u0,e0,h0⟩ := h x0 v0 hx0
  refine ⟨_,e0,?_⟩
  intro x1 v1 hx1
  obtain ⟨u1,e1,h1⟩ := h0 x1 v1 hx1
  refine ⟨_,e1,?_⟩
  intro x2 v2 hx2
  obtain ⟨u2,e2,h2⟩ := h1 x2 v2 hx2
  exact ⟨_,e2,h2⟩

instance : Tr Header.simulate := by
  have k : Tr (fun (x0 : Term) (x1 : Term) (x2 : Test) (x3 : Nat) (x4 : Nat) => asHeader (Header.simulate x0 x1 x2 x3 x4)) := by
    simp only [asHeader]
    track
  obtain ⟨d,h⟩ := k.compiled
  refine ⟨d,?_⟩
  intro x0 v0 hx0
  obtain ⟨u0,e0,h0⟩ := h x0 v0 hx0
  refine ⟨_,e0,?_⟩
  intro x1 v1 hx1
  obtain ⟨u1,e1,h1⟩ := h0 x1 v1 hx1
  refine ⟨_,e1,?_⟩
  intro x2 v2 hx2
  obtain ⟨u2,e2,h2⟩ := h1 x2 v2 hx2
  refine ⟨_,e2,?_⟩
  intro x3 v3 hx3
  obtain ⟨u3,e3,h3⟩ := h2 x3 v3 hx3
  refine ⟨_,e3,?_⟩
  intro x4 v4 hx4
  obtain ⟨u4,e4,h4⟩ := h3 x4 v4 hx4
  exact ⟨_,e4,h4⟩


variable {α : Type} [Rep α]

instance trCaseTest : Tr (@caseTest α) := by
  have e : @caseTest α = fun always record t =>
      opt always (fun x => record x.1 x.2.1 x.2.2.1 x.2.2.2) (asTest t) := by
    funext _ _ t
    cases t <;> rfl
  rw [e]
  track

instance trCaseHeader : Tr (@caseHeader α) := by
  have e : @caseHeader α = fun literal base post copy project unpack pack simulate h =>
      let d := asHeader h
      let word := d.2.1
      let bits := d.2.2.1
      let args := d.2.2.2
      pick (eqb d.1 0) (literal word.1) (
      pick (eqb d.1 1) (base word.2) (
      pick (eqb d.1 2) (post word.1) (
      pick (eqb d.1 3) copy (
      pick (eqb d.1 4) (project bits.1) (
      pick (eqb d.1 5) (unpack bits.1) (
      pick (eqb d.1 6) (pack bits.1 bits.2.1 bits.2.2)
      (simulate args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2))))))) := by
    funext _ _ _ _ _ _ _ _ h
    cases h <;> rfl
  rw [e]
  track

private def tokenStep (source : Nat → α) (union : α → α → α) (pad : Bool → α → α)
    (strip serial reply : α → α) (priority : Order → α → α → α)
    (t : Token) (l : List α) : List α :=
  let x := l.headD (source 0)
  let y := l.tail.headD (source 0)
  pick (eqb t.1 0) (source t.2.1 :: l) (
  pick (eqb t.1 1) (union x y :: l.tail.tail) (
  pick (eqb t.1 2) (pad t.2.2.1 x :: l.tail) (
  pick (eqb t.1 3) (strip x :: l.tail) (
  pick (eqb t.1 4) (serial x :: l.tail) (
  pick (eqb t.1 5) (reply x :: l.tail)
    (priority t.2.2.2 x y :: l.tail.tail))))))

instance trTokenStep : Tr (@tokenStep α) := by unfold tokenStep; track

omit [Rep α] in
private theorem tokenStep_ok (source : Nat → α) (union : α → α → α) (pad : Bool → α → α)
    (strip serial reply : α → α) (priority : Order → α → α → α) (u : Term) (l : List α) :
    (asTerm u).foldr (tokenStep source union pad strip serial reply priority) l =
      foldTerm source union pad strip serial reply priority u :: l := by
  induction u generalizing l <;>
    simp only [asTerm,foldTerm,List.foldr_cons,List.foldr_append,List.foldr_nil, *] <;> rfl

instance trFoldTerm : Tr (@foldTerm α) := by
  have e : @foldTerm α = fun s u p t r a g x =>
      ((asTerm x).foldr (tokenStep s u p t r a g) []).headD (s 0) := by
    funext s u p t r a g x
    rw [tokenStep_ok]; rfl
  rw [e]
  track

end Balance_Game.Bare
