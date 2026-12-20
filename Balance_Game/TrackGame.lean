import Balance_Game.TrackEquality

/-!
# Effective balance-game algorithms

Relations to bare combinator values for the concrete history replay,
selection and site placement rules. Recursors retaining the original
tail compile through `fld`; height-indexed searches through `iter`.
-/
namespace Balance_Game.Bare
open Balance_Game.Balance
open Balance_Game.Balance.Op
set_option exponentiation.threshold 1024

def asOp : Op → Nat × Option Nat
  | .release a => (a,none)
  | .pay x d => (x,some d)

instance : Rep Op := ⟨fun x => rel (asOp x)⟩
instance : Tr asOp := ⟨D,fun _ _ h => ⟨_,same,h⟩⟩

instance trRelease : Tr release := by
  obtain ⟨c,h⟩ := (show Tr (fun x : Nat => (x,(none : Option Nat))) by track).un
  exact ⟨c,fun x a ha => h x a ha⟩

instance trPay : Tr pay := by
  obtain ⟨c,h⟩ := (show Tr (fun x d : Nat => (x,some d)) by track).un
  refine ⟨c,?_⟩
  intro x a ha
  obtain ⟨v,r,s⟩ := h x a ha
  exact ⟨v,r,fun d b hb => s d b hb⟩

def onOp {α : Type} (f : Nat → α) (g : Nat → Nat → α) (o : Op) :=
  opt (f (asOp o).1) (g (asOp o).1) (asOp o).2

instance trOnOp {α : Type} [Rep α] : Tr (@onOp α) := by unfold onOp; track

instance trErase : Tr erase := by
  have eq : erase = fld [] (fun o _ ys =>
      onOp (fun a => (Letter.A,a)::ys) (fun _ d => (Letter.D,d)::ys) o) := by
    funext xs
    induction xs with
    | nil => rfl
    | cons o xs ih => cases o <;> rw [erase,fld,ih] <;> rfl
  rw [eq]
  track

instance trStarts : Tr starts := by
  have eq : starts = fld [] (fun o _ ys =>
      onOp (fun a => a::ys) (fun _ _ => ys) o) := by
    funext xs
    induction xs with
    | nil => rfl
    | cons o xs ih => cases o <;> rw [starts,fld,ih] <;> rfl
  rw [eq]
  track

instance trCovers : Tr covers := by
  have eq : covers = fun y => fld [] (fun o _ ys =>
      onOp (fun a => if a ≤ y then a::ys else ys)
        (fun _ d => if d ≤ y then [] else ys) o) := by
    funext y xs
    induction xs with
    | nil => rfl
    | cons o xs ih => cases o <;> rw [covers,fld,ih] <;> rfl
  rw [eq]
  arithTrack

instance trDepth : Tr depth := by unfold depth; track
instance trCandidates : Tr candidates := by unfold candidates; arithTrack
instance trCut : Tr cut? := by unfold cut?; track

instance trTurn : Tr turn := by
  have eq : turn = fun j f h a =>
      let u := release a :: h
      opt (none,u) (fun x => (some (f u x),pay x (f u x) :: u)) (cut? j u) := by
    funext j f h a
    cases e : cut? j (release a :: h) <;> simp [turn,e,opt]
  rw [eq]
  track

instance trReplay : Tr replay := by
  have eq : replay = fun j f => fld (some []) (fun (p : Round) _ recu =>
      opt none (fun h =>
        if (Letter.A,p.1) ∈ erase h then none
        else if p.2 = (turn j f h p.1).1 then some (turn j f h p.1).2 else none) recu) := by
    funext j f xs
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      rcases p with ⟨a,r⟩
      rw [replay,fld,← ih]
      cases replay j f xs <;> rfl
  rw [eq]
  arithTrack

instance trStrategy : Tr strategy := by
  have eq : strategy = fun j f rs a =>
      opt none (fun h => if (Letter.A,a) ∈ erase h then none else (turn j f h a).1)
        (replay j f rs) := by
    funext j f rs a
    unfold strategy; cases replay j f rs <;> rfl
  rw [eq]
  arithTrack

/-! ## Allocation and dyadic geometry -/

instance trWidth : Tr width := by unfold width; track
instance trExtent : Tr extent := by
  have eq : extent = fld 0 (fun o _ n =>
      onOp (fun a => max n a) (fun x d => max (max n x) d) o) := by
    funext xs
    induction xs with
    | nil => rfl
    | cons o xs ih => cases o <;> rw [extent,fld,ih] <;> rfl
  rw [eq]
  track

instance trBoards : Tr boards := by unfold boards; arithTrack
instance trLevel : Tr level := by unfold level; track
instance trReplayAlloc : Tr replayAlloc := by unfold replayAlloc; track
instance trNodeLo : Tr Node.lo := by unfold Node.lo; track
instance trNodeHi : Tr Node.hi := by unfold Node.hi; track
instance trNodeNum : Tr Node.num := by unfold Node.num Node.has; arithTrack
instance trL : Tr Balance.L := by unfold Balance.L; track
instance trR : Tr Balance.R := by unfold Balance.R; track
instance trLeaf : Tr leaf := by unfold leaf; track

instance trSpent : Tr spent := by
  have eq : spent = fld [] (fun o _ ys =>
      onOp (fun _ => ys) (fun _ d => d::ys) o) := by
    funext xs
    induction xs with
    | nil => rfl
    | cons o xs ih => cases o <;> rw [spent,fld,ih] <;> rfl
  rw [eq]
  track

instance trDead : Tr dead := by unfold dead; arithTrack
instance trWeight : Tr weight := by unfold weight; track
instance trUnit : Tr unit := by unfold unit; track

instance trIncrement : Tr increment := by
  unfold increment Node.has
  arithTrack

instance trMass : Tr mass := by
  have eq : mass = fun m s xs i => fld 0 (fun o h n =>
      onOp (fun _ => n) (fun x _ => n + increment m (s h x) i) o) xs := by
    funext m s xs i
    induction xs with
    | nil => rfl
    | cons o xs ih => cases o <;> rw [mass,fld,ih] <;> rfl
  rw [eq]
  track

instance trSumTree : Tr sumTree := by
  have eq : sumTree = fun w => iter w (fun _ recu i => recu (2*i) + recu (2*i+1)) := by
    funext w n
    induction n with
    | zero => funext; rfl
    | succ n ih => funext i; rw [sumTree,iter,ih]
  rw [eq]
  track

instance trTotal : Tr Node.total := by unfold Node.total; track
instance trCharge : Tr charge := by unfold charge; track
instance trFunds : Tr funds := by unfold funds; track
instance trPending : Tr pending := by unfold pending; track

/-- The `good` predicate is tested only through its boolean decision.
This avoids treating arbitrary propositions as machine values. -/
def down (good : Node → Bool) := iter (fun i : Nat => i)
  (fun n recu i => pick (good (Balance.L n i)) (recu (2*i)) (recu (2*i+1)))

instance trDown : Tr down := by unfold down; track

theorem down_eq (good : Node → Prop) [DecidablePred good] :
    descent good = down (fun v => decide (good v)) := by
  funext n
  induction n with
  | zero => funext; rfl
  | succ n ih =>
    funext i
    rw [descent,ih]
    simp [down,iter,pick]

instance trSiteIndex : Tr siteIndex := by
  unfold siteIndex
  simp only [down_eq,Negative]
  arithTrack

instance trFree : Tr free := by
  have eq : free = fun used => iter (fun _ => none)
      (fun _ recu a => if a ∈ used then recu (a+16) else some a) := by
    funext used n
    induction n with
    | zero => funext; rfl
    | succ n ih => funext i; rw [free,iter,ih]
  rw [eq]
  arithTrack

instance trBoundary : Tr boundary := by unfold boundary; track
instance trPlace : Tr place := by unfold place; track
instance trAllocate : Tr allocate := by unfold allocate; track

/-! ## Heavy windows and finite option search -/

instance trAtSite : Tr atSite := by unfold atSite; track
instance trWindowItems : Tr Window.items := by unfold Window.items Window.has; arithTrack
instance trWindowNum : Tr Window.num := by unfold Window.num; track
instance trFirstJ : Tr firstJ := by unfold firstJ; arithTrack
instance trFront : Tr front := by unfold front; track
instance trBack : Tr back := by unfold back; track
instance trLow : Tr low := by unfold low; track
instance trHigh : Tr high := by unfold high; track
instance trWindow : Tr window := by unfold window; track

instance trBisect : Tr Window.bisect := by
  have eq : Window.bisect = fun w xs => iter (fun _ => w)
      (fun n recu i =>
        let cut := (Balance.L n i).hi
        let a := Window.mk w.lo cut
        let b := Window.mk cut w.hi
        if w.hi ≤ cut then recu (2*i)
        else if cut ≤ w.lo then recu (2*i+1)
        else if b.num xs ≤ a.num xs then a else b) := by
    funext w xs n
    induction n with
    | zero => funext; rfl
    | succ n ih => funext i; rw [Window.bisect,iter,ih]
  rw [eq]
  arithTrack

instance trInner : Tr inner := by unfold inner; track
instance trNodes : Tr nodes := by unfold nodes; track
instance trDense : Tr dense? := by unfold dense? Window.contains; arithTrack
instance trNames : Tr names := by unfold names; track
instance trNormalize : Tr normalize := by unfold normalize Fits Window.contains; arithTrack
instance trOwner : Tr owner := by unfold owner; track

instance trChoose : Tr choose := by
  have eq : choose = fun p h x =>
      opt ((normalize (inner h x) (p h x)).1,true) (fun v => (v,false)) (dense? h x) := by
    funext p h x
    unfold choose
    cases dense? h x <;> rfl
  rw [eq]
  track

instance trLeafOffer : Tr leafOffer := by unfold leafOffer; track
instance trEdgeOffers : Tr edgeOffers := by unfold edgeOffers; arithTrack

instance trOwned : Tr owned := by
  have eq : owned = fun u =>
      if u.ht = 0 then [leafOffer u.idx] else
        edgeOffers u u.lo ++ edgeOffers u (Balance.L u.ht.pred u.idx).hi ++ edgeOffers u u.hi := by
    funext u
    unfold owned
    cases u.ht <;> rfl
  rw [eq]
  arithTrack

instance trOwners : Tr owners := by unfold owners; track
instance trOptions : Tr options := by
  unfold options EligibleOffer Window.sub Fits Window.contains
  arithTrack

end Balance_Game.Bare
