import Balance_Game.TrackScores
import Balance_Game.TrackAccounts

/-! Higher-order natural recursion realizes the full score state as a
function of the requested node. For a path product, the initial position
index bounds the number of halvings until the distinguished spine. -/

namespace Balance_Game.Bare
open Balance_Game.Balance Balance_Game.Funding

instance trInitial : Tr Funding.initial := by unfold Funding.initial; track
instance trPredeposit : Tr predeposit := by unfold predeposit; track
instance trAdjust : Tr adjust := by unfold adjust; track

instance trFundingDown : Tr down := by
  have eq : down = fun old i =>
      iter (fun j => adjust old i ⟨0,j⟩ 0)
        (fun h recu j => adjust old i ⟨h+1,j⟩
          (credit (Balance.L h j) (recu (2*j)).S +
           credit (Balance.R h j) (recu (2*j+1)).S)) := by
    funext old i h
    induction h with
    | zero => rfl
    | succ h ih =>
      funext j
      rw [iter,←ih]
      rfl
  rw [eq]
  track

instance trStep : Tr Funding.step := by unfold Funding.step; track
instance trProcess : Tr process := by
  have eq : process = fun i => iter Funding.initial (fun n s => Funding.step s (i n)) := by
    funext i n
    induction n with
    | zero => rfl
    | succ n ih => rw [process,iter,ih]
  rw [eq]
  track

instance trMult : Tr Price.mult := by unfold Price.mult; track
instance trParent : Tr Price.parent := by unfold Price.parent; track

instance trSpine : Tr Price.spine := by
  have eq : Price.spine = fun s =>
      iter 1 (fun h p => p / Price.mult s ⟨h,0⟩) := by
    funext s h
    induction h with
    | zero => rfl
    | succ h ih => rw [Price.spine,iter,ih]
  rw [eq]
  track

private def boundedProduct (s : State) : Nat → Node → Rat :=
  iter (fun v => Price.spine s v.ht)
    (fun _ prev v => if v.idx = 0 then Price.spine s v.ht
      else prev (Price.parent v) * Price.mult s v)

private instance trBoundedProduct : Tr boundedProduct := by unfold boundedProduct; ratTrack

private theorem bound_suffices (s : State) (n : Nat) (v : Node) (fit : v.idx ≤ n) :
    Price.product s v = boundedProduct s n v := by
  unfold boundedProduct
  induction n generalizing v with
  | zero => rw [Price.product,if_pos (by omega)]; rfl
  | succ n ih =>
    rw [iter,Price.product]
    by_cases z : v.idx = 0
    · rw [if_pos z,if_pos z]
    · rw [if_neg z,if_neg z,ih _ (by simp [Price.parent]; omega)]

instance trProduct : Tr Price.product := by
  have eq : Price.product = fun s v => boundedProduct s v.idx v :=
    funext fun s => funext fun v => bound_suffices _ _ _ (Nat.le_refl _)
  rw [eq]
  track

instance trPrice : Tr Price.price := by unfold Price.price; track

instance trDefaultOffer : Tr (default : Offer) := by
  change Tr (Offer.mk (Node.mk 0 0) (Node.mk 0 0) (Window.mk 0 0))
  track

instance trOfferScan : Tr Decision.scan := by
  have eq : Decision.scan = fun c z =>
      fld z (fun a _ b => if c a ≤ c b then a else b) := by
    funext c z xs
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [Decision.scan,fld,ih]
  rw [eq]
  ratTrack

instance trBest : Tr Decision.best := by unfold Decision.best; track
instance trLeastOffer : Tr Decision.low := by unfold Decision.low; track
instance trPool : Tr Decision.pool := by unfold Decision.pool; ratTrack
instance trServe : Tr Decision.serve := by unfold Decision.serve; track

#print axioms trStep
#print axioms trServe

end Balance_Game.Bare
