import Balance_Game.TrackList
import Balance_Game.TrackTests

namespace Balance_Game.Bare
open Balance_Game.Balance Balance_Game.Degrees
variable {α β : Type} [Rep α] [Rep β] [DecidableEq α] [DecidableEq β]
  [Tr (@eqb α _)] [Tr (@eqb β _)]

instance trEqPair : Tr (@eqb (α × β) _) := by
  rw [show @eqb (α × β) _ = fun x y => eqb x.1 y.1 && eqb x.2 y.2 by
    funext x y; apply Bool.eq_iff_iff.mpr; simp [eqb,Prod.ext_iff]]
  track

instance trEqOpt : Tr (@eqb (Option α) _) := by
  rw [show @eqb (Option α) _ = fun x y =>
    opt (opt true (fun _ => false) y) (fun a => opt false (eqb a) y) x by
    funext x y; cases x <;> cases y <;> apply Bool.eq_iff_iff.mpr <;> simp [opt,eqb]]
  track

def listEq (x : List α) : List α → Bool :=
  fld (fun y : List α => y.isEmpty)
    (fun a _ recu y => opt false (fun b => eqb a b && recu y.tail) y.head?) x

instance trEqList : Tr (@eqb (List α) _) := by
  rw [show @eqb (List α) _ = listEq by
    funext x
    induction x with
    | nil => funext y; cases y <;> simp [listEq,fld,eqb]
    | cons a x ih =>
      funext y
      unfold listEq
      rw [fld]
      unfold listEq at ih
      rw [← ih]
      cases y <;> apply Bool.eq_iff_iff.mpr <;> simp [eqb,opt]]
  unfold listEq; track

instance trEqNode : Tr (@eqb Node _) := by
  rw [show @eqb Node _ = fun x y => eqb x.ht y.ht && eqb x.idx y.idx by
    funext x y; cases x; cases y; apply Bool.eq_iff_iff.mpr; simp [eqb]]
  track

instance trEqLetter : Tr (@eqb Letter _) := by
  rw [show @eqb Letter _ = fun x y => eqb (asLetter x) (asLetter y) by
    funext x y; cases x <;> cases y <;> rfl]
  track

instance trEqOrder : Tr (@eqb Order _) := by
  rw [show @eqb Order _ = fun x y => eqb (asOrder x) (asOrder y) by
    funext x y; cases x <;> cases y <;> rfl]
  track

end Balance_Game.Bare
