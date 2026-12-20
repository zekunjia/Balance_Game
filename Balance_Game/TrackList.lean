import Balance_Game.TrackBool
import Balance_Game.TrackNat

/-!
# Tracked lists

The nondependent list recursor is compiled by passing its own code
as a value to a structurally decreasing recursive call. No external
recursion or list instruction is assumed in the target machine.
-/
namespace Balance_Game.Bare
open V
variable {α β γ : Type} [Rep α] [Rep β] [Rep γ]

def fld (z : β) (f : α → List α → β → β) : List α → β
  | [] => z
  | x :: xs => f x xs (fld z f xs)

private def app2 (f x : V) := C (P f x) A

/-- Argument layout: (self, ((zero, step), list)). -/
private def fldStep : V :=
  let env := C S F
  let xs := C S S
  let hd := C xs F
  let tl := C xs S
  let recCall := app2 F (P F (P env tl))
  let combine := app2 (app2 (app2 (C env S) hd) tl) recCall
  C (P xs D) (I (C env F) combine)

private theorem runFld {z : β} {f : α → List α → β → β} {zs fs : V}
    (hz : rel z zs) (hf : Holds f fs) {xs : List α} {us : V} (h : ListRel xs us) :
    ∃ v, App fldStep (pair fldStep (pair (pair zs fs) us)) v ∧ rel (fld z f xs) v := by
  induction h with
  | nil =>
    exact ⟨zs,.seq (.pair (.seq .snd .snd) same) (.ifNil (.seq (.seq .snd .fst) .fst)),hz⟩
  | @cons x u xs w hx hw ih =>
    obtain ⟨r,call,hr⟩ := ih
    obtain ⟨c,g,hg⟩ := hf x u hx
    obtain ⟨d,k,hk⟩ := hg xs w hw
    obtain ⟨v,out,hv⟩ := hk _ r hr
    refine ⟨v,.seq (.pair (.seq .snd .snd) same) (.ifPair ?_),hv⟩
    exact .seq (.pair
      (.seq (.pair
        (.seq (.pair (.seq (.seq .snd .fst) .snd) (.seq (.seq .snd .snd) .fst)) (.eval g))
        (.seq (.seq .snd .snd) .snd)) (.eval k))
      (.seq (.pair .fst (.pair .fst (.pair (.seq .snd .fst) (.seq (.seq .snd .snd) .snd))))
        (.eval call))) (.eval out)

instance trFld : Tr (@fld α β) := by
  apply Tr.cur (f:=fun p : β × (α → List α → β → β) => fld p.1 p.2)
  apply Tr.cur (f:=fun p : (β × (α → List α → β → β)) × List α => fld p.1.1 p.1.2 p.2)
  refine ⟨C (P (K fldStep) D) fldStep,?_⟩
  rintro ⟨⟨z,f⟩,xs⟩ _ ⟨_,us,rfl,⟨zs,fs,rfl,hz,hf⟩,hxs⟩
  obtain ⟨v,hv,hr⟩ := runFld (z:=z) (f:=f) (xs:=xs) hz hf hxs
  exact ⟨v,.seq (.pair .k same) hv,hr⟩

private theorem transfer {f g : α} (eq : f = g) (h : Tr g) : Tr f := eq.symm ▸ h

instance trFoldr : Tr (@List.foldr α β) := by
  have eq : @List.foldr α β = fun f z => fld z (fun x _ y => f x y) := by
    funext f z xs
    induction xs <;> simp_all [fld]
  apply transfer eq
  track


instance trFoldl : Tr (@List.foldl α β) := by
  have eq : @List.foldl α β = fun f z xs =>
      fld (fun a : α => a) (fun x _ k a => k (f a x)) xs z := by
    funext f z xs
    induction xs generalizing z <;> simp_all [fld]
  apply transfer eq
  track

instance trMap : Tr (@List.map α β) := by
  have eq : @List.map α β = fun f => fld [] (fun x _ ys => f x :: ys) := by
    funext f xs
    induction xs <;> simp_all [fld]
  apply transfer eq
  track

instance trLength : Tr (@List.length α) := by
  have eq : @List.length α = fld 0 (fun _ _ n => Nat.succ n) := by
    funext xs
    induction xs <;> simp_all [fld]
  apply transfer eq
  track

instance trTail : Tr (@List.tail α) := by
  have eq : @List.tail α = fld [] (fun _ xs _ => xs) := by funext xs; cases xs <;> rfl
  apply transfer eq
  track

instance trHeadD : Tr (@List.headD α) := by
  have eq : @List.headD α = fun xs z => fld z (fun x _ _ => x) xs := by
    funext xs z; cases xs <;> rfl
  apply transfer eq
  track

instance trHeadQ : Tr (@List.head? α) := by
  have eq : @List.head? α = fld none (fun x _ _ => some x) := by funext xs; cases xs <;> rfl
  apply transfer eq
  track

instance trAppend : Tr (@List.append α) := by
  have eq : @List.append α = fun xs ys => List.foldr List.cons ys xs := by
    funext xs ys
    induction xs <;> simp_all [List.append]
  apply transfer eq
  track

instance trHAppend : Tr (fun (xs ys : List α) => xs ++ ys) := trAppend

instance trReverse : Tr (@List.reverse α) := by
  have eq : @List.reverse α = fld [] (fun x _ ys => List.append ys [x]) := by
    funext xs
    induction xs <;> simp_all [fld,List.append_eq]
  apply transfer eq
  track

instance trReplicate : Tr (@List.replicate α) := by
  have eq : @List.replicate α = fun n x => iter [] (fun _ ys => x :: ys) n := by
    funext n x
    induction n <;> simp_all [iter,List.replicate_succ]
  apply transfer eq
  track

instance trRange : Tr List.range := by
  have eq : List.range = iter [] (fun i ys => List.append ys [i]) := by
    funext n
    induction n <;> simp_all [iter,List.range_succ,List.append_eq]
  apply transfer eq
  track

instance trDrop : Tr (@List.drop α) := by
  have eq : @List.drop α = fun n xs => iter xs (fun _ ys => List.tail ys) n := by
    funext n xs
    induction n with
    | zero => simp [iter]
    | succ n ih => rw [iter,← ih,←List.drop_one,List.drop_drop]
  apply transfer eq
  track

instance trListGetD : Tr (@List.getD α) := by
  have eq : @List.getD α = fun xs n x => (xs.drop n).headD x := by
    funext xs n x
    rw [List.headD_eq_head?_getD,List.head?_drop,List.getD_eq_getElem?_getD]
  apply transfer eq
  track

instance trTake : Tr (@List.take α) := by
  have eq : @List.take α = fun n xs => iter []
      (fun i ys => opt ys (fun x => List.append ys [x]) ((xs.drop i).head?)) n := by
    funext n xs
    induction n with
    | zero => simp [iter]
    | succ n ih =>
      rw [iter,← ih,List.take_succ,List.head?_drop]
      cases xs[n]? <;> simp [opt,List.append_eq]
  apply transfer eq
  track

instance trFlatMap : Tr (@List.flatMap α β) := by
  have eq : @List.flatMap α β = fun f => fld [] (fun x _ ys => List.append (f x) ys) := by
    funext f xs
    induction xs <;> simp_all [fld,List.append_eq]
  apply transfer eq
  track

instance trFilter : Tr (@List.filter α) := by
  have eq : @List.filter α = fun p => fld [] (fun x _ ys => pick (p x) (x :: ys) ys) := by
    funext p xs
    induction xs <;> simp_all [fld,List.filter_cons,pick]
  apply transfer eq
  track

instance trFilterMap : Tr (@List.filterMap α β) := by
  have eq : @List.filterMap α β = fun f => fld []
      (fun x _ ys => opt ys (fun y => y :: ys) (f x)) := by
    funext f xs
    induction xs with
    | nil => rfl
    | cons x xs ih => cases e : f x <;> simp [fld,e,ih,opt]
  apply transfer eq
  track

instance trFind : Tr (@List.find? α) := by
  have eq : @List.find? α = fun p => fld none (fun x _ y => pick (p x) (some x) y) := by
    funext p xs
    induction xs with
    | nil => rfl
    | cons x xs ih => cases e : p x <;> simp [fld,e,ih,pick]
  apply transfer eq
  track

instance trAny : Tr (@List.any α) := by
  have eq : @List.any α = fun xs p => fld false (fun x _ y => p x || y) xs := by
    funext xs p
    induction xs <;> simp_all [fld]
  apply transfer eq
  track

instance trAll : Tr (@List.all α) := by
  have eq : @List.all α = fun xs p => fld true (fun x _ y => p x && y) xs := by
    funext xs p
    induction xs <;> simp_all [fld]
  apply transfer eq
  track

instance trIsEmpty : Tr (@List.isEmpty α) := by
  have eq : @List.isEmpty α = fld true (fun _ _ _ => false) := by funext xs; cases xs <;> rfl
  apply transfer eq
  track

instance trMinQ [Min α] [Tr (min : α → α → α)] : Tr (@List.min? α _) := by
  have eq : @List.min? α _ = fld none (fun x xs _ => some (xs.foldl min x)) := by
    funext xs
    cases xs <;> simp [fld,List.min?_cons']
  apply transfer eq
  track

instance trMaxQ [Max α] [Tr (max : α → α → α)] : Tr (@List.max? α _) := by
  have eq : @List.max? α _ = fld none (fun x xs _ => some (xs.foldl max x)) := by
    funext xs
    cases xs <;> simp [fld,List.max?_cons']
  apply transfer eq
  track

instance trRangeStep : Tr (@List.range') := by
  have eq : @List.range' = fun s n d => iter (fun _ : Nat => ([] : List Nat))
      (fun _ f i => i :: f (i+d)) n s := by
    funext s n d
    induction n generalizing s with
    | zero => simp [iter]
    | succ n ih => rw [List.range'_succ,iter,ih]
  apply transfer eq
  track

instance trMerge : Tr (@List.merge α) := by
  have eq : @List.merge α = fun xs ys le =>
      fld (fun t => t) (fun x xt k =>
        fld (x :: xt) (fun y yt v => pick (le x y) (x :: k (y :: yt)) (y :: v))) xs ys := by
    funext xs ys le
    induction xs generalizing ys with
    | nil => simp [fld]
    | cons x xs ix =>
      induction ys with
      | nil => simp [fld]
      | cons y ys iy => rw [List.merge,fld,fld,ix,iy]; rfl
  apply transfer eq
  track

private def splitSort (le : α → α → Bool) (n : Nat) :=
  iter (fun s : List α => s)
    (fun _ recSort xs =>
      let m := Nat.succ xs.length / 2
      pick (Nat.ble xs.length 1) xs
        (List.merge (recSort (xs.take m)) (recSort (xs.drop m)) le)) n

omit [Rep α] in
private theorem splitSort_ok (le : α → α → Bool) (n : Nat) (xs : List α) (h : xs.length ≤ n) :
    List.mergeSort xs le = splitSort le n xs := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this,splitSort,iter]
  | succ n ih =>
    change List.mergeSort xs le = pick (Nat.ble xs.length 1) xs
      (List.merge (splitSort le n (xs.take (xs.length.succ/2)))
        (splitSort le n (xs.drop (xs.length.succ/2))) le)
    match xs with
    | [] => rw [List.mergeSort]; rfl
    | [x] => rw [List.mergeSort]; rfl
    | x :: y :: tl =>
      simp only [List.length_cons] at h
      rw [List.mergeSort]
      simp only [List.MergeSort.Internal.splitInTwo,List.splitAt_eq]
      simp only [List.length_cons]
      rw [← ih _ (by rw [List.length_take]; omega),
        ← ih _ (by rw [List.length_drop]; simp only [List.length_cons]; omega)]
      rfl

instance trMergeSort : Tr (@List.mergeSort α) := by
  have eq : @List.mergeSort α = fun xs le => splitSort le xs.length xs := by
    funext xs le
    exact splitSort_ok le _ xs (Nat.le_refl _)
  apply transfer eq
  unfold splitSort
  track

instance trSum [Add α] [Zero α] [Tr (@HAdd.hAdd α α α _)] [Tr (0 : α)] :
    Tr (@List.sum α _ _) := by
  unfold List.sum
  track

end Balance_Game.Bare

