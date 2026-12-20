import Balance_Game.Evaluator

/-!
## Clock locality

Executing a decoder at t reads the supplied machine tables only through
clock t. This includes the nested priority records in a search gate,
serialization of stream inputs, and plays against the balance strategy.
-/

namespace Balance_Game.Machine
open Balance_Game.Degrees Balance_Game.Degrees.Compiler

private def Through {α : Type} (t : Nat) (U V : Nat → α) := ∀ i, i ≤ t → U i = V i

private theorem serial_eq {t} {X Y : Stream} (eq : Through t X Y) :
    Through t (serial X) (serial Y) := by
  intro i hi
  unfold serial
  cases e : frame i with
  | none => rfl
  | some s =>
    have hs := List.find?_some e
    simp only [decide_eq_true_eq] at hs
    have st := Nat.le_trans (Nat.le_mul_self s) (Nat.le_trans hs.1 hi)
    simp only [eq _ st]

private theorem hist_eq {t} {x y : Schedule} (eq : Through t x y) (σ : Balance.Strategy) :
    Through t (history σ x) (history σ y) := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [history,history,ih (by omega),eq i (by omega)]

private theorem play_eq {t} {X Y : Stream} (eq : Through t X Y)
    (σ : Balance.Strategy) (b : Balance.Letter) :
    Through t (played σ (serial X) b) (played σ (serial Y) b) := by
  intro i hi
  simp only [played, trace, hist_eq (serial_eq eq) σ i hi]

private theorem report_eq {t} {X Y : Stream} (eq : Through t X Y) :
    Through t (reported (serial X)) (reported (serial Y)) := by
  let idle : Balance.Strategy := fun _ _ => none
  rw [←inputs_eq idle,←inputs_eq idle]
  exact play_eq eq idle _

private theorem trial_eq {M N : Machines} {s : Nat}
    (eq : ∀ r p w, raw M r p w s = raw N r p w s) (r : Order) (e) (x y : Word) :
    trial M r e s x y = trial N r e s x y := by
  have er := eq .rel
  have ep (p) := eq .plain p []
  have ef (p) := eq .pf p []
  simp only [raw] at er ep ef
  cases r <;> simp only [trial,absTest,current,lengths,er,ep,ef]

private theorem build_eq {M N : Machines} {X X' Y Y' : Stream} {t : Nat}
    (eq : ∀ s, s ≤ t → ∀ r p w, raw M r p w s = raw N r p w s)
    (hx : Through t X X') (hy : Through t Y Y') (r : Order) :
    Through t (build (trial M) r X Y) (build (trial N) r X' Y') := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have il : i ≤ t := by omega
    have p (d : SetBits) : checked (trial M) r X Y i d =
        checked (trial N) r X' Y' i d := by
      funext j n
      simp only [checked,hx i il,hy i il,trial_eq (eq i il)]
    rw [build, build, ih il]
    simp only [p,hy i il,hy _ hi]

private theorem changes_eq {t} {X Y : Stream} (eq : Through t X Y) (n : Nat) :
    Through t (changes X n) (changes Y n) := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have il : i ≤ t := by omega
    rw [changes, changes, ih il, eq _ il, eq _ hi]

private theorem scan_eq {t} {P Q : Nat → Bool} (eq : Through t P Q) :
    scan P t = scan Q t := by
  induction t with
  | zero => rw [scan,scan,eq 0 (by omega)]
  | succ i ih =>
    rw [scan,scan,ih (fun s hs => eq s (by omega)),eq (i+1) (by omega)]

private theorem search_eq {M N : Machines} {eff eff' : Stream → Prop}
    {X X' Y Y' : Stream} {t : Nat} {g : Gate M eff} {g' : Gate N eff'}
    (hx : Through t X X') (hy : Through t Y Y')
    (hg : ∀ n, Through t (allow g n) (allow g' n)) (S j : Nat) (p w : Word) :
    search X Y g S j p w t = search X' Y' g' S j p w t := by
  have m : scan (matchTest Y g S w) t = scan (matchTest Y' g' S w) t := by
    apply scan_eq
    intro i hi
    simp only [matchTest,hy i hi,hg _ i hi]
  unfold search
  rw [m]
  cases e : scan (matchTest Y' g' S w) t with
  | none => rfl
  | some s =>
    have hs := (scan_spec.mp e).1
    have a : scan (extraTest X w.length s j) t = scan (extraTest X' w.length s j) t := by
      apply scan_eq
      intro i hi
      simp only [extraTest,changes_eq hx _ _ hi,changes_eq hx _ _ hs]
    simp only [bind,Option.bind]
    rw [a]
    cases b : scan (extraTest X' w.length s j) t with
    | none => rfl
    | some u =>
      have hu := (scan_spec.mp b).1
      simp [hx u hu]

private theorem eval_eq (B : Basis) (σ : Balance.Strategy) {M N : Machines} {t}
    (eq : Agree M N t) (x : Term) : Through t (eval B σ M x) (eval B σ N x) := by
  induction x with
  | source i => exact fun _ _ => rfl
  | union x y hx hy =>
    intro i hi
    simp only [eval,cup,hx i hi,hy i hi]
  | pad b x hx =>
    intro i hi
    simp only [eval,hx i hi]
  | strip x hx =>
    intro i hi
    simp only [eval,hx i hi]
  | serial x hx => exact report_eq hx
  | reply x hx => exact play_eq hx σ _
  | priority r x y hx hy =>
    have b := build_eq (M:=M) (N:=N) (fun s hs r p w => eq r p w s hs) hx hy r
    intro i hi
    simp only [eval,admitted,b i hi]

private theorem test_eq (B : Basis) (σ : Balance.Strategy) {M N : Machines} {t}
    (eq : Agree M N t) (g : Test) (n : Nat) :
    Through t (allow (test B σ M g) n) (allow (test B σ N g) n) := by
  cases g with
  | always => exact fun _ _ => rfl
  | record r x y k =>
    have b := build_eq (M:=M) (N:=N) (fun s hs r p w => eq r p w s hs)
      (eval_eq B σ eq x) (eval_eq B σ eq y) r
    intro i hi
    simp only [test,allow,marks,b i hi]

/-- No call to any machine table with a clock above t can affect the answer. -/
theorem execute_local (B : Basis) (σ : Balance.Strategy) (h : Header) :
    Local (fun M => execute B σ M h) := by
  intro M N t eq r p w
  cases h with
  | post q =>
    have a (y : Word) : M.rel q y t = N.rel q y t := eq .rel q y t (Nat.le_refl _)
    simp only [execute,post,eq r p w t (Nat.le_refl _),a]
  | simulate x y g S j =>
    cases r with
    | rel =>
      exact search_eq (eval_eq B σ eq x) (eval_eq B σ eq y) (test_eq B σ eq g) S j p w
    | _ => rfl
  | _ => cases r <;> rfl

#print axioms execute_local

end Balance_Game.Machine
