import Balance_Game.StackRows

/-! Correctness of the scans and shifts, including blank padding on the
left. The left zipper is always stored nearest-cell first. -/
namespace Balance_Game.Stack.Tape
open Balance_Game.Machine Balance_Game.Machine.Turing

inductive Trip (c : Cmd) : Config → Config → Prop where
  | refl : Trip c a a
  | step : tick (compile c) a = b → Trip c b d → Trip c a d

variable {c : Cmd} {q : Address} {a b d : Config}

theorem Trip.trans (h : Trip c a b) (g : Trip c b d) : Trip c a d := by
  induction h with
  | refl => exact g
  | step e _ ih => exact .step e (ih g)

theorem Trip.clock {p w : Word} {n : Nat} (h : Trip c a b) (e : Turing.clock (compile c) p w n = a) :
    ∃ j ≥ n, Turing.clock (compile c) p w j = b := by
  induction h generalizing n with
  | refl => exact ⟨n,Nat.le_refl _,e⟩
  | step h _ ih =>
    obtain ⟨m,le,g⟩ := ih (n:=n+1) (by rw [Turing.clock,e,h])
    exact ⟨m,by omega,g⟩

def fwd (c : Cmd) (m : Mode) (l r : List Nat) : Config :=
  cf c m l (r.headD 0) r.tail

def bwd (c : Cmd) (m : Mode) (l r : List Nat) : Config :=
  cf c m l.tail (l.headD 0) r

def Legal (xs : List Nat) := ∀ a ∈ xs, 0 < a ∧ a < 4
def Pad (xs : List Nat) := ∀ a ∈ xs, a = 0

variable {L Z R : List Nat}

theorem Pad.top (p : Pad Z) : Z.headD 0 = 0 := by
  cases Z with
  | nil => rfl
  | cons _ _ => exact p _ (List.mem_cons_self ..)

theorem Pad.tail (p : Pad Z) : Pad Z.tail := fun _ e => p _ (List.mem_of_mem_tail e)
theorem Pad.more (p : Pad Z) : Pad (0::Z) := by
  intro a h
  rcases List.mem_cons.mp h with rfl|e
  · rfl
  · exact p _ e

theorem Legal.head {z : Nat} (h : Legal (z::L)) : 0 < z ∧ z < 4 := h _ (List.mem_cons_self ..)
theorem Legal.tail {z : Nat} (h : Legal (z::L)) : Legal L := fun _ e => h _ (List.mem_cons_of_mem _ e)
theorem Legal.rev (h : Legal L) : Legal L.reverse := fun _ e => h _ (List.mem_reverse.mp e)
theorem Legal.append (h : Legal L) (g : Legal R) : Legal (L ++ R) := by
  intro x m
  exact (List.mem_append.mp m).elim (h x) (g x)
theorem Legal.prepend {z : Nat} (h : Legal L) (hz : 0 < z ∧ z < 4) : Legal (z::L) := by
  intro y m
  rcases List.mem_cons.mp m with rfl|e
  · exact hz
  · exact h _ e

theorem back (hq : q ∈ labels [c]) (good : Legal L) (p : Pad Z) (r : List Nat) :
    Trip c (bwd c (.back q) (L ++ Z) r)
      (fwd c (.main q) (0::Z.tail) (L.reverse ++ r)) := by
  induction L generalizing r with
  | nil =>
    simp only [List.nil_append,List.reverse_nil,bwd,p.top]
    apply Trip.step (tick_eq (m:=.back q) hq (by simp) _ (by decide : 0 < 4) _)
    exact .refl
  | cons z zs ih =>
    have hx := good.head
    simp only [List.cons_append,List.reverse_cons,List.append_assoc]
    apply Trip.step (tick_eq (m:=.back q) hq (by simp) _ hx.2 _)
    rw [act,if_neg (Nat.ne_of_gt hx.1)]
    exact ih good.tail _

theorem insert (hq : q ∈ labels [c]) (good : Legal L) (p : Pad Z)
    (r : List Nat) {z : Nat} (hz : z < 4) :
    Trip c (bwd c (.add q z) (L ++ Z) r)
      (fwd c (.main q) Z.tail (L.reverse ++ z :: r)) := by
  induction L generalizing z r with
  | nil =>
    simp only [List.nil_append,List.reverse_nil,bwd,p.top]
    apply Trip.step (tick_eq (m:=.add q z) ⟨hq,hz⟩ (by simp) _ (by decide : 0 < 4) _)
    exact .refl
  | cons a xs ih =>
    have hx := good.head
    simp only [List.cons_append,List.reverse_cons,List.append_assoc]
    apply Trip.step (tick_eq (m:=.add q z) ⟨hq,hz⟩ (by simp) _ hx.2 _)
    rw [act,if_neg (Nat.ne_of_gt hx.1)]
    exact ih good.tail _ hx.2

theorem remove (hq : q ∈ labels [c]) (good : Legal L) (p : Pad Z)
    (r : List Nat) {z : Nat} (hz : z < 4) :
    Trip c (bwd c (.remove q) (L ++ Z) (z :: r))
      (fwd c (.main q) (0::0::Z.tail) (L.reverse ++ r)) := by
  induction L generalizing z r with
  | nil =>
    simp only [List.nil_append,List.reverse_nil,bwd,p.top]
    apply Trip.step (tick_eq (m:=.remove q) hq (by simp) _ (by decide : 0 < 4) _)
    apply Trip.step (tick_eq (m:=.finish q) hq (by simp) _ hz _)
    exact .refl
  | cons a xs ih =>
    have hx := good.head
    simp only [List.cons_append,List.reverse_cons,List.append_assoc]
    apply Trip.step (tick_eq (m:=.remove q) hq (by simp) _ hx.2 _)
    rw [act,if_neg (Nat.ne_of_gt hx.1)]
    apply Trip.step (tick_eq (m:=.copy q a) ⟨hq,hx.2⟩ (by simp) _ hz _)
    apply Trip.step (tick_eq (m:=.retire q) hq (by simp) _ hx.2 _)
    exact ih good.tail _ hx.2


def field (x : Word) : List Nat := x.map symbol ++ [3]

theorem symbol_ok (b : Bool) : 0 < symbol b ∧ symbol b < 3 := by cases b <;> decide

theorem bit_cells (x : Word) : Legal (x.map symbol) := by
  intro i hi
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hi
  have := symbol_ok b
  omega

theorem field_ok (x : Word) : Legal (field x) :=
  (bit_cells x).append (by simp [Legal])

def pack (s : Store) := field s.a ++ field s.b ++ field s.c ++ field s.d

theorem pack_ok (s : Store) : Legal (pack s) :=
  (((field_ok _).append (field_ok _)).append (field_ok _)).append (field_ok _)

theorem nonempty (s : Store) : pack s ≠ [] := by simp [pack,field]

def beforeReg (s : Store) : Reg → List Nat
  | .a => []
  | .b => field s.a
  | .c => field s.a ++ field s.b
  | .d => field s.a ++ field s.b ++ field s.c

def afterReg (s : Store) : Reg → List Nat
  | .a => field s.b ++ field s.c ++ field s.d
  | .b => field s.c ++ field s.d
  | .c => field s.d
  | .d => []

theorem pre_ok (s : Store) (r : Reg) : Legal (beforeReg s r) := by
  cases r
  · simp [beforeReg,Legal]
  · exact field_ok _
  · exact (field_ok _).append (field_ok _)
  · exact ((field_ok _).append (field_ok _)).append (field_ok _)

theorem layout (s : Store) (r : Reg) :
    pack s = beforeReg s r ++ (field (get s r) ++ afterReg s r) := by
  cases r <;> simp [beforeReg,afterReg,pack,get,List.append_assoc]

theorem changed (s : Store) (r : Reg) (x : Word) :
    pack (put s r x) = beforeReg s r ++ (field x ++ afterReg s r) := by
  cases r <;> simp [beforeReg,afterReg,pack,put,List.append_assoc]

theorem seek_field (hq : q ∈ labels [c]) {n : Nat} (small : n < 3)
    (x : Word) (l r : List Nat) :
    Trip c (fwd c (.seek q (n+1)) l (field x ++ r))
      (fwd c (.seek q n) ((field x).reverse ++ l) r) := by
  induction x generalizing l with
  | nil =>
    apply Trip.step (tick_eq (m:=.seek q (n+1)) (show Present c (.seek q (n+1)) from ⟨hq,by omega⟩) (by simp) _ (by decide : 3 < 4) _)
    exact .refl
  | cons b bs ih =>
    have eq : field (b::bs) = symbol b :: field bs := rfl
    have h := symbol_ok b
    rw [eq,List.reverse_cons,List.append_assoc]
    apply Trip.step (tick_eq (m:=.seek q (n+1)) (show Present c (.seek q (n+1)) from ⟨hq,by omega⟩) (by simp) _
      (show symbol b < 4 by omega) _)
    rw [act,if_neg (show symbol b ≠ 3 by omega)]
    exact ih _

theorem seek_reg (hq : q ∈ labels [c]) (s : Store) (r : Reg) (z : List Nat) :
    Trip c (fwd c (.seek q (count r)) z (pack s))
      (fwd c (.seek q 0) ((beforeReg s r).reverse ++ z) (field (get s r) ++ afterReg s r)) := by
  cases r
  · rw [layout s .a]
    exact .refl
  · rw [layout s .b]
    exact seek_field hq (by decide : 0 < 3) _ _ _
  · simp only [count,pack,beforeReg,afterReg,get,List.reverse_append,List.append_assoc]
    exact (seek_field hq (by decide : 1 < 3) _ _ _).trans (seek_field hq (by decide : 0 < 3) _ _ _)
  · simp only [count,pack,beforeReg,afterReg,get,List.reverse_append,List.append_assoc,List.append_nil]
    refine (seek_field hq (by decide : 2 < 3) _ _ _).trans ?_
    refine (seek_field hq (by decide : 1 < 3) _ _ _).trans ?_
    simpa using seek_field hq (by decide : 0 < 3) s.c ((field s.b).reverse ++
      ((field s.a).reverse ++ z)) (field s.d)

def config (c : Cmd) (q : Address) (s : Store) (z : List Nat) :=
  fwd c (.main q) z (pack s)

private theorem walk_boot (xs : List Nat) (good : Legal xs) (l : List Nat) :
    Trip c (fwd c .boot l xs) (fwd c .boot (xs.reverse ++ l) []) := by
  induction xs generalizing l with
  | nil => exact .refl
  | cons x xs ih =>
    have pos := good.head
    rw [List.reverse_cons,List.append_assoc]
    apply Trip.step (tick_eq (m:=.boot) trivial (by simp) _ pos.2 _)
    rw [act,if_neg (Nat.ne_of_gt pos.1)]
    exact ih good.tail _

theorem boot (c : Cmd) (p w : Word) :
    Trip c (start p w) (config c [c] ⟨p,w,[],[]⟩ [0]) := by
  let xs := p.map symbol ++ 3 :: w.map symbol
  have good : Legal xs := (bit_cells p).append ((bit_cells w).prepend (by decide))
  apply (walk_boot xs good []).trans
  apply Trip.step (tick_eq (c:=c) (m:=.boot) trivial (by simp) _ (by decide : 0 < 4) _)
  apply Trip.step (tick_eq (c:=c) (m:=.fill) trivial (by simp) _ (by decide : 0 < 4) _)
  apply Trip.step (tick_eq (c:=c) (m:=.last) trivial (by simp) _ (by decide : 0 < 4) _)
  have hq : [c] ∈ labels [c] := Safe.here (Q:=labels [c]) fun _ m => m
  have r := back hq ((good.rev.prepend (z:=3) (by decide)).prepend (z:=3) (by decide))
    (Z:=[]) (by simp [Pad]) [3]
  simp only [List.reverse_cons,List.reverse_reverse,List.append_assoc] at r
  simpa [config,pack,field,xs,List.append_assoc] using r

end Balance_Game.Stack.Tape
