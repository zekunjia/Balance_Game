import Balance_Game.StackControl
import Balance_Game.Turing

/-! The explicit finite-state controller and its expansion to Turing rows.

The tape layout is A ·3· B ·3· C ·3· D ·3, with bit symbols 1,2. In
main mode the head is at the first symbol. A scan skips whole fields.
Push shifts the skipped prefix one cell left, carrying one symbol.
Pop shifts it one cell right, reading each symbol before overwriting
its neighbour. The blank just outside the prefix ends either sweep. -/
namespace Balance_Game.Stack.Tape
open Balance_Game.Machine.Turing

inductive Mode where
  | boot | fill | last
  | main (q : Address)
  | seek (q : Address) (n : Nat)
  | back (q : Address)
  | add (q : Address) (b : Nat)
  | remove (q : Address)
  | copy (q : Address) (b : Nat)
  | retire (q : Address)
  | finish (q : Address)
  deriving DecidableEq

abbrev Action := Nat × Move × Mode

def count : Reg → Nat
  | .a => 0
  | .b => 1
  | .c => 2
  | .d => 3

def dispatch (q : Address) (a : Nat) : Op → Action
  | .jump k => (a,.stay,.main k)
  | .add r _ _ | .take r _ _ _ => (a,.stay,.seek q (count r))

def operate (a : Nat) : Op → Action
  | .jump k => (a,.stay,.main k)
  | .add _ b k => (a,.left,.add k (symbol b))
  | .take _ e f g =>
    if a = 3 then (a,.left,.back e)
    else (a,.left,.remove (if a = 1 then f else g))

def act (c : Cmd) (a : Nat) : Mode → Action
  | .boot => if a = 0 then (3,.right,.fill) else (a,.right,.boot)
  | .fill => (3,.right,.last)
  | .last => (3,.left,.back [c])
  | .main q => dispatch q a (decode q)
  | .seek q 0 => operate a (decode q)
  | .seek q (n+1) => (a,.right,.seek q (if a = 3 then n else n+1))
  | .back q => if a = 0 then (0,.right,.main q) else (a,.left,.back q)
  | .add q b => if a = 0 then (b,.stay,.main q) else (b,.left,.add q a)
  | .remove q => if a = 0 then (0,.right,.finish q) else (a,.right,.copy q a)
  | .copy q b => (b,.left,.retire q)
  | .retire q => (a,.left,.remove q)
  | .finish q => (0,.right,.main q)

def modes (q : Address) : List Mode :=
  [.main q,.back q,.remove q,.retire q,.finish q] ++
  (List.range 4).flatMap (fun b => [.seek q b,.add q b,.copy q b])

def allModes (c : Cmd) : List Mode :=
  [.boot,.fill,.last] ++ (labels [c]).flatMap modes

def Present (c : Cmd) : Mode → Prop
  | .boot | .fill | .last => True
  | .main q | .back q | .remove q | .retire q | .finish q => q ∈ labels [c]
  | .seek q b | .add q b | .copy q b => q ∈ labels [c] ∧ b < 4

theorem listed {c : Cmd} {m : Mode} (h : Present c m) : m ∈ allModes c := by
  cases m <;> simp only [Present] at h
  case boot | fill | last => exact List.mem_append_left _ (by simp)
  all_goals first
    | exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,h,by simp [modes]⟩)
    | exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,h.1,
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,List.mem_range.mpr h.2,by simp⟩)⟩)

def number (c : Cmd) : Mode → Nat
  | .main [] => 0
  | .boot => 1
  | m => (allModes c).idxOf m + 2

private theorem idx {α : Type} [DecidableEq α] {x : α} {xs : List α}
    (h : x ∈ xs) : xs[xs.idxOf x]? = some x := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases e : a = x
    · subst a; simp
    · have no : (a == x) = false := by simp [e]
      simp [List.idxOf_cons,no,ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))]

private theorem num_cases {c : Cmd} {m : Mode} (h : Present c m) :
    (number c m = 0 ∧ m = .main []) ∨ (number c m = 1 ∧ m = .boot) ∨
      (2 ≤ number c m ∧ (allModes c)[number c m - 2]? = some m) := by
  have i := idx (listed h)
  unfold number
  split
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr (.inl ⟨rfl,rfl⟩)
  · exact .inr (.inr ⟨by omega, by simpa using i⟩)

private theorem number_inj {c : Cmd} {m n : Mode} (hm : Present c m) (hn : Present c n)
    (eq : number c m = number c n) : m = n := by
  have h := num_cases hm
  have g := num_cases hn
  grind

def row (c : Cmd) (m : Mode) (a : Nat) : Row :=
  let (b,d,n) := act c a m
  ⟨number c m,a,b,d,number c n⟩

def compile (c : Cmd) : Program :=
  (allModes c).flatMap fun m => (List.range 4).map (row c m)

private theorem present_of_mem {c : Cmd} {m : Mode} (h : m ∈ allModes c) : Present c m := by
  rcases List.mem_append.mp h with h|h
  · simp at h
    rcases h with rfl|rfl|rfl <;> trivial
  obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp h with h|h
  · simp at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> exact hq
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
  simp at h
  rcases h with rfl|rfl|rfl <;> exact ⟨hq,List.mem_range.mp hb⟩

def cf (c : Cmd) (m : Mode) (l : List Nat) (a : Nat) (r : List Nat) : Config :=
  ⟨number c m,l,a,r⟩

private theorem found {c : Cmd} {m : Mode} (hm : Present c m) (l : List Nat) {a : Nat}
    (ha : a < 4) (r : List Nat) : rule (compile c) (cf c m l a r) = some (row c m a) := by
  unfold rule
  cases eq : (compile c).find? (fun b =>
      b.state == (cf c m l a r).state && b.read == (cf c m l a r).head) with
  | none =>
    have mem : row c m a ∈ compile c :=
      List.mem_flatMap.mpr ⟨m,listed hm,List.mem_map.mpr ⟨a,List.mem_range.mpr ha,rfl⟩⟩
    exact False.elim (List.find?_eq_none.mp eq _ mem (by simp [row,cf]))
  | some b =>
    obtain ⟨n,hn,hit⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some eq)
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hit
    have proper := List.find?_some eq
    simp only [row,cf,Bool.and_eq_true,beq_iff_eq] at proper
    rw [number_inj (present_of_mem hn) hm proper.1, proper.2]

def execute (c : Cmd) (l r : List Nat) : Action → Config
  | (a,.stay,m) => cf c m l a r
  | (a,.left,m) => cf c m l.tail (l.headD 0) (a::r)
  | (a,.right,m) => cf c m (a::l) (r.headD 0) r.tail

theorem tick_eq {c : Cmd} {m : Mode} (hm : Present c m) (live : m ≠ .main [])
    (l : List Nat) {a : Nat} (ha : a < 4) (r : List Nat) :
    tick (compile c) (cf c m l a r) = execute c l r (act c a m) := by
  have ne : (cf c m l a r).state ≠ 0 := by
    change number c m ≠ 0
    have := num_cases hm
    grind
  rw [tick,if_neg ne,found hm l ha r]
  simp only [row]
  cases act c a m with
  | mk b p =>
    obtain ⟨d,k⟩ := p
    cases d <;> rfl

end Balance_Game.Stack.Tape
