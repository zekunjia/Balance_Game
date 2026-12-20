import Balance_Game.Transducer

namespace Balance_Game.Bare
open V

theorem Run.det {c : Code} {x y z : V} : Run c x y → Run c x z → y = z := by
  intro hx
  induction hx generalizing z with
  | id | zero | fst | snd => intro h; cases h; rfl
  | seq _ _ ih jh =>
    intro h; cases h with
    | seq a b =>
      cases ih a
      exact jh b
  | pair _ _ ih jh =>
    intro h; cases h with
    | pair a b => rw [ih a,jh b]
  | left _ ih => intro h; cases h with | left a => exact ih a
  | right _ ih => intro h; cases h with | right a => exact ih a
  | done _ ih =>
    intro h; cases h with
    | done a => exact (V.pair.inj (ih a)).2
    | more a _ => cases ih a
  | more _ _ ih jh =>
    intro h; cases h with
    | done a => cases ih a
    | more a b =>
      cases ih a
      exact jh b

/-- Total functions represented by the bare transducer language. -/
def Total (f : V → V) := ∃ c : Code, ∀ x, Run c x (f x)

theorem Total.input : Total (fun x => x) := ⟨.id,fun _ => .id⟩
theorem Total.constant (v : V) : Total (fun _ => v) := by
  induction v with
  | nil => exact ⟨.zero,fun _ => .zero⟩
  | pair x y h k =>
    obtain ⟨f,hf⟩ := h
    obtain ⟨g,hg⟩ := k
    exact ⟨.pair f g,fun z => .pair (hf z) (hg z)⟩

theorem Total.comp {f g} (h : Total f) (k : Total g) : Total (fun x => f (g x)) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨.seq b a,fun x => .seq (hb x) (ha _)⟩

theorem Total.join {f g} (h : Total f) (k : Total g) :
    Total (fun x => pair (f x) (g x)) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨.pair a b,fun x => .pair (ha x) (hb x)⟩

def nilCase : V → V → V → V
  | nil, y, _ => y
  | pair _ _, _, z => z

/-- The bare branch instruction receives only the tested object. To preserve
arbitrary other data at a nil test, use a two-step loop to select a suffix
of a finite list, then extract its first data field. -/
private def selectCode : Code :=
  .seq (.loop (.pair (.seq .fst .fst) .snd)) (.seq .fst .snd)

private def options (x y z : V) :=
  pair (pair x nil) (pair (pair (pair nil nil) z) (pair (pair nil y) nil))

private theorem select_run (x y z) :
    Run selectCode (options x y z) (nilCase x y z) := by
  cases x with
  | nil =>
    exact .seq (.more (.pair (.seq .fst .fst) .snd) (.done (.pair (.seq .fst .fst) .snd)))
      (.seq .fst .snd)
  | pair a b =>
    exact .seq (.done (.pair (.seq .fst .fst) .snd)) (.seq .fst .snd)

theorem Total.choose {f g h} (a : Total f) (b : Total g) (c : Total h) :
    Total (fun x => nilCase (f x) (g x) (h x)) := by
  have r : Total (fun x => options (f x) (g x) (h x)) :=
    (a.join (.constant nil)).join (((Total.constant (pair nil nil)).join c).join
      (((Total.constant nil).join b).join (.constant nil)))
  obtain ⟨d,hd⟩ := r
  exact ⟨.seq d selectCode,fun x => .seq (hd x) (select_run _ _ _)⟩

def V.car : V → V
  | nil => nil
  | pair x _ => x
def V.cdr : V → V
  | nil => nil
  | pair _ y => y

theorem Total.first {f} (h : Total f) : Total (fun x => (f x).car) := by
  obtain ⟨a,ha⟩ := h.choose (.constant (pair nil nil)) h
  refine ⟨.seq a .fst,fun x => .seq (ha x) ?_⟩
  dsimp only
  cases f x <;> exact .fst

theorem Total.second {f} (h : Total f) : Total (fun x => (f x).cdr) := by
  obtain ⟨a,ha⟩ := h.choose (.constant (pair nil nil)) h
  refine ⟨.seq a .snd,fun x => .seq (ha x) ?_⟩
  dsimp only
  cases f x <;> exact .snd

#print axioms Run.det
#print axioms Total.choose

end Balance_Game.Bare
