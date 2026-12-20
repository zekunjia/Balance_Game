import Balance_Game.Forest
import Balance_Game.Rounding
import Balance_Game.Even

/-! Sections 9, 12 and 13. Reduce the entire ordinary game to a single
local viability problem on the two forests. All finite-board choice is
avoided; forest paths live directly on the countable set of dyadic blocks. -/
namespace Balance_Game.Rooms
open Balance_Game.Forest Balance_Game.Transfer Balance_Game.Rounding

abbrev Ledger := Block → Nat

def charge (d : Ledger) (U V B : Block) : Nat :=
  d B + (if B = U then 1 else 0) + (if B = V then 1 else 0)

def capacity (B : Block) := tickets * 2^B.h

/-- A local invariant for §11. The two endpoints below are distinct.
This does not posit a strategy for the five-room or ordinary game. -/
structure PathInvariant where
  Holds : Ledger → Wallet → Prop
  zero : Holds (fun _ => 0) seed
  step : ∀ d w U V, Holds d w → Path U V → U ≠ V →
    (∀ B, charge d U V B ≤ capacity B) →
    ∃ J, Path U J ∧ Path J V ∧ (∀ B, 0 ≤ pay w U V J B) ∧
      Holds (charge d U V) (pay w U V J)

def Good (I : PathInvariant) (d : Ledger) (W : Wallet) : Prop :=
  (∀ B, 0 ≤ W B) ∧ ∃ d' w, I.Holds d' w ∧ (∀ B, d' B ≤ d B) ∧ ∀ B, w B ≤ W B

theorem good_init (I : PathInvariant) : Good I (fun _ => 0) seed :=
  ⟨fun _ => Int.natCast_nonneg _, _, _, I.zero, fun _ => Nat.le_refl _, fun _ => Int.le_refl _⟩

theorem service {I : PathInvariant} {d W} (U V : Block) (h : Good I d W)
    (path : Path U V) (cap : ∀ B, charge d U V B ≤ capacity B) :
    ∃ J, Path U J ∧ Path J V ∧ Good I (charge d U V) (pay W U V J) := by
  obtain ⟨nn,d',w,hw,hd,le⟩ := h
  have inc (B : Block) : d' B ≤ charge d U V B := by
    have := hd B
    unfold charge; omega
  by_cases he : U = V
  · subst V
    have gr (B : Block) : W B ≤ pay W U U U B := by
      unfold pay delta
      split <;> omega
    exact ⟨U,.refl _,.refl _, fun B => Int.le_trans (nn _) (gr _), d',w,hw,inc,
      fun B => Int.le_trans (le _) (gr _)⟩
  · have cm (B : Block) : charge d' U V B ≤ charge d U V B := by
      have := hd B
      unfold charge; omega
    obtain ⟨J,hj,hj',hn,hn'⟩ := I.step _ _ U V hw path he
      (fun b => Nat.le_trans (cm b) (cap b))
    have gr (B : Block) : pay w U V J B ≤ pay W U V J B := by
      have := le B
      unfold pay; omega
    exact ⟨J,hj,hj',fun B => Int.le_trans (hn _) (gr _),_,_,hn',cm,gr⟩

def totalIn (u : Counts) (B : Block) := score u B.lo (2^B.h)

theorem score_mono (u v : Counts) (h : ∀ i, u i ≤ v i) (a n : Nat) :
    score u a n ≤ score v a n := by
  induction n with
  | zero => simp [score]
  | succ n ih => rw [score, score]; exact Nat.add_le_add ih (h _)

theorem at_site {B : Block} {x : Nat} (hx : B.Has x) (u : Counts) :
    totalIn (tick u [x]) B = totalIn u B + 1 := by
  have hh : B.hi = B.lo + 2^B.h := Nat.succ_mul _ _
  unfold totalIn
  rw [score_tick_one, if_pos ⟨hx.1, by rw [← hh]; exact hx.2⟩]

theorem charge_le {xs : List Nat} {x y : Nat} {U V : Block} {d : Ledger} {u : Counts}
    (hx : x ∈ xs) (hy : y ∈ xs) (ne : x ≠ y) (hu : U.Has x) (hv : V.Has y)
    (base : ∀ B, d B ≤ totalIn u B) (B : Block) :
    charge d U V B ≤ totalIn (tick u xs) B := by
  have mono (z : Nat) (h : z ∈ xs) : totalIn (tick u [z]) B ≤ totalIn (tick u xs) B := by
    apply score_mono
    intro i
    simp only [tick, List.mem_singleton]
    split <;> split <;> first | omega | grind
  have hb := base B
  unfold charge
  split
  · rename_i eq
    subst B
    split
    · rename_i eq
      subst V
      have two : totalIn (tick (tick u [x]) [y]) U ≤ totalIn (tick u xs) U := by
        apply score_mono
        intro i
        simp only [tick, List.mem_singleton]
        split <;> split <;> split <;> first | omega | grind
      rw [at_site hv, at_site hu] at two
      omega
    · have h1 := mono x hx; rw [at_site hu] at h1; omega
  · split
    · rename_i eq
      subst B
      have h1 := mono y hy; rw [at_site hv] at h1; omega
    · rw [Nat.add_zero]
      apply Nat.le_trans hb
      apply score_mono
      intro i; unfold tick; split <;> omega

structure State where
  d : Ledger
  W : Wallet
  u : Counts
  v : Counts

def Inv (I : PathInvariant) (s : State) : Prop :=
  Good I s.d s.W ∧ (∀ B, s.d B ≤ totalIn s.u B) ∧
  (∀ i, s.u i ≤ tickets) ∧ safe s.W s.u s.v

def init : State := ⟨fun _ => 0,seed,fun _ => 0,fun _ => 0⟩

theorem initial (I : PathInvariant) : Inv I init :=
  ⟨good_init I,fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, initial_space⟩

def Legal (s : State) (xs : List Nat) := xs.Pairwise (· < ·) ∧ xs.length = 5 ∧
  ∀ x ∈ xs, s.u x < tickets

def Post (I : PathInvariant) (s : State) (xs : List Nat) (z : Nat × State) :=
  (∃ l ∈ xs, ∃ r ∈ xs, l ≤ z.1 ∧ z.1 ≤ r) ∧ s.v z.1 < credits ∧
  Inv I z.2 ∧ z.2.u = tick s.u xs ∧ z.2.v = tick s.v [z.1]

theorem one (I : PathInvariant) (s : State) (xs : List Nat)
    (hs : Inv I s) (hh : Legal s xs) : ∃ z, Post I s xs z := by
  obtain ⟨good, d, hu, room⟩ := hs
  obtain ⟨ord,len,ticketsLeft⟩ := hh
  obtain ⟨x,hx,y,hy,ne,U,V,ux,vy,pat,inside⟩ := expose ord len
  have hle := charge_le hx hy ne ux vy d
  have hc := tick_le _ _ hu ticketsLeft
  have cap (B : Block) : charge s.d U V B ≤ capacity B :=
    Nat.le_trans (hle B) (score_le _ _ _ hc)
  obtain ⟨J,pj,jv,good'⟩ := service U V good pat cap
  let W' := pay s.W U V J
  let z := descend W' (tick s.u xs) s.v J.h J.i
  obtain ⟨mem,avail,safe'⟩ := place hx hy ne ux vy J s.W s.u s.v room good'.1 hc
  exact ⟨(z,⟨charge s.d U V,W',tick s.u xs,tick s.v [z]⟩),
    inside J pj jv z mem, avail, ⟨good',hle,hc,safe'⟩,rfl,rfl⟩

/-- A fixed choice on the current input and current state, independent of
any future history. This existence theorem does not claim executability. -/
noncomputable def respond (I : PathInvariant) (s : State) (xs : List Nat) : Nat × State :=
  open Classical in
  if h : Inv I s ∧ Legal s xs then (one I s xs h.1 h.2).choose else (0,init)

noncomputable def rooms (I : PathInvariant) : FiveRooms where
  State := State
  init := init
  step s xs := let r := respond I s xs
               ([r.1],r.2)
  Inv s u v := Inv I s ∧ s.u = u ∧ s.v = v
  initial := ⟨initial I,rfl,rfl⟩
  valid := by
    rintro s _ _ xs ⟨hs,rfl,rfl⟩ ord len legal
    have pre : Inv I s ∧ Legal s xs := ⟨hs,ord,len,legal⟩
    have spec : Post I s xs (respond I s xs) := by
      rw [respond,dif_pos pre]
      exact (one I s xs pre.1 pre.2).choose_spec
    obtain ⟨span,hb,hi,hu,hv⟩ := spec
    exact ⟨by simp,rfl,by simpa [InSpan] using span,by simpa using hb,hi,hu,hv⟩

theorem even_of_path (I : PathInvariant) (k : Nat) (hk : threshold ≤ k) :
    Balance_Game.Even.Winning k (Balance_Game.Even.strategy (six (rooms I))) :=
  Balance_Game.Even.transfer (six (rooms I)) (by decide) (by decide) hk

theorem refutation_of_path (I : PathInvariant) :
    ∃ k ≥ 4, ∃ S, Balance_Game.Even.Winning k S :=
  ⟨2^119, by decide, _, even_of_path I _ (Nat.le_of_lt threshold_value.2)⟩

end Balance_Game.Rooms
