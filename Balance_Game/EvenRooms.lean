import Balance_Game.EvenExpose
import Balance_Game.EvenPolicy
import Balance_Game.EvenPolicyTrack
import Balance_Game.EvenTransfer

/-! An effective replacement for the existential service in Rooms.
The policy board accounts for requests with distinct endpoints. The
actual wallet also receives the credit from equal-endpoint requests.
Only the proofs use predicates over the entire forest. -/

namespace Balance_Game.Online
open Balance_Game.Forest Balance_Game.Transfer Balance_Game.Rounding
open Balance_Game.Policy Balance_Game.Bare
open Balance_Game.Rooms (totalIn charge capacity charge_le)

abbrev State := Board × Wallet × Counts × Counts

def Inv (s : State) (u v : Counts) : Prop :=
  (∀ b, Ok s.1 b) ∧ (∀ b, funds s.1 b ≤ s.2.1 b) ∧
  (∀ b, payments s.1 b ≤ totalIn u b) ∧ (∀ i, u i ≤ tickets) ∧
  safe s.2.1 u v ∧ s.2.2.1 = u ∧ s.2.2.2 = v

def serve (f : Board) (u : Block) (ws : List Block) (v : Block) : Block × Board :=
  if u = v then (u,f) else solve f u ws

theorem serve_spec {f : Board} {W : Wallet} {u v : Block} {ws : List Block}
    (ok : ∀ b, Ok f b) (le : ∀ b, funds f b ≤ W b) (r : Route u ws v)
    (cap : ∀ b, charge (payments f) u v b ≤ capacity b) :
    let p := serve f u ws v
    Path u p.1 ∧ Path p.1 v ∧ (∀ b, Ok p.2 b) ∧
    (∀ b, funds p.2 b ≤ pay W u v p.1 b) ∧
    (∀ b, payments p.2 b ≤ charge (payments f) u v b) := by
  by_cases eq : u = v
  · subst v
    simp only [serve, ↓reduceIte]
    refine ⟨.refl _, .refl _, ok, ?_, ?_⟩
    · intro b
      have := le b
      unfold pay delta
      split <;> omega
    · intro b
      unfold charge
      omega
  · simp only [serve, if_neg eq]
    obtain ⟨a,b,c,d,e⟩ := solve_spec ok r eq cap
    refine ⟨a,b,c,?_,?_⟩
    · intro j
      rw [e]
      have := le j
      unfold pay
      omega
    · intro j
      rw [d]
      exact Nat.le_refl _

def init : State := (Policy.zero, seed, fun _ => 0, fun _ => 0)

def step (s : State) (xs : List Nat) : List Nat × State :=
  let e := locateRoute xs
  let p := serve s.1 e.1 e.2.1 e.2.2
  let W' := pay s.2.1 e.1 e.2.2 p.1
  let u' := tick s.2.2.1 xs
  let z := descend W' u' s.2.2.2 p.1.h p.1.i
  ([z],p.2,W',u',tick s.2.2.2 [z])

def machine : FiveRooms where
  State := State
  init := init
  step := step
  Inv := Inv
  initial := ⟨zero_ok, fun _ => Int.le_refl _, fun _ => Nat.zero_le _,
    fun _ => Nat.zero_le _, initial_space, rfl, rfl⟩
  valid := by
    rintro ⟨f,W,u,v⟩ _ _ xs ⟨ok,le,d,hu,room,rfl,rfl⟩ ord len legal
    have route := locateRoute_spec ord len
    unfold step
    obtain ⟨U,ws,V,he⟩ : ∃ U ws V, locateRoute xs = (U,ws,V) :=
      ⟨_,_,_,rfl⟩
    rw [he] at route ⊢
    obtain ⟨x,hx,y,hy,ne,ux,vy,pat,inside⟩ := route
    have hle := charge_le hx hy ne ux vy d
    have hc := tick_le _ _ hu legal
    have cap (B : Block) : charge (payments f) U V B ≤ capacity B :=
      Nat.le_trans (hle B) (score_le _ _ _ hc)
    obtain ⟨pj,jv,ok',le',d'⟩ := serve_spec ok le pat cap
    let J := (serve f U ws V).1
    let z := descend (pay W U V J) (tick u xs) v J.h J.i
    obtain ⟨mem,avail,safe'⟩ := place hx hy ne ux vy J W u v room
      (fun b => Int.le_trans (funded ok' b) (le' b)) hc
    exact ⟨by simp,rfl,by simpa [InSpan] using inside J pj jv z mem,
      by simpa using avail, ok', le', fun b => Nat.le_trans (d' b) (hle b),
      hc,safe',rfl,rfl⟩

instance : Tr serve := by unfold serve; arithTrack
instance : Tr init := by unfold init; track
instance : Tr step := by unfold step; track

end Balance_Game.Online
