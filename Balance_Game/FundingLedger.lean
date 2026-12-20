import Balance_Game.Funding

/-!
§5. The hypotheses of Ledger are accounting identities and §4 bounds.
They do not include bounded scores, solvency or any service-count bound.
Crossing flows are divided by the ancestor product excluding the owner.
-/
namespace Balance_Game.Funding
open Balance_Game.Balance (Node L)

abbrev Entries := Nat → Node → Rat
abbrev Counts := Nat → Node → Nat

def children (v : Node) (f : Node → Rat) :=
  match v.ht with
  | 0 => (0 : Rat)
  | h+1 => f (L h v.idx) + f (Balance.R h v.idx)

def credit (v : Node) (S : Rat) := F (P v.ht) (rate v.ht) S
def multiplier (v : Node) (S : Rat) := G (P v.ht) (rate v.ht) S
def principal (v : Node) : Rat := if v.ht = 0 then P 0 else 0

structure Book where
  S : Entries
  pot : Entries
  spent : Entries
  variation : Entries
  site : Entries
  Z : Entries
  A : Entries
  B : Entries
  internal : Entries

variable (b : Book) (m : Counts)

def debit (n : Nat) (v : Node) :=
  b.spent (n+1) v - b.spent n v + (b.site (n+1) v - b.site n v)
def bill (n : Nat) (v : Node) :=
  (C v.ht : Rat) * (m n v : Rat)
def added (n : Nat) (v : Node) := bill m (n+1) v - bill m n v
def change (n : Nat) (v : Node) :=
  credit v (b.S (n+1) v) - credit v (b.S n v)
def g (n : Nat) (v : Node) := multiplier v (b.S n v)

structure Ledger (N : Nat) : Prop where
  initial : ∀ v, b.S 0 v = P v.ht
  empty : ∀ v, b.pot 0 v = 0 ∧ b.variation 0 v = 0 ∧ b.spent 0 v = 0
  score : ∀ n, n ≤ N → ∀ v, b.S n v = bill m n v + (b.pot n v - b.spent n v) +
    (principal v - b.site n v) + children v (fun w => credit w (b.S n w))
  deposit : ∀ n, n < N → ∀ v, b.pot (n+1) v = b.pot n v + reserve v.ht * absR (b.Z n v)
  variation : ∀ n, n < N → ∀ v, b.variation (n+1) v = b.variation n v +
    absR (g b (n+1) v - g b n v)
  update : ∀ n, n < N → ∀ v, b.S (n+1) v = b.S n v + bump (reserve v.ht) (b.Z n v)
  services : ∀ n, n < N → ∀ v, m n v ≤ m (n+1) v
  charged : ∀ n, n < N → ∀ v, 0 ≤ debit b n v
  siteBound : ∀ n, n ≤ N → ∀ v, b.site n v ≤ principal v
  variationBound : ∀ n, n < N → ∀ v, b.spent (n+1) v ≤ (T v.ht : Rat) * b.variation n v
  internalNonneg : ∀ n, n < N → ∀ v, 0 ≤ b.internal n v
  outgoing : ∀ n, n < N → ∀ v, 0 ≤ b.A n v
  incoming : ∀ n, n < N → ∀ v, 0 ≤ b.B n v
  crossed : ∀ n, n < N → ∀ v, b.A n v + b.B n v ≤ (K v.ht : Rat)
  expensive : ∀ n, n < N → ∀ v, (Q v.ht : Rat) ≤ g b n v → b.A n v = 0
  sends : ∀ n, n < N → ∀ v, g b n v * (2 * added m n v + children v (b.A n)) =
    b.A n v + b.internal n v
  receives : ∀ n, n < N → ∀ v, g b n v * (debit b n v + 4*children v (b.B n)) =
    4 * (b.B n v + b.internal n v)
