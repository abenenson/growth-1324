module

public import Growth1324.Lower.Finite.Pages.Lanes.ReaderNumbers

/-! # The common divisor of a matched row

The exponential of the bulk reader has no scale of its own,
so its rate carries two factors of `D`. That rate and every
debit are multiples of `cut`. Each constant is evaluated
once, in a closed equation. Every other step is over
variables, and `D` stays folded. No Mathlib import is
needed.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Shard.Cut
open Domino.Matched
open Axes (S View)

/-! ## Closed equations -/

def cut : Nat := D^2 * 2^17

/-- Half of `B + penalty`. It is odd. -/
def half : Nat := 2251799847501825

theorem cut_pos : 0 < cut := by decide +kernel
theorem rate_unit : D*D*S*B = cut*2^72 := by decide +kernel
theorem debit_unit : (B+penalty)*D^3 = cut*(half*5^16) := by decide +kernel
theorem plus_unit : B*D^3 = cut*(2^35*D) := by decide +kernel
theorem cap_unit : D^3*S*B = cut*(D*2^72) := by decide +kernel

attribute [local irreducible] Domino.Matched.D Domino.Matched.B Domino.Matched.penalty
  Domino.Matched.Axes.S cut half

/-! ## Products over variables -/

theorem rate_move (c u s t d : Nat) : c*u*s*t*d*u = u*u*s*t*(c*d) := by ac_rfl
theorem rate_pack (g m c d : Nat) : g*m*(c*d) = g*(c*m*d) := by ac_rfl
theorem cap_move (f g m d : Nat) : f*(g*m*d) = g*(f*(m*d)) := by ac_rfl
/-- The partner comes first in `Page.rate`. -/
theorem partner_first (b c u s t d : Nat) : b*c*u*s*t*d = c*u*s*t*d*b := by ac_rfl
/-- The partner comes second in `rateOf`. -/
theorem partner_second (c b u s t d : Nat) : c*b*u*s*t*d = c*u*s*t*d*b := by ac_rfl

/-! ## Rate -/

/-- The rate of a row without the partner budget. It has one factor of `D`. The other
one is the scale of `expUp`. -/
def rowRate (c d : Nat) : Nat := c*D*S*B*d

/-- The rate that the bulk reader stores. -/
def storedRate (c d : Nat) : Nat := c*2^72*d

/-- The bulk factors: `(c*D*S*B*d)*D = (D^2*2^17)*(c*2^72*d)`. -/
theorem rate_split (c d : Nat) : rowRate c d * D = cut * storedRate c d := by
  calc
    rowRate c d * D = D*D*S*B*(c*d) := rate_move c D S B d
    _ = cut*2^72*(c*d) := by rw [rate_unit]
    _ = cut * storedRate c d := rate_pack cut (2^72) c d

theorem rate_exact (c d : Nat) :
    rowRate c d * D / cut = storedRate c d ∧ rowRate c d * D % cut = 0 := by
  rw [rate_split]
  exact ⟨Nat.mul_div_cancel_left _ cut_pos, Nat.mul_mod_right _ _⟩

theorem page_rate (d : Nat) (c : Column) (p : Page) (i : Nat) :
    p.rate d c i = rowRate c.budget d * field p.budget 64 i :=
  partner_first (field p.budget 64 i) c.budget D S B d

/-! ## Debit -/

def storedDebit (q : Nat) : Nat := half*5^16*q

theorem debit_split (q : Nat) : (B+penalty)*q*D^3 = cut * storedDebit q := by
  calc
    (B+penalty)*q*D^3 = (B+penalty)*D^3*q := Nat.mul_right_comm (B+penalty) q (D^3)
    _ = cut*(half*5^16)*q := by rw [debit_unit]
    _ = cut * storedDebit q := Nat.mul_assoc cut (half*5^16) q

theorem debit_exact (q : Nat) :
    (B+penalty)*q*D^3 / cut = storedDebit q ∧ (B+penalty)*q*D^3 % cut = 0 := by
  rw [debit_split]
  exact ⟨Nat.mul_div_cancel_left _ cut_pos, Nat.mul_mod_right _ _⟩

theorem page_debit (p : Page) (i : Nat) :
    p.debit i = cut * storedDebit (field p.minus 192 i) := debit_split _

/-! ## Credit and cap -/

theorem plus_split (p : Nat) : B*p*D^3 = cut*(2^35*D*p) := by
  calc
    B*p*D^3 = B*D^3*p := Nat.mul_right_comm B p (D^3)
    _ = cut*(2^35*D)*p := by rw [plus_unit]
    _ = cut*(2^35*D*p) := Nat.mul_assoc cut (2^35*D) p

/-- The channel part of a credit divides exactly. Only the single sums `e` are rounded. -/
theorem credit_floor (p e : Nat) : (B*p*D^3 + e)/cut = 2^35*D*p + e/cut := by
  rw [plus_split, Nat.mul_add_div cut_pos]

/-- The scaled quote term of the `QuoteTie` cap is a multiple of `cut`. -/
theorem cap_split (f d : Nat) : f*(D^3*S*B*d) = cut*(f*(D*2^72*d)) := by
  rw [cap_unit]
  exact cap_move f cut (D*2^72) d

/-! ## The equation of the reader in use -/

section Offer
variable (o : Offer) (a : Axes) (cache : View) (mode i j : Nat)

theorem offer_rate : rateOf o a i j = rowRate (o.budget i) (unitOf o a) * o.budget j :=
  partner_second (o.budget i) (o.budget j) D S B (unitOf o a)

theorem offer_debit : debitOf o a cache mode i j =
    cut * storedDebit (o.answer a cache mode i j true) := debit_split _

/-- `Offer.enough` with the partner budget split off, by `enough_iff`. -/
theorem enough_row : o.enough a cache mode i j = true ↔
    rowRate (o.budget i) (unitOf o a) * o.budget j * expUp (o.score i j) +
      debitOf o a cache mode i j ≤ creditOf o a cache mode i j := by
  rw [enough_iff, offer_rate]

end Offer
end Domino.Shard.Cut
