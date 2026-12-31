module

public import Growth1324.Upper.Reader

/-! # The infinite sums become finite equations: the statements

A first descent can have any number of second-row vertices. These statements turn the sums over all these numbers into
finite equations. This file only states them. `Descents` and `Residuals` prove them. -/

@[expose] public section
noncomputable section
open Domino Finset
open scoped Classical

namespace Growth1324.Upper

variable (R : Reader)

/-- The mass of the first descents that end in the mask zero. -/
def rest (F : Domino.Forest) (i : Mask) : ℝ := ∑' g, if fall g i = 0 then H R g F i else 0
def restD (F : Domino.Forest) (i : Mask) : ℝ := ∑' g, if fall g i = 0 then D R g F i else 0
/-- The descents that end in another mask. They have at most seven second-row vertices. -/
def near (X : ℕ → Domino.Forest → Mask → ℝ) (F : Domino.Forest) (f : Mask → ℝ) (i : Mask) : ℝ :=
  ∑ g ∈ range 8, if fall g i = 0 then 0 else X g F i * f (fall g i)

/-- The first descents have nonnegative masses with a sum of at most one. -/
def Masses : Prop := ∀ R : Reader, (∀ g F i, 0 ≤ D R g F i ∧ D R g F i ≤ H R g F i) ∧
  (∀ F i, Summable fun g => H R g F i) ∧ ∀ F i, ∑' g, H R g F i ≤ 1
/-- The operator of the first descent has finitely many terms and one for the mask zero. -/
def DropSplit : Prop := ∀ (R : Reader) F f i, drop R F f i = near (H R) F f i + rest R F i * f 0
/-- The equation of the column zero. -/
def RestEquation : Prop := ∀ (R : Reader) F i,
  restD R F i = (if F = .nil ∧ down i = 0 then R.s * (1 - R.q i) else 0) +
    R.q i * ((cuts F).map fun p => near (D R) p.1 (rest R p.2) (up i) + restD R p.1 (up i) * rest R p.2 0).sum
/-- The step from `restD` to `rest`, one root after the other. -/
def RestStep : Prop := ∀ (R : Reader), (∀ i, rest R .nil i = restD R .nil i) ∧
  ∀ A B i, rest R (.node A B) i = R.α * rest R (A.join B) i + restD R (.node A B) i
/-- One residual test bounds the distance to the solution. It is used for the column zero, for the
survival values and for each backward gap. -/
def ResidualTest : Prop := ∀ (A : (Mask → ℝ) →ₗ[ℝ] (Mask → ℝ)) (ρ ε : ℝ) (b x y : Mask → ℝ),
  ρ < 1 → (∀ f i, |A f i| ≤ ρ * univ.sup' univ_nonempty fun j => |f j|) →
  (∀ i, x i = b i + A x i) → (∀ i, |y i - (b i + A y i)| ≤ ε) → ∀ i, |y i - x i| ≤ ε / (1 - ρ)
/-- A larger function has a larger backward value. -/
def BackMonotone : Prop := ∀ (R : Reader) f g, (∀ i, f i ≤ g i) → ∀ i, back R f i ≤ back R g i

end Growth1324.Upper
