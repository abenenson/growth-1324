module

public import Growth1324.Lower.Finite.Copies.Gaps.OneInsertion
public import Growth1324.Lower.Finite.Copies.Scaled.ScaledPrices

/-! # Scaled copies with the step proved

The theorem `GapStep.paired_step` is the inequality `StepGain`, for the same
deletion, the same width test and every whole partner. With it the results on
copies need only the root test and the original tests of the sources.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Copy
open Forest Finset Jump
noncomputable section

variable {k g : ℕ} {r f e : ℝ} {c p q u v : Code}

/-- A deletion here is a slot there, with the same numbering. -/
theorem Deletes.slot (h : Deletes k c p) : GapStep.Slot k c p :=
  ⟨h.ends.2.symm,h.embeds.barrier⟩

theorem factor_eq (r : ℝ) (k : ℕ) (p : Code) :
    GapStep.factor (GapStep.cat r) p k = gain r k p := by
  unfold GapStep.factor gain high
  rw [one_div]
  rfl

/-- The step, with no hypothesis beyond the root test. -/
theorem stepGain (hr : SmallRoot g r) : StepGain g r := fun k c p h hc hp q hq ↦ by
  have := h.inner
  have := h.len
  rw [← factor_eq]
  exact GapStep.paired_step hr h.slot h.first (by omega) hc hp hq

namespace Route

theorem source_le (hr : SmallRoot g r) (h : Route r c p f) (hc : Whole c) (hq : Whole q) :
    f * paired (rate g) (den g r) c q ≤ paired (rate g) (den g r) p q :=
  h.left_le hr (stepGain hr) hc hq

theorem pair_le (hr : SmallRoot g r) (h : Route r c p f) (h' : Route r u v e)
    (hc : Whole c) (hu : Whole u) :
    f * e * paired (rate g) (den g r) c u ≤ paired (rate g) (den g r) p v :=
  h.both_le hr (stepGain hr) h' hc hu

end Route
end
end Domino.Checker.Direct.Cuts.Copy

namespace Domino.Checker.Direct.Cuts.Jump.Prices.Copies
open Finset Real Copy
noncomputable section

variable {ι τ : Type} {g : ℕ} {r : ℝ} {p q : Code} {b : Prices ι} (K : Copies r b τ)

/-- One ordered pair of copies, from the one original test of its sources. -/
theorem pair_paid (hr : SmallRoot g r) (s t : τ)
    (test : b.budget (K.src s) * b.budget (K.src t) * exp (b.score (K.src s) (K.src t)) ≤
      paired (rate g) (den g r) (b.code (K.src s)) (b.code (K.src t))) :
    K.budget s * K.budget t * exp (b.score (K.src s) (K.src t)) ≤
      paired (rate g) (den g r) (K.shape s) (K.shape t) :=
  K.pair_le hr (stepGain hr) s t test

/-- A copy with itself, from the diagonal test of its source. -/
theorem self_paid (hr : SmallRoot g r) (t : τ)
    (test : b.budget (K.src t) * b.budget (K.src t) * exp (b.score (K.src t) (K.src t)) ≤
      paired (rate g) (den g r) (b.code (K.src t)) (b.code (K.src t))) :
    K.budget t * K.budget t * exp (b.score (K.src t) (K.src t)) ≤
      paired (rate g) (den g r) (K.shape t) (K.shape t) :=
  K.pair_paid hr t t test

/-- **Scaled copies pass every ordered test.** Diagonal, mixed and reversed
pairs are all instances of the one conclusion. -/
theorem prices_checked (hr : SmallRoot g r) (test : b.Checked (rate g) (den g r)) :
    K.prices.Checked (rate g) (den g r) :=
  K.checked hr (stepGain hr) test

variable [Fintype τ]

theorem rows_paid (hr : SmallRoot g r) (test : b.Checked (rate g) (den g r)) {M N : τ → ℝ}
    (x : K.prices.Row (rate g) (den g r) p M) (y : K.prices.Row (rate g) (den g r) q N) :
    K.prices.charge M N ≤ paired (rate g) (den g r) p q :=
  K.pays hr (stepGain hr) test x y

end
end Domino.Checker.Direct.Cuts.Jump.Prices.Copies
