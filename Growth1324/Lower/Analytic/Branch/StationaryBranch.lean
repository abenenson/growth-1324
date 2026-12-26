module

public import Growth1324.Lower.Analytic.Equations.RedEquations

/-! # Stationary branch and flatness at zero marker

`Regular.stationary` uses the two scalar stationary equations and the
directional derivative of the physical kernel. The derivative is passed
to the unmarked pair sum by a boundary limit of nonnegative summands.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

variable {x w D Kₛ Kₐ : ℝ} {T Y : ℝ → ℝ}

/-- The kernel along the branch, formed from last-blue sums. -/
def physicalK (T Y : ℝ → ℝ) (x : ℝ) :=
  chosen.J x (T x) (six blueCount (fun _ ↦ 1) x (T x)) - chosen.H x (T x) * Y x

theorem Regular.value (h : Regular T Y w) (hx : x ∈ Ioo 0 w) :
    (six allCount (fun _ ↦ 1) x (T x)).val = Y x := by
  have a := h.total_pair weight_one hx (small_marker hx.1.le le_rfl)
  simp only [mul_one] at a
  exact a.unique (h.physical hx)

theorem Regular.zero_value (h : Regular T Y w) (hx : x ∈ Ioo 0 w) :
    total allCount (fun _ ↦ 1) (T x) (chosen.marker 0) = baseValue (T x) := by
  have a := h.total_pair weight_one hx (small_marker le_rfl hx.1.le)
  simp only [marker_zero, mul_one] at a
  exact a.tsum_eq.symm

theorem Regular.kernel (h : Regular T Y w) (hx : x ∈ Ioo 0 w) :
    physicalK T Y x = chosen.cs x (T x) * (baseValue (T x) - Y x) := by
  have e := (h.red weight_one hx hx.1 le_rfl).value
  rw [h.zero_value hx, h.value hx] at e
  unfold physicalK
  linear_combination -e

def branchValue (T Y K : ℝ → ℝ) (x : ℝ) :=
  Y x + x * K x / (chosen.x * T x * (1+x))

theorem Regular.identify (h : Regular T Y w) (hx : x ∈ Ioo 0 w) :
    branchValue T Y (physicalK T Y) x = baseValue (T x) := by
  have a := hx.1
  have b := (h.interior x hx).2.2.1
  have c := x_pos
  have d : 0 < 1+x := by positivity
  rw [branchValue, h.kernel hx, cs]
  field_simp
  ring

/-- On a regular branch with `w > 0`, left continuity of `T` and `B` extends their identity `B = baseValue ∘ T` from just below `w` to `w`. -/
theorem Regular.identify_end (h : Regular T Y w) (hw : 0 < w)
    (ht : ContinuousWithinAt T (Iio w) w) {B : ℝ → ℝ}
    (hb : ContinuousWithinAt B (Iio w) w)
    (eq : ∀ᶠ x in 𝓝[<] w, B x = baseValue (T x)) :
    B w = baseValue (T w) := by
  obtain ⟨a, ha⟩ := exists_between hw
  have tp := (h.interior a ha).2.2.1.trans (h.upper ht ha)
  let f (x : ℝ) (p : Pair) := T x ^ size p * reference p
  suffices HasSum (f w) (B w) from this.tsum_eq.symm
  refine endpoint_sum (f := f) (fun p ↦
    mul_nonneg (pow_nonneg tp.le _) (reference_nn _))
    (fun p ↦ (ht.tendsto.pow _).mul_const _) hb.tendsto ?_
  filter_upwards [eq, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hw)]
    with x e lx ax
  have hx : x ∈ Ioo 0 w := ⟨ax, lx⟩
  have tx := (h.interior _ hx).2.2.1.le
  rw [e]
  exact ⟨((h.physical hx).unmarked hx.1.le tx).hasSum, fun p ↦
    ⟨mul_nonneg (pow_nonneg tx _) (reference_nn p),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ tx (h.upper ht hx).le _) (reference_nn p)⟩⟩

theorem stationary_deriv {K : ℝ → ℝ} (hw : 0 < w) (tp : 0 < T w)
    (ht : HasDerivWithinAt T 0 (Iio w) w)
    (hy : HasDerivWithinAt Y D (Iio w) w)
    (hk : HasDerivWithinAt K (Kₛ + Kₐ * D) (Iio w) w)
    (f : chosen.x * T w * (1+w) + w * Kₐ = 0)
    (g : K w + w * (1+w) * Kₛ = 0) :
    HasDerivWithinAt (branchValue T Y K) 0 (Iio w) w := by
  have c := x_pos
  have d : 0 < chosen.x * T w * (1+w) := by positivity
  have i := (hasDerivAt_id' w).hasDerivWithinAt (s := Iio w)
  have a := (ht.const_mul chosen.x).mul (i.const_add 1)
  have b := hy.add ((i.mul hk).div a d.ne')
  have e : D + ((1 * K w + w * (Kₛ + Kₐ * D)) * (chosen.x * T w * (1+w)) -
      w * K w * (chosen.x * 0 * (1+w) + chosen.x * T w * 1)) /
        (chosen.x * T w * (1+w)) ^ 2 = 0 := by
    rw [add_div_eq_mul_add_div _ _ (pow_ne_zero 2 d.ne'), div_eq_zero_iff]
    left
    linear_combination D * (chosen.x * T w * (1+w)) * f + chosen.x * T w * g
  simp only [Pi.mul_apply, e] at b
  exact b

/-- The kernel can be supplied by a chart agreeing with the physical
expression on a left neighborhood. No endpoint rearrangement is required. -/
theorem Regular.stationary (h : Regular T Y w) {K : ℝ → ℝ} (hw : 0 < w)
    (ht : HasDerivWithinAt T 0 (Iio w) w)
    (hy : HasDerivWithinAt Y D (Iio w) w)
    (eq : ∀ᶠ x in 𝓝[<] w, K x = physicalK T Y x)
    (hk : HasDerivWithinAt K (Kₛ + Kₐ * D) (Iio w) w)
    (f : chosen.x * T w * (1+w) + w * Kₐ = 0)
    (g : K w + w * (1+w) * Kₛ = 0) :
    HasDerivWithinAt (baseValue ∘ T) 0 (Iio w) w := by
  obtain ⟨a,ha⟩ := exists_between hw
  have tp := (h.interior a ha).2.2.1.trans (h.upper ht.continuousWithinAt ha)
  have b := stationary_deriv hw tp ht hy hk f g
  have e : ∀ᶠ x in 𝓝[<] w, branchValue T Y K x = baseValue (T x) := by
    filter_upwards [eq, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hw)]
      with x ex lx ax
    rw [← h.identify ⟨ax,lx⟩, branchValue, branchValue, ex]
  exact b.congr_of_eventuallyEq (e.mono fun _ ex ↦ ex.symm)
    (h.identify_end hw ht.continuousWithinAt b.continuousWithinAt e).symm

end
end Domino.Motif.Eight
