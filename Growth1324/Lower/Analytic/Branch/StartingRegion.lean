module

public import Growth1324.Lower.Analytic.Series.Convergence
public import Growth1324.Lower.Analytic.Branch.InteriorAnalytic
public import Growth1324.Lower.Analytic.Branch.StationaryBranch
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # A physical starting region for the shuffle equations

`seed_regular` constructs a regular auxiliary curve directly from the
convergent series. Its smaller markers give the two-variable identity
`seed_kernel` without assuming a stationary branch.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Checker.Direct.Cuts Forest Weights Filter Topology Set
noncomputable section

variable {s t : ℝ}

/-- Joint continuity at small arguments, including zero size weight. -/
theorem local_cont (hs : |s| < 1) (ht : |t| < 1/10) :
    ContinuousAt (fun z : ℝ × ℝ ↦ localValue z.1 z.2) (s,t) := by
  let U := {z : ℝ × ℝ | |z.1| < 1 ∧ |z.2| < 1/10}
  have u : IsOpen U := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)
  refine ContinuousOn.continuousAt (s := U) ?_ (u.mem_nhds ⟨hs,ht⟩)
  refine continuousOn_tsum (f := fun p (z : ℝ × ℝ) ↦ term p z.1 z.2) ?_
    (origin_sum (s := 1) (t := 1/10) (by norm_num) (by norm_num)) ?_
  · intro p
    exact (((continuous_snd.pow _).mul continuous_const).mul
      ((marker_cont _).comp continuous_fst)).continuousOn
  intro p z hz
  refine le_trans ?_ (term_range p (abs_nonneg _) hz.1.le (abs_nonneg _) hz.2.le).2
  rw [term, term, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
    abs_of_nonneg (reference_nn _)]
  exact mul_le_mul_of_nonneg_left (abs_marker _ _)
    (mul_nonneg (pow_nonneg (abs_nonneg _) _) (reference_nn _))

/-- Only the empty pair survives at size weight zero. -/
theorem local_zero (s : ℝ) : localValue s 0 = 1 := by
  have e : shuffles (nil,nil) = 1 := by
    simpa [Forest.mirror, all_empty] using (allCount_eq nil nil).symm
  unfold localValue
  rw [tsum_eq_single (nil,nil)]
  · simp [term, size, nodes, reference, e, Forest.mirror, mass, marker]
  rintro ⟨a,b⟩ h
  have n : size (a,b) ≠ 0 := by
    cases a <;> cases b <;> simp_all [size, nodes]
  rw [term, zero_pow n, zero_mul, zero_mul]

/-- The small diagonal is a regular branch by absolute convergence alone. -/
theorem seed_regular : Regular id (fun t ↦ localValue t t) (1/10) := by
  refine Regular.of_local continuousAt_id rfl ?_ (Eventually.of_forall fun _ ↦ rfl)
  intro x hx
  refine ⟨analyticAt_id, ?_, hx.1, by simp⟩
  have a := analytic_weighted_sum (F := fun p y ↦ term p y y) (g := fun _ ↦ 1)
    (term_positive Power.identity Power.identity) (show (1:ℝ)/10 < 1 by norm_num)
    (by
      simpa only [abs_one, one_mul] using
        origin_sum (s := 1/10) (t := 1/10) (by norm_num) (by norm_num))
    ((abs_of_pos hx.1).trans_lt hx.2)
  simpa only [one_mul, localValue] using a

theorem local_series (s t : ℝ) : localValue s t = seriesAt (fun _ ↦ 1) t s := by
  simp only [localValue, seriesAt, term, mul_one]

/-- Marker regularity before the small diagonal. -/
theorem local_analytic (ht : t ∈ Ioo 0 (1/10)) (hs : |s| < t) :
    AnalyticAt ℝ (fun y ↦ localValue y t) s := by
  simp only [local_series]
  exact seed_regular.analytic_site weight_one ht hs

/-- The part of the kernel with no analytic continuation built in. -/
def rawK (s t : ℝ) :=
  chosen.J s t (six blueCount (fun _ ↦ 1) s t) - chosen.H s t * localValue s t

/-- The physical equation with the marker denominator cleared. -/
theorem seed_kernel (ht : t ∈ Ioo 0 (1/10)) (hs : s ∈ Ioo 0 t) :
    chosen.x * t * (1+s) * (localValue s t - baseValue t) + s * rawK s t = 0 := by
  have v := (seed_regular.red weight_one ht hs.1 hs.2.le).value
  rw [seed_regular.zero_value ht, seed_regular.six_site weight_one ht hs.1.le hs.2.le] at v
  have e : rawK s t = chosen.cs s t * (baseValue t - localValue s t) := by
    rw [rawK, local_series]
    simp only [id_eq] at v
    linear_combination -v
  rw [e, cs]
  have := hs.1
  field_simp
  ring

/-- The zero-size kernel equals one minus its freely supplied value. -/
theorem kernel_origin (s A : ℝ) :
    chosen.J s 0 (six blueCount (fun _ ↦ 1) s 0) - chosen.H s 0 * A = 1 - A := by
  have e : total blueCount (fun _ ↦ 1) 0 (chosen.marker s) = 1 := by
    unfold total
    rw [tsum_eq_single 0]
    · simp [slice_apply, table, zero_degree, row_apply, Forest.mirror, mass, marker, blue_empty]
    intro n hn
    rw [slice_apply, zero_pow hn, zero_mul]
  simp [J, H, dl, dt, dll, six, initial, e]

end
end Domino.Motif.Eight
