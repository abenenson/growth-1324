module

public import Growth1324.Lower.Analytic.Equations.RedEquations

/-! # Analyticity at strictly interior marker sites

A single majorant at a larger marker handles all signed coefficients
of the actual sum. This gives regularity even where a proposed scalar
divisor vanishes.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology FormalMultilinearSeries
open scoped NNReal ENNReal
noncomputable section

variable {ι : Type} {x s r : ℝ} {F : ι → ℝ → ℝ} {g : ι → ℝ}

theorem Power.identity : Power r (fun x ↦ x) := by
  refine ⟨fun n ↦ if n = 1 then 1 else 0, fun _ ↦ ite_nonneg zero_le_one le_rfl,
    fun x _ ↦ ?_⟩
  apply (hasSum_ite_eq (1 : ℕ) x _).congr_fun
  intro n
  by_cases h : n = 1 <;> simp [h]

theorem analytic_weighted_sum (hp : ∀ i, Power r (F i)) (hr : x < r)
    (h : Summable (fun i ↦ |g i| * F i x)) (hs : |s| < x) :
    AnalyticAt ℝ (fun y ↦ ∑' i, g i * F i y) s := by
  have hx := (abs_nonneg s).trans_lt hs
  choose a ha e using hp
  have b : Summable (fun p : ι × ℕ ↦ |g p.1| * (a p.1 p.2 * x ^ p.2)) := by
    refine (summable_prod_of_nonneg (fun p ↦ mul_nonneg (abs_nonneg _)
      (mul_nonneg (ha _ _) (pow_nonneg hx.le _)))).mpr ?_
    have u (i : ι) := (e i x (by rwa [abs_of_pos hx])).mul_left |g i|
    exact ⟨fun i ↦ (u i).summable, h.congr fun i ↦ (u i).tsum_eq.symm⟩
  let c (n : ℕ) := ∑' i, g i * a i n
  have q (y : ℝ) (hy : |y| ≤ x) :
      HasSum (fun n ↦ c n * y ^ n) (∑' i, g i * F i y) := by
    have k : Summable (fun p : ι × ℕ ↦ g p.1 * a p.1 p.2 * y ^ p.2) := by
      apply b.of_norm_bounded
      intro p
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (ha _ _), abs_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) hy _) (ha _ _)) (abs_nonneg _)
    have u (i : ι) : ∑' n, g i * a i n * y ^ n = g i * F i y := by
      simp only [mul_assoc, tsum_mul_left, (e i y (hy.trans_lt hr)).tsum_eq]
    have d := Summable.tsum_comm (f := fun i n ↦ g i * a i n * y ^ n) k
    have t := k.prod_symm.prod.hasSum
    simp only [u, tsum_mul_right] at d
    simpa only [c, Prod.fst_swap, Prod.snd_swap, tsum_mul_right, ← d] using t
  let ρ : ℝ≥0 := ⟨x,hx.le⟩
  have v : HasFPowerSeriesOnBall (fun y ↦ ∑' i, g i * F i y) (ofScalars ℝ c) 0 ρ := by
    refine ⟨?_, by exact_mod_cast (show 0 < ρ from hx), ?_⟩
    · apply le_radius_of_summable
      have z := (q x (abs_of_pos hx).le).summable.norm
      simpa [ofScalars_norm, norm_mul, norm_pow, abs_of_pos hx] using! z
    intro y hy
    rw [Metric.mem_eball, edist_lt_coe] at hy
    change dist y 0 < x at hy
    rw [dist_zero_right, Real.norm_eq_abs] at hy
    simpa only [zero_add, ofScalars_apply_eq, smul_eq_mul] using q y hy.le
  apply v.analyticAt_of_mem
  rw [Metric.mem_eball, edist_lt_coe]
  change dist s 0 < x
  rwa [dist_zero_right, Real.norm_eq_abs]

variable {T Y : ℝ → ℝ} {w : ℝ} {G : Obs}

def seriesAt (G : Obs) (t s : ℝ) :=
  ∑' p, t ^ size p * reference p * G p.1 * chosen.marker s p.2.mirror

theorem Regular.analytic_site (h : Regular T Y w) (hg : LinearWeight G)
    (hx : x ∈ Set.Ioo 0 w) (hs : |s| < x) :
    AnalyticAt ℝ (seriesAt G (T x)) s := by
  refine analytic_weighted_sum (F := fun p : Pair ↦ fun y ↦ chosen.marker y p.2.mirror)
    (g := fun p ↦ T x ^ size p * reference p * G p.1)
    (fun _ ↦ marker_power Power.identity _) (show x < x+1 by linarith) ?_ hs
  apply (h.weighted hg hx).congr
  intro p
  rw [abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg (h.interior x hx).2.2.1.le _)
    (reference_nn p))]

theorem Regular.six_site (h : Regular T Y w) (hg : LinearWeight G)
    (hx : x ∈ Set.Ioo 0 w) (hs : 0 ≤ s) (le : s ≤ x) :
    (six allCount G s (T x)).val = seriesAt G (T x) s := by
  exact (h.total_pair hg hx (small_marker hs le)).tsum_eq.symm

variable {N D B : ℝ → ℝ}

theorem cancel_site (eq : N =ᶠ[𝓝 s] D * B) (z : D s = 0) : N s = 0 := by
  rw [eq.eq_of_nhds, Pi.mul_apply, z, zero_mul]

/-- Division at a simple zero. The lower-order derivatives in the sum
all have order strictly below the recovered one. -/
theorem cancel_order (eq : N =ᶠ[𝓝 s] D * B) (z : D s = 0)
    (hd : AnalyticAt ℝ D s) (hb : AnalyticAt ℝ B s) (nz : deriv D s ≠ 0) (n : ℕ) :
    iteratedDeriv n B s =
      (iteratedDeriv (n+1) N s - ∑ i ∈ Finset.range n,
        (Nat.choose (n+1) (i+2) : ℝ) * iteratedDeriv (i+2) D s *
          iteratedDeriv (n+1-(i+2)) B s) / ((n+1 : ℕ) * deriv D s) := by
  rw [eq_div_iff (mul_ne_zero (by positivity) nz),
    (eq.iteratedDeriv _).eq_of_nhds, iteratedDeriv_mul hd.contDiffAt hb.contDiffAt,
    Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [iteratedDeriv_zero, z, mul_zero, zero_mul, add_zero, Nat.zero_add,
    Nat.choose_one_right,
    Nat.add_sub_cancel, iteratedDeriv_one]
  ring

def redDiv (t s : ℝ) := chosen.H s t - chosen.cs s t

def redNum (G : Obs) (t s : ℝ) := chosen.J s t (six blueCount G s t) -
  chosen.cs s t * seriesAt G t 0

theorem Regular.red_equation (h : Regular T Y w) (hg : LinearWeight G)
    (hx : x ∈ Set.Ioo 0 w) (hs : 0 < s) (le : s < x) :
    redNum G (T x) =ᶠ[𝓝 s] redDiv (T x) * seriesAt G (T x) := by
  filter_upwards [lt_mem_nhds hs, gt_mem_nhds le] with y a b
  have e := (h.red hg hx a b.le).value
  rw [h.six_site hg hx a.le b.le] at e
  have z := h.six_site hg hx le_rfl hx.1.le
  change total allCount G (T x) (chosen.marker 0) = _ at z
  rw [z] at e
  exact e.symm

theorem redDiv_analytic (t : ℝ) (hs : 0 < s) : AnalyticAt ℝ (redDiv t) s := by
  apply ContDiffAt.analyticAt
  unfold redDiv H cs dl dt dll leafExtra treeExtra twoExtra
  have ne := hs.ne'
  fun_prop

theorem redDiv_simple {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/5) :
    deriv (redDiv t) (p t) ≠ 0 := by
  obtain ⟨hp,hp'⟩ := p_bounds ht hu
  have e : (fun s ↦ s * redDiv t s * v t) =ᶠ[𝓝 (p t)]
      (fun s ↦ (s-p t)*(1-k t*s)) := by
    filter_upwards [lt_mem_nhds hp] with s hs
    exact factor ht.le hu hs.ne'
  have l := ((hasDerivAt_id' (p t)).mul
    (redDiv_analytic t hp).differentiableAt.hasDerivAt).mul_const (v t)
  have r := ((hasDerivAt_id' (p t)).sub_const (p t)).mul
    (((hasDerivAt_id' (p t)).const_mul (k t)).const_sub 1)
  have a := (l.congr_of_eventuallyEq e.symm).unique r
  have z : redDiv t (p t) = 0 := sub_eq_zero.mpr (small_zero ht hu)
  intro bad
  simp only [z, bad, mul_zero, add_zero, zero_mul, sub_self, one_mul] at a
  exact (k_bound ht.le hu hp'.le).ne a

theorem Regular.red_order (h : Regular T Y w) (hg : LinearWeight G)
    (hx : x ∈ Set.Ioo 0 w) (hu : T x ≤ 1/5) (le : p (T x) < x) (n : ℕ) :
    let z := p (T x)
    let B := seriesAt G (T x)
    let D := redDiv (T x)
    iteratedDeriv n B z =
      (iteratedDeriv (n+1) (redNum G (T x)) z - ∑ i ∈ Finset.range n,
        (Nat.choose (n+1) (i+2) : ℝ) * iteratedDeriv (i+2) D z *
          iteratedDeriv (n+1-(i+2)) B z) / ((n+1 : ℕ) * deriv D z) := by
  have ht := (h.interior x hx).2.2.1
  have hp := (p_bounds ht hu).1
  exact cancel_order (h.red_equation hg hx hp le)
    (sub_eq_zero.mpr (small_zero ht hu)) (redDiv_analytic _ hp)
    (h.analytic_site hg hx ((abs_of_pos hp).trans_lt le)) (redDiv_simple ht hu) n

end
end Domino.Motif.Eight
