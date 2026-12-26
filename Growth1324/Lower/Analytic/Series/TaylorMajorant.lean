module

public import Growth1324.Lower.Analytic.Series.NonnegativeSeries
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Tactic.FieldSimp

/-! # A uniform positive Taylor expansion after dividing by a linear factor

For a real analytic function positive at a point, `positive_quotient` finds
a pole just to the right such that the quotient has nonnegative Taylor
coefficients at every nearby center. The estimate controls all orders.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Filter Topology Finset FormalMultilinearSeries
open scoped NNReal ENNReal
noncomputable section

variable {w x c : ℝ} {f : ℝ → ℝ}

/-- A single summable majorant for the shifted Taylor coefficients. -/
theorem taylor_majorant (hf : AnalyticAt ℝ f w) :
    ∃ (r : ℝ) (b : ℕ → ℝ), 0 < r ∧ Summable b ∧
      ∀ᶠ x in 𝓝 w, ∀ n, |tCoeff f x n| * r ^ n ≤ b n := by
  obtain ⟨p, R, h⟩ := hf
  obtain ⟨u, hu, l⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h.r_pos
  obtain ⟨v, hv, hv'⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp l
  let b (k : ℕ) := (∑' s : Σ j : ℕ, {s : Finset (Fin (k+j)) // s.card = j},
    ‖p (k + s.1)‖₊ * u ^ s.1) * v ^ k
  have bs : Summable b := by
    simpa only [b, ← NNReal.tsum_mul_right] using
      (NNReal.summable_sigma.mp (p.changeOriginSeries_summable_aux₁ (hv'.trans_le h.r_le))).2
  refine ⟨v, fun k ↦ (b k : ℝ), by exact_mod_cast hv, NNReal.summable_coe.mpr bs, ?_⟩
  filter_upwards [Metric.eball_mem_nhds w hu] with x hx k
  rw [Metric.mem_eball, eDist_eq_eNorm_sub] at hx
  have hy := (hx.trans l).trans_le h.r_le
  have hh := h.changeOrigin (hx.trans l)
  rw [show w + (x - w) = x by ring] at hh
  have e := hh.hasFPowerSeriesAt.eq_formalMultilinearSeries hh.analyticAt.hasFPowerSeriesAt
  have le : ‖p.changeOrigin (x - w) k‖₊ * v ^ k ≤ b k := by
    apply mul_le_mul_of_nonneg_right _ zero_le
    refine (p.nnNorm_changeOrigin_le k hy).trans ?_
    apply (p.changeOriginSeries_summable_aux₂ hy k).tsum_le_tsum _
      (p.changeOriginSeries_summable_aux₂ (l.trans_le h.r_le) k)
    intro s
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le
      (ENNReal.coe_lt_coe.mp hx).le _) zero_le
  rw [e] at le
  have er := NNReal.coe_le_coe.mpr le
  simpa only [NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm, ofScalars_norm,
    Real.norm_eq_abs, tCoeff] using er

def pole (f : ℝ → ℝ) (c x : ℝ) := f x / (c - x)

theorem pole_analytic (hf : AnalyticAt ℝ f x) (hx : x < c) :
    AnalyticAt ℝ (pole f c) x := by
  exact hf.div (analyticAt_const.sub analyticAt_id) (sub_pos.mpr hx).ne'

theorem tCoeff_zero (f : ℝ → ℝ) (x : ℝ) : tCoeff f x 0 = f x := by
  simp [tCoeff]

theorem taylor_germ (hf : AnalyticAt ℝ f x) :
    ∀ᶠ y in 𝓝 0, HasSum (fun n ↦ tCoeff f x n * y ^ n) (f (x + y)) := by
  simpa only [ofScalars_apply_eq, smul_eq_mul, tCoeff] using
    hf.hasFPowerSeriesAt.eventually_hasSum

theorem pole_rec (hf : AnalyticAt ℝ f x) (hx : x < c) (n : ℕ) :
    tCoeff (pole f c) x (n+1) * (c-x) =
      tCoeff f x (n+1) + tCoeff (pole f c) x n := by
  let g := pole f c
  let d := tCoeff g x
  let prev : ℕ → ℝ := fun k ↦ match k with | 0 => 0 | n+1 => d n
  have hg := taylor_germ (pole_analytic hf hx)
  have h : ∀ᶠ y in 𝓝 0, HasSum (fun k ↦ prev k * y ^ k) (g (x+y) * y) := by
    filter_upwards [hg] with y hy
    rw [← hasSum_nat_add_iff' 1]
    simp only [sum_range_one, show prev 0 = 0 from rfl, zero_mul, sub_zero]
    apply (hy.mul_right y).congr_fun
    intro k
    change d k * y ^ (k+1) = d k * y ^ k * y
    rw [pow_succ, mul_assoc]
  have a : ∀ᶠ y in 𝓝 0, HasSum (fun k ↦ d k * (c-x) * y ^ k) (g (x+y) * (c-x)) := by
    filter_upwards [hg] with y hy
    apply (hy.mul_right (c-x)).congr_fun
    exact fun k ↦ mul_right_comm _ _ _
  have l : ∀ᶠ y in 𝓝 0, x + y < c :=
    ((tendsto_const_nhds (x := x)).add (tendsto_id (x := 𝓝 (0 : ℝ)))).eventually
      (gt_mem_nhds (by simpa using hx))
  have b : ∀ᶠ y in 𝓝 0, HasSum (fun k ↦ (tCoeff f x k + prev k) * y ^ k)
      (g (x+y) * (c-x)) := by
    filter_upwards [taylor_germ hf, h, l] with y hy h' l'
    have eq : g (x+y) * (c-x) = f (x+y) + g (x+y) * y := by
      have := (sub_pos.mpr l').ne'
      unfold g pole
      field_simp
      ring
    rw [eq]
    simpa only [add_mul] using hy.add h'
  have e := (series_germ a).eq_formalMultilinearSeries (series_germ b)
  have k := congrArg (fun p ↦ p.coeff (n+1)) e
  simp only [coeff_ofScalars] at k
  exact k

private theorem scaled_bound {u r : ℝ} (hu : 0 < u) (hr : u < r)
    (a b : ℝ) (n : ℕ) (h : |a| * r ^ (n+1) ≤ b) :
    -(a * u ^ (n+1)) ≤ u / r * b := by
  have rp := hu.trans hr
  calc
    _ ≤ |a| * u ^ (n+1) := by
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (neg_le_abs _) (pow_nonneg hu.le _)
    _ ≤ |a| * (r ^ n * u) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hr.le _) hu.le) (abs_nonneg _)
    _ = u / r * (|a| * r ^ (n+1)) := by rw [pow_succ]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (div_nonneg hu.le rp.le)

private theorem pole_lower (hf : AnalyticAt ℝ f x) (hx : x < c)
    {r : ℝ} {b : ℕ → ℝ} (hr : c - x < r)
    (hm : ∀ n, |tCoeff f x n| * r ^ n ≤ b n) (n : ℕ) :
    f x - (c-x) / r * ∑ k ∈ range n, b (k+1) ≤
      tCoeff (pole f c) x n * (c-x) ^ (n+1) := by
  induction n with
  | zero =>
    rw [tCoeff_zero, pole, sum_range_zero, mul_zero, sub_zero, pow_one,
      div_mul_cancel₀ _ (sub_pos.mpr hx).ne']
  | succ n ih =>
    rw [sum_range_succ, pow_succ' _ (n+1), ← mul_assoc, pole_rec hf hx n, add_mul]
    linarith [scaled_bound (sub_pos.mpr hx) hr _ _ n (hm (n+1))]

/-- A common pole makes every order nonnegative at every nearby center. -/
theorem positive_quotient (hf : AnalyticAt ℝ f w) (hp : 0 < f w) :
    ∃ c > w, ∀ᶠ x in 𝓝 w, x < c ∧ ∀ n, 0 ≤ iteratedDeriv n (pole f c) x := by
  obtain ⟨r, b, hr, hb, hm⟩ := taylor_majorant hf
  have hs := (summable_nat_add_iff 1).mpr hb
  let K := ∑' k, b (k+1)
  have t : Tendsto (fun c ↦ (c-w)/r*K) (𝓝 w) (𝓝 ((w-w)/r*K)) :=
    ((tendsto_id.sub_const _).div_const _).mul_const _
  have u := t.eventually (gt_mem_nhds (show (w-w)/r*K < f w by simpa using hp))
  obtain ⟨c, ⟨h, l⟩, hc⟩ :=
    (((u.and (gt_mem_nhds (show w < w+r by linarith))).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi w))).and self_mem_nhdsWithin).exists
  refine ⟨c, hc, ?_⟩
  have v : Tendsto (fun x ↦ (c-x)/r*K) (𝓝 w) (𝓝 ((c-w)/r*K)) :=
    ((tendsto_const_nhds.sub tendsto_id).div_const _).mul_const _
  filter_upwards [gt_mem_nhds (show w < c from hc), lt_mem_nhds (show c-r < w by linarith),
    hm, hf.eventually_analyticAt, v.eventually_lt hf.continuousAt.tendsto h] with x hx lx m a h'
  refine ⟨hx, fun n ↦ ?_⟩
  have nn (j : ℕ) : 0 ≤ b j :=
    (mul_nonneg (abs_nonneg _) (pow_nonneg hr.le _)).trans (m j)
  have p := pole_lower a hx (by linarith : c-x < r) m n
  have q := mul_le_mul_of_nonneg_left (hs.sum_le_tsum (range n) fun j _ ↦ nn (j+1))
    (div_nonneg (sub_nonneg.mpr hx.le) hr.le)
  have e : 0 ≤ tCoeff (pole f c) x n * (c-x) ^ (n+1) :=
    (sub_nonneg.mpr (q.trans h'.le)).trans p
  have k := nonneg_of_mul_nonneg_left e (pow_pos (sub_pos.mpr hx) _)
  rw [tCoeff, le_div_iff₀ (by positivity), zero_mul] at k
  exact k

end
end Domino.Motif.Eight
