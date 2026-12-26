module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Extending a nonnegative series past a local identity

`Power.extend` identifies the sum of the coefficients of an arbitrary
family of nonnegative power series by uniqueness near zero. A second
exchange of sums then establishes the actual sum at a larger argument.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Filter Topology Finset FormalMultilinearSeries
noncomputable section

/-- A common interval of convergence with coefficientwise nonnegativity. -/
def Power (r : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ ∀ x : ℝ, |x| < r →
    HasSum (fun n ↦ a n * x ^ n) (f x)

variable {r : ℝ} {f g : ℝ → ℝ}

theorem Power.const {c : ℝ} (hc : 0 ≤ c) : Power r (fun _ ↦ c) := by
  refine ⟨fun n ↦ if n = 0 then c else 0, fun n ↦ ite_nonneg hc le_rfl, ?_⟩
  intro x _
  apply (hasSum_ite_eq (0 : ℕ) c _).congr_fun
  intro n
  by_cases h : n = 0 <;> simp [h]

theorem Power.add (hf : Power r f) (hg : Power r g) : Power r (fun x ↦ f x + g x) := by
  obtain ⟨a,ha,ea⟩ := hf
  obtain ⟨b,hb,eb⟩ := hg
  refine ⟨fun n ↦ a n + b n, fun n ↦ add_nonneg (ha n) (hb n), fun x hx ↦ ?_⟩
  simpa only [add_mul] using (ea x hx).add (eb x hx)

theorem Power.mul (hf : Power r f) (hg : Power r g) : Power r (fun x ↦ f x * g x) := by
  obtain ⟨a,ha,ea⟩ := hf
  obtain ⟨b,hb,eb⟩ := hg
  refine ⟨fun n ↦ ∑ p ∈ antidiagonal n, a p.1 * b p.2,
    fun _ ↦ sum_nonneg fun p _ ↦ mul_nonneg (ha _) (hb _), fun x hx ↦ ?_⟩
  have u := (ea x hx).summable.norm
  have v := (eb x hx).summable.norm
  dsimp only
  rw [← (ea x hx).tsum_eq, ← (eb x hx).tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm u v]
  apply (summable_norm_sum_mul_antidiagonal_of_summable_norm u v).of_norm.hasSum.congr_fun
  intro n
  rw [sum_mul]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [← mem_antidiagonal.mp hp, pow_add]
  ring

theorem Power.pow (hf : Power r f) (n : ℕ) : Power r (fun x ↦ f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (Power.const (r := r) zero_le_one)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

open scoped NNReal ENNReal

theorem series_germ {a : ℕ → ℝ}
    (h : ∀ᶠ x : ℝ in 𝓝 0, HasSum (fun n ↦ a n * x ^ n) (f x)) :
    HasFPowerSeriesAt f (ofScalars ℝ a) 0 := by
  obtain ⟨δ, hd, he⟩ := Metric.eventually_nhds_iff.mp h
  let ρ : ℝ≥0 := ⟨δ / 2, (half_pos hd).le⟩
  have hp : 0 < ρ := half_pos hd
  have hu : (ρ : ℝ) < δ := half_lt_self hd
  refine ⟨ρ, ?_, by exact_mod_cast hp, ?_⟩
  · apply le_radius_of_summable
    have s := (he (y := (ρ : ℝ)) (by simpa using hu)).summable.norm
    simpa [ofScalars_norm, norm_mul, norm_pow] using s
  intro y hy
  rw [Metric.mem_eball, edist_lt_coe] at hy
  simpa only [zero_add, ofScalars_apply_eq, smul_eq_mul] using
    he ((show dist y 0 < (ρ : ℝ) from hy).trans hu)

variable {ι : Type} {F : ι → ℝ → ℝ} {a : ι → ℕ → ℝ}

private theorem exchange {x : ℝ} (ha : ∀ i n, 0 ≤ a i n)
    (e : ∀ i, HasSum (fun n ↦ a i n * x ^ n) (F i x))
    (ea : ∀ i, HasSum (fun n ↦ a i n * |x| ^ n) (F i |x|))
    (h : HasSum (fun i ↦ F i x) (f x)) (k : HasSum (fun i ↦ F i |x|) (f |x|)) :
    HasSum (fun n ↦ (∑' i, a i n) * x ^ n) (f x) := by
  have s : Summable (fun p : ι × ℕ ↦ a p.1 p.2 * |x| ^ p.2) := by
    apply (summable_prod_of_nonneg
      (fun p ↦ mul_nonneg (ha _ _) (pow_nonneg (abs_nonneg _) _))).mpr
    refine ⟨fun i ↦ (ea i).summable, k.summable.congr fun i ↦ (ea i).tsum_eq.symm⟩
  have t : Summable (fun p : ι × ℕ ↦ a p.1 p.2 * x ^ p.2) := by
    refine Summable.of_norm_bounded s fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha _ _), abs_pow]
  have u := t.prod_symm.prod.hasSum
  have v := Summable.tsum_comm (f := fun i n ↦ a i n * x ^ n) t
  simp only [Prod.fst_swap, Prod.snd_swap, tsum_mul_right] at u v
  simp only [fun i ↦ (e i).tsum_eq, h.tsum_eq] at v
  rwa [v] at u

/-- A germ identity on both sides of zero extends to every positive
argument within the common expansions. Only the inner coefficients have
a sign restriction. -/
theorem Power.extend {d : ℕ → ℝ} (hp : ∀ i, Power r (F i))
    (hd : ∀ x, |x| < r → HasSum (fun n ↦ d n * x ^ n) (f x))
    (h : ∀ᶠ x in 𝓝 0, HasSum (fun i ↦ F i x) (f x))
    {y : ℝ} (hy : 0 < y) (hyr : y < r) : HasSum (fun i ↦ F i y) (f y) := by
  choose a ha e using hp
  have small : ∀ᶠ x : ℝ in 𝓝 0, |x| < r :=
    (continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds (by simpa using hy.trans hyr))
  have h' : ∀ᶠ x : ℝ in 𝓝 0, HasSum (fun i ↦ F i |x|) (f |x|) := by
    have u : Tendsto (fun x : ℝ ↦ |x|) (𝓝 0) (𝓝 0) := by simpa using
      (continuous_abs.tendsto (0 : ℝ))
    exact u.eventually h
  have base : ∀ᶠ x in 𝓝 0, HasSum (fun n ↦ (∑' i, a i n) * x ^ n) (f x) := by
    filter_upwards [small, h, h'] with x hx u v
    exact exchange ha (fun i ↦ e i x hx) (fun i ↦ e i |x| (by simpa using hx)) u v
  have eq := (series_germ base).eq_formalMultilinearSeries
    (series_germ (small.mono hd))
  have ec (n : ℕ) : (∑' i, a i n) = d n := by
    simpa only [coeff_ofScalars] using congrArg (fun p ↦ p.coeff n) eq
  obtain ⟨z, ⟨hz, hz'⟩, l⟩ := ((small.and h).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0)) |>.and self_mem_nhdsWithin).exists
  have joint : Summable (fun p : ι × ℕ ↦ a p.1 p.2 * z ^ p.2) := by
    apply (summable_prod_of_nonneg
      (fun p ↦ mul_nonneg (ha _ _) (pow_nonneg (le_of_lt l) _))).mpr
    exact ⟨fun i ↦ (e i z hz).summable, hz'.summable.congr fun i ↦ (e i z hz).tsum_eq.symm⟩
  have col (n : ℕ) : Summable fun i ↦ a i n := by
    exact (summable_mul_right_iff (pow_ne_zero n (ne_of_gt l))).mp
      (joint.prod_symm.prod_factor n)
  have out := hd y (by rwa [abs_of_pos hy])
  have goal : Summable (fun p : ℕ × ι ↦ a p.2 p.1 * y ^ p.1) := by
    apply (summable_prod_of_nonneg
      (f := fun p : ℕ × ι ↦ a p.2 p.1 * y ^ p.1)
      (fun p ↦ mul_nonneg (ha p.2 p.1) (pow_nonneg hy.le _))).mpr
    refine ⟨fun n ↦ (col n).mul_right (y ^ n), out.summable.congr fun n ↦ ?_⟩
    change d n * y ^ n = ∑' i, a i n * y ^ n
    rw [tsum_mul_right, ec]
  have v := goal.prod_symm.prod.hasSum
  have w := Summable.tsum_comm (f := fun n i ↦ a i n * y ^ n) goal
  have row (i : ι) := (e i y (by rwa [abs_of_pos hy])).tsum_eq
  simp only [row, tsum_mul_right, ec, out.tsum_eq] at w
  simp only [Prod.fst_swap, Prod.snd_swap, row, w] at v
  exact v

/-- The Taylor coefficient of order `n` is the `n`th derivative divided by `n!`. -/
def tCoeff (f : ℝ → ℝ) (x : ℝ) (n : ℕ) := iteratedDeriv n f x / n.factorial

/-- Nearby Taylor expansions have a common positive radius. -/
theorem uniform_taylor {w : ℝ} (hf : AnalyticAt ℝ f w) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ x in 𝓝 w, ∀ y : ℝ, |y| < r →
      HasSum (fun n ↦ tCoeff f x n * y ^ n) (f (x + y)) := by
  obtain ⟨p, R, h⟩ := hf
  obtain ⟨u, hu, l⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h.r_pos
  obtain ⟨v, hv, hv'⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp l
  refine ⟨v, by exact_mod_cast hv, ?_⟩
  filter_upwards [Metric.eball_mem_nhds w hu] with x hx
  rw [Metric.mem_eball, eDist_eq_eNorm_sub] at hx
  have k := h.changeOrigin (hx.trans l)
  rw [show w + (x - w) = x by ring] at k
  have e := k.hasFPowerSeriesAt.eq_formalMultilinearSeries k.analyticAt.hasFPowerSeriesAt
  intro y hy
  have m : ‖y‖₊ < v := by
    change ‖y‖ < (v : ℝ)
    rwa [Real.norm_eq_abs]
  have b : y ∈ Metric.eball (0 : ℝ) (R - ‖x - w‖₊) := by
    rw [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero, lt_tsub_iff_right, add_comm]
    exact (add_le_add hx.le (ENNReal.coe_le_coe.mpr m.le)).trans_lt hv'
  have a := k.hasSum b
  rw [e] at a
  simpa only [tCoeff, ofScalars_apply_eq, smul_eq_mul] using a

end
end Domino.Motif.Eight
