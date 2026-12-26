module

public import Growth1324.Lower.Analytic.Series.TaylorMajorant
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! # A local parameter with nonnegative derivatives in both coordinates

`bend_positive` gives a single change of parameter near an interior point.
Its image and the corresponding size weight admit nonnegative Taylor
expansions about every sufficiently close center.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Filter Topology Finset
noncomputable section

variable {x c w : ℝ} {f g : ℝ → ℝ}

private theorem comp_nn (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g (f x))
    (g₀ : ∀ k, 0 ≤ iteratedDeriv k g (f x)) (n : ℕ)
    (f₀ : ∀ k ≤ n, 0 ≤ iteratedDeriv k f x) :
    0 ≤ iteratedDeriv n (g ∘ f) x := by
  rw [iteratedDeriv_comp_eq_sum_orderedFinpartition hg.contDiffAt hf.contDiffAt le_rfl]
  exact sum_nonneg fun p _ ↦ mul_nonneg (g₀ _) (prod_nonneg fun i _ ↦ f₀ _ (p.partSize_le i))

private theorem pole_one_nn (hx : x < c) (n : ℕ) :
    0 ≤ iteratedDeriv n (pole (fun _ ↦ 1) c) x := by
  have h : 0 ≤ tCoeff (pole (fun _ ↦ 1) c) x n := by
    induction n with
    | zero =>
      rw [tCoeff_zero, pole]
      exact div_nonneg zero_le_one (sub_nonneg.mpr hx.le)
    | succ n ih =>
      apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr hx)
      rw [pole_rec analyticAt_const hx]
      simpa [tCoeff, iteratedDeriv_const] using ih
  rw [tCoeff, le_div_iff₀ (by positivity), zero_mul] at h
  exact h

def bend (c w r : ℝ) : ℝ := c - Real.sqrt ((c-w)^2 - 2*r)

theorem bend_zero (hw : w < c) : bend c w 0 = w := by
  simp [bend, Real.sqrt_sq (sub_nonneg.mpr hw.le)]

theorem bend_analytic (h : 0 < (c-w)^2 - 2*x) : AnalyticAt ℝ (bend c w) x := by
  apply ContDiffAt.analyticAt
  exact contDiffAt_const.sub
    ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).sqrt h.ne')

theorem bend_deriv (h : 0 < (c-w)^2 - 2*x) :
    HasDerivAt (bend c w) (1 / (c - bend c w x)) x := by
  have a := ((((hasDerivAt_id' x).const_mul 2).const_sub ((c-w)^2)).sqrt h.ne').const_sub c
  have eq : 1 / (c - bend c w x) = -(-(2*1) / (2 * Real.sqrt ((c-w)^2 - 2*x))) := by
    rw [bend, sub_sub_cancel]
    ring
  rw [eq]
  exact a

private theorem bend_nn (h : 0 < (c-w)^2 - 2*x) (hx : 0 < bend c w x)
    (n : ℕ) : 0 ≤ iteratedDeriv n (bend c w) x := by
  have a : bend c w x < c := sub_lt_self _ (Real.sqrt_pos.2 h)
  have d : deriv (bend c w) =ᶠ[𝓝 x] pole (fun _ ↦ 1) c ∘ bend c w := by
    filter_upwards [gt_mem_nhds (show x < (c-w)^2/2 by linarith)] with y hy
    exact (bend_deriv (show 0 < (c-w)^2 - 2*y by linarith)).deriv
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa using hx.le
    | succ n =>
      rw [iteratedDeriv_succ', (d.iteratedDeriv n).eq_of_nhds]
      exact comp_nn (bend_analytic h) (pole_analytic analyticAt_const a) (pole_one_nn a)
        n (fun k hk ↦ ih k (Nat.lt_succ_of_le hk))

theorem bend_positive (hf : AnalyticAt ℝ f w) (hw : 0 < w) (hp : 0 < f w)
    (hd : 0 < deriv f w) :
    ∃ c > w, ∀ᶠ x in 𝓝 0, ∀ n, 0 ≤ iteratedDeriv n (bend c w) x ∧
      0 ≤ iteratedDeriv n (f ∘ bend c w) x := by
  obtain ⟨c, hc, u⟩ := positive_quotient hf.deriv hd
  have r : 0 < (c-w)^2 - 2*0 := by simpa using pow_pos (sub_pos.mpr hc) 2
  have t := (bend_analytic r).continuousAt.tendsto
  rw [bend_zero hc] at t
  have v : ∀ᶠ x in 𝓝 0, 0 < (c-w)^2 - 2*x := by
    filter_upwards [gt_mem_nhds (show (0:ℝ) < (c-w)^2/2 by linarith)] with y hy
    linarith
  have a := t.eventually hf.eventually_analyticAt
  have e : deriv (f ∘ bend c w) =ᶠ[𝓝 0] pole (deriv f) c ∘ bend c w := by
    filter_upwards [v, a] with y hy ha
    rw [deriv_comp y ha.differentiableAt (bend_analytic hy).differentiableAt,
      (bend_deriv hy).deriv, Function.comp_apply, pole, ← mul_div_assoc, mul_one]
  refine ⟨c, hc, ?_⟩
  filter_upwards [v, a, t.eventually u, t.eventually (lt_mem_nhds hw),
    (hf.continuousAt.tendsto.comp t).eventually (lt_mem_nhds hp), e.eventually_nhds]
    with x hx ha hu hx' hp' he n
  refine ⟨bend_nn hx hx' n, ?_⟩
  cases n with
  | zero => simpa only [iteratedDeriv_zero] using hp'.le
  | succ n =>
    change deriv (f ∘ bend c w) =ᶠ[𝓝 x] pole (deriv f) c ∘ bend c w at he
    rw [iteratedDeriv_succ', (he.iteratedDeriv n).eq_of_nhds]
    exact comp_nn (bend_analytic hx) (pole_analytic ha.deriv hu.1) hu.2
      n (fun k _ ↦ bend_nn hx hx' k)

theorem bend_left (hc : w < c) :
    Tendsto (bend c w) (𝓝[<] 0) (𝓝[<] w) := by
  have r : 0 < (c-w)^2 - 2*0 := by simpa using pow_pos (sub_pos.mpr hc) 2
  have t := (bend_analytic r).continuousAt.tendsto
  rw [bend_zero hc] at t
  refine tendsto_nhdsWithin_iff.mpr ⟨t.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  change x < 0 at hx
  change c - Real.sqrt ((c-w)^2 - 2*x) < w
  have a : 0 < (c-w)^2 - 2*x := by nlinarith
  have b := Real.sq_sqrt a.le
  nlinarith [Real.sqrt_nonneg ((c-w)^2 - 2*x)]

theorem bend_near (hc : w < c) {P : ℝ → Prop}
    (h : ∀ᶠ x in 𝓝 0, P (bend c w x)) : ∀ᶠ y in 𝓝 w, P y := by
  have t : Tendsto (fun y ↦ ((c-w)^2 - (c-y)^2)/2) (𝓝 w) (𝓝 0) := by
    have q : ContinuousAt (fun y ↦ ((c-w)^2 - (c-y)^2)/2) w := by fun_prop
    simpa only [sub_self, zero_div] using q.tendsto
  filter_upwards [t.eventually h, gt_mem_nhds hc] with y hy a
  have e : bend c w (((c-w)^2 - (c-y)^2)/2) = y := by
    unfold bend
    rw [show (c-w)^2 - 2 * (((c-w)^2 - (c-y)^2)/2) = (c-y)^2 by ring,
      Real.sqrt_sq (sub_nonneg.mpr a.le), sub_sub_cancel]
  rwa [e] at hy

end
end Domino.Motif.Eight
