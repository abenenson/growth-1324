import Tests.Paper.ThreeSigns
import Growth1324.Lower.Markers.Branch.FourthDenominator

/-! # Section 5.3, the first equation of (43), (eq:stationary), gives the second

For 0 < s < 1 and 0 < t < 1/10 the equation (42), (eq:kernel), holds near s. The page divides it by
𝗄_s and differentiates. For this one has to know that no divisor in 𝒦 is zero at a = 𝓕(s,t). This
follows here from a bound for 𝓕(s,t) by a product of two sums over one forest. -/
namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct.Cuts
open Domino.Motif.Eight (Point kernel8 critical partialA oneSide localValue safeAt chosen)
open Filter Topology Set
noncomputable section

/-! ### A bound for 𝓕 -/

/-- The sum of tⁿ σ(R*) m_s(R*) over all forests R. The numbers `Eight.u` and `Eight.k` are those of
the closed form of A_∅(m_s). -/
private theorem side_sum {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 < t) (ht' : t ≤ 1/5) :
    HasSum (fun R : Forest ↦ oneSide s t R.mirror) (Eight.u t / (1 - Eight.k t * s)) := by
  have h := Eight.pure_forest hs hs' ht.le ht'
  have g : HasSum (fun n ↦ t^n * Eight.coeff s n) (∑' R, oneSide s t R) := by
    apply (h.hasSum.tsum_fiberwise nodes).congr_fun
    intro n
    have e : nodes ⁻¹' {n} = (Eight.degree n : Set Forest) := by
      ext R
      exact (Eight.degree_iff R n).symm
    rw [e,Eight.coeff,Finset.mul_sum]
    refine .trans ?_ (Finset.tsum_subtype (Eight.degree n) _).symm
    refine Finset.sum_congr rfl fun R hR ↦ ?_
    rw [oneSide,(Eight.degree_iff R n).mp hR]
    ring
  rw [← g.unique (Eight.physical ht ht' hs hs')]
  have m := (Function.Involutive.toPerm Forest.mirror Forest.mirror_mirror).hasSum_iff
    (f := oneSide s t) (a := ∑' R, oneSide s t R)
  exact m.mpr h.hasSum

private theorem v_lt {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/5) : Eight.v t < 2 := by
  obtain ⟨hU,hL,hL'⟩ := Eight.bounds ht ht'
  have x : 0 < chosen.x ∧ chosen.x ≤ 3/4 := by norm_num [chosen]
  have a : t^2 ≤ 1/25 := by nlinarith
  have b : t^2 * (chosen.x * chosen.L t) ≤ 1/25 * (3/4) :=
    mul_le_mul a ((mul_le_of_le_one_right x.1.le hL').trans x.2)
      (mul_pos x.1 hL).le (by norm_num)
  have c : (3/5 : ℝ)^2 < chosen.U t^2 := pow_lt_pow_left₀ hU (by norm_num) two_ne_zero
  have d : 2/5 < Real.sqrt (Eight.disc t) := by
    rw [Real.lt_sqrt (by norm_num),Eight.disc]
    linarith
  rw [Eight.v,div_lt_iff₀ (by linarith)]
  linarith

private theorem quotient_bound {k p v s : ℝ} (hk : 0 < k) (hp : 0 < p) (kp : k * (1 + 2*p) < 1)
    (hv : v < 2) (hs : s ≤ 1) : 0 < 1 - k*s ∧ p * v < (1+p)^2 * (1 - k*s) := by
  have ks : k * s ≤ k := mul_le_of_le_one_right hk.le hs
  have q := mul_pos hk hp
  refine ⟨by linarith,?_⟩
  have r₁ : 2*p < (1+2*p) * (1-k) := by linarith
  have r₂ : (1+2*p) * (2*p) < (1+2*p) * ((1+p)^2 * (1-k)) := by
    have m := mul_lt_mul_of_pos_left r₁ (show 0 < (1+p)^2 by positivity)
    have n : 0 ≤ p^2 * (2*p) := by positivity
    linarith
  have r₃ := lt_of_mul_lt_mul_left r₂ (by linarith : 0 ≤ 1+2*p)
  have r₄ : (1+p)^2 * (1-k) ≤ (1+p)^2 * (1-k*s) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have r₅ : p * v < p * 2 := mul_lt_mul_of_pos_left hv hp
  linarith

private theorem collect (c v b q : ℝ) :
    c * 2 * (v / b * (v / b / q)) = 2 * c * v * v / (b^2 * q) := by
  rw [div_div,div_mul_div_comm,← mul_div_assoc]
  congr 1 <;> ring

/-- The arithmetic of the bound, with numbers in place of the functions of t. -/
private theorem combine {c l k p v s a : ℝ} (hc : 0 ≤ c) (hl : l ≤ 1) (hk : 0 < k) (hp : 0 < p)
    (kp : k * (1 + 2*p) < 1) (hv : v < 2) (hs : s ≤ 1) (e : 2 * c * v = p) (ha : 0 ≤ a)
    (upper : a ≤ v / (1+p) * (v / (1+p) / (1 - k*s))) : c * (1+l) * a < 1 := by
  obtain ⟨q,r⟩ := quotient_bound hk hp kp hv hs
  have first : c * (1+l) ≤ c * 2 := mul_le_mul_of_nonneg_left (by linarith) hc
  have two : 0 ≤ c * 2 := mul_nonneg hc zero_le_two
  refine (mul_le_mul first upper ha two).trans_lt ?_
  rw [collect,e]
  exact (div_lt_one (mul_pos (pow_pos (add_pos one_pos hp) 2) q)).mpr r

/-- A sum over all pairs is at most the product of two sums over one forest, if each term is. -/
private theorem sum_le_product {h : Forest × Forest → ℝ} {f g : Forest → ℝ} {a b : ℝ}
    (hh : Summable h) (hf : HasSum f a) (hg : HasSum g b) (pf : ∀ R, 0 ≤ f R) (pg : ∀ R, 0 ≤ g R)
    (le : ∀ p, h p ≤ f p.1 * g p.2) : ∑' p, h p ≤ a * b :=
  hasSum_le le hh.hasSum (hf.mul hg (hf.summable.mul_of_nonneg hg.summable pf pg))

private theorem term_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (p : Pair) :
    Eight.term p s t ≤ oneSide 0 (2*t) p.1.mirror * oneSide s (2*t) p.2.mirror := by
  have e := Eight.origin_estimate s t p
  rw [abs_of_pos hs,abs_of_pos ht] at e
  exact (Real.le_norm_self _).trans e

/-- 𝓕(s,t) is at most a product of two sums over one forest, taken at 2t. -/
private theorem value_le {s t : ℝ} (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 (1/10)) :
    localValue s t ≤ Eight.u (2*t) / (1 - Eight.k (2*t) * 0) *
      (Eight.u (2*t) / (1 - Eight.k (2*t) * s)) := by
  have pos : 0 < 2*t := mul_pos two_pos ht.1
  have le : 2*t ≤ 1/5 := by linarith only [ht.2]
  have conv : Summable (fun p ↦ Eight.term p s t) :=
    Eight.origin_sum ((abs_of_pos hs.1).trans_le hs.2.le) ((abs_of_pos ht.1).trans_le ht.2.le)
  have a := side_sum (s := 0) (t := 2*t) (le_refl 0) zero_le_one pos le
  have b := side_sum (s := s) (t := 2*t) hs.1.le hs.2.le pos le
  have pa (R : Forest) : 0 ≤ oneSide 0 (2*t) R.mirror :=
    Eight.oneSide_nn (le_refl 0) pos.le R.mirror
  have pb (R : Forest) : 0 ≤ oneSide s (2*t) R.mirror :=
    Eight.oneSide_nn hs.1.le pos.le R.mirror
  unfold localValue
  exact sum_le_product conv a b pa pb (term_le hs.1 ht.1)

private theorem value_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : 0 ≤ localValue s t := by
  unfold localValue
  exact tsum_nonneg fun p ↦ (Eight.term_range p hs le_rfl ht le_rfl).1

/-- The number that decides about the divisors of 𝒦. -/
private theorem value_bound {s t : ℝ} (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 (1/10)) :
    chosen.x * t * (1 + Eight.k t) * localValue s t < 1 := by
  have pos : 0 < 2*t := mul_pos two_pos ht.1
  have le : 2*t ≤ 1/5 := by linarith only [ht.2]
  have low : t ≤ 1/5 := by linarith only [ht.1,le]
  have k₁ : Eight.k t ≤ 1 := by
    have h := Eight.k_bound ht.1.le low (le_refl (1:ℝ))
    rw [mul_one] at h
    exact (sub_pos.mp h).le
  have e : 2 * (chosen.x * t) * Eight.v (2*t) = Eight.p (2*t) := by
    unfold Eight.p
    ring
  have upper := value_le hs ht
  rw [mul_zero,sub_zero,div_one] at upper
  unfold Eight.u at upper
  exact combine (mul_pos Eight.x_pos ht.1).le k₁ (Eight.k_pos_small pos le)
    (Eight.p_bounds pos le).1 (Eight.k_two_p pos le) (v_lt pos.le le) hs.2.le e
    (value_nonneg hs.1.le ht.1.le) upper

/-- No divisor of 𝒦(s,t,a) is zero at a = 𝓕(s,t). -/
theorem value_safe {s t : ℝ} (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 (1/10)) :
    safeAt s t (localValue s t) := by
  have le : t ≤ 1/5 := by linarith [ht.2]
  have f : 0 < Eight.safe4 s t (localValue s t) := by
    rw [Eight.safe4_eq s _ ht.1 le]
    exact div_pos (sub_pos.mpr (value_bound hs ht)) (Eight.branch_u_pos ht.1 le)
  exact (Eight.safeAt_iff_pair s _ ht.1 le).mpr
    ⟨(Eight.simple_pos_of_safe4 ht.1 le f.le).ne',f.ne'⟩

/-! ### The equation (42), (eq:kernel), near s -/

/-- A straight line through a point (x₀,t) with s < x₀ < 1. The equations of the library are stated
along such a curve and for all markers up to x₀. -/
private theorem line {s t : ℝ} (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 (1/10)) :
    ∃ (T V : ℝ → ℝ) (x₀ : ℝ), Eight.Regular T V 1 ∧ x₀ ∈ Ioo 0 1 ∧ s < x₀ ∧ T x₀ = t := by
  obtain ⟨x₀,lo,hi⟩ := exists_between (max_lt hs.2 (by linarith [ht.2] : 10*t < 1))
  obtain ⟨l₁,l₂⟩ := max_lt_iff.mp lo
  have pos : 0 < x₀ := hs.1.trans l₁
  have c : 0 < t/x₀ := div_pos ht.1 pos
  have c' : t/x₀ ≤ 1/10 := by
    rw [div_le_iff₀ pos]
    linarith
  refine ⟨fun x ↦ t/x₀ * x,fun x ↦ localValue x (t/x₀ * x),x₀,?_,⟨pos,hi⟩,l₁,
    div_mul_cancel₀ t pos.ne'⟩
  refine Eight.Regular.of_local (continuous_const.mul continuous_id).continuousAt (mul_zero _) ?_
    (Eventually.of_forall fun _ ↦ rfl)
  intro x hx
  refine ⟨analyticAt_const.mul analyticAt_id,?_,mul_pos c hx.1,?_⟩
  · have a := Eight.analytic_weighted_sum (F := fun p y ↦ Eight.term p y (t/x₀ * y))
      (g := fun _ ↦ 1)
      (Eight.term_positive Eight.Power.identity
        ((Eight.Power.const c.le).mul Eight.Power.identity))
      (show (1:ℝ) < 2 by norm_num)
      (by
        simpa only [abs_one,one_mul,mul_one] using
          Eight.origin_sum (s := 1) (t := t/x₀) (by norm_num) (by rwa [abs_of_pos c]))
      ((abs_of_pos hx.1).trans_lt hx.2)
    simpa only [one_mul,localValue] using a
  · have d := ((hasDerivAt_id' x).const_mul (t/x₀)).deriv
    rw [mul_one] at d
    exact c.trans_eq d.symm

/-- (42), (eq:kernel), with the denominator of 𝗄_s cleared. -/
theorem kernel_equation {s t : ℝ} (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 (1/10)) :
    chosen.x * t * (1+s) * (localValue s t - Eight.baseValue t) +
      s * kernel8 (s,t,localValue s t) = 0 := by
  obtain ⟨T,V,x₀,reg,hx,lt,e⟩ := line hs ht
  have safe := value_safe hs ht
  have small : T x₀ < 1/5 := by
    rw [e]
    linarith [ht.2]
  rw [← e] at safe
  have r := reg.residual hx hs.1 lt.le hs.2.le small safe
  rw [e,← kₛ_eq s t hs.1.ne'] at r
  have k : s * kₛ s t = chosen.x * t * (1+s) := by
    rw [kₛ,mul_div_cancel₀ _ hs.1.ne',priceX_eq]
    ring
  linear_combination s * r - (localValue s t - Eight.baseValue t) * k

/-- Let 0 < s < 1 and 0 < t < 1/10. The series 𝓕(s,t) converges. If the first equation of (43),
(eq:stationary), holds at a = 𝓕(s,t), then so does the second. Both equations include the existence
of the derivative. -/
theorem second_equation {s t : ℝ} (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 (1/10)) :
    Summable (pairTerm t (fun _ ↦ 1) (mₛ s)) ∧
    (HasDerivAt (fun a ↦ 𝒦 s t a) (-kₛ s t) (𝓕 s t) →
      HasDerivAt (fun s' ↦ 𝒦 s' t (𝓕 s t) / kₛ s' t) 0 s) := by
  constructor
  · rw [summable_pairs,storedTerm_marker]
    exact Eight.origin_sum (by rw [abs_of_pos hs.1]; exact hs.2.le)
      (by rw [abs_of_pos ht.1]; exact ht.2.le)
  intro first
  rw [𝓕_eq] at first ⊢
  have smooth : DifferentiableAt ℝ kernel8 (s,t,localValue s t) :=
    (Eight.kernel8_smooth (x := (s,t,localValue s t)) hs.2.le ht.1.le
      (by linarith [ht.2] : t ≤ 1/5) (value_safe hs ht)).1.differentiableAt (by norm_num)
  have path : HasDerivAt (fun a : ℝ ↦ ((s,t,a) : Point)) (0,0,1) (localValue s t) :=
    (hasDerivAt_const _ s).prodMk ((hasDerivAt_const _ t).prodMk (hasDerivAt_id' _))
  have pa : HasDerivAt (fun a ↦ 𝒦 s t a) (partialA kernel8 (s,t,localValue s t))
      (localValue s t) := smooth.hasFDerivAt.comp_hasDerivAt (localValue s t) path
  have e₁ : Eight.firstEq kernel8 (s,t,localValue s t) = 0 := by
    have u := first.unique pa
    have k : s * kₛ s t = chosen.x * t * (1+s) := by
      rw [kₛ,mul_div_cancel₀ _ hs.1.ne',priceX_eq]
      ring
    change chosen.x * t * (1+s) + s * partialA kernel8 (s,t,localValue s t) = 0
    linear_combination -k - s * u
  have value : DifferentiableAt ℝ (fun s' ↦ localValue s' t) s := by
    obtain ⟨T,V,x₀,reg,hx,lt,e⟩ := line hs ht
    have a := reg.analytic_site Eight.weight_one hx ((abs_of_pos hs.1).trans_lt lt)
    rw [e] at a
    simp only [Eight.local_series]
    exact a.differentiableAt
  have near : ∀ᶠ s' in 𝓝 s, chosen.x * t * (1+s') * (localValue s' t - Eight.baseValue t) +
      s' * kernel8 (s',t,localValue s' t) = 0 := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with s' h
    exact kernel_equation h ht
  have e₂ : Eight.secondEq kernel8 (s,t,localValue s t) = 0 :=
    Eight.second_of_first (A := fun s' ↦ localValue s' t) smooth value.hasDerivAt near e₁
  have e : critical kernel8 (s,t,localValue s t) = (s,0,0) := Prod.ext rfl (Prod.ext e₁ e₂)
  exact (stationary_of hs.1 ht.1 smooth e).2

/-- info: 'PaperLower.second_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms second_equation

end
end PaperLower
