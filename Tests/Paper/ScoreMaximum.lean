import Mathlib.Analysis.Calculus.Deriv.Mul
import Tests.Paper.ChargeFunction

/-! # The maximum h* and the point ψ at which it is attained

Section 4.4, the statements between the definition of h and (31). -/

namespace PaperLower
open Set
noncomputable section

/-- h'(u) = 0.7776u - 0.078u² + 0.05u³. By `hScore_deriv` it is the derivative of h. -/
def hSlope (u : ℝ) : ℝ := 0.7776 * u - 0.078 * u^2 + 0.05 * u^3

/-- k(u,v) = 0.36852 + ((u+v-1.04)² + 2(u-0.52)²)/80. -/
def kScore (u v : ℝ) : ℝ := 0.36852 + 1/80 * ((u+v-1.04)^2 + 2*(u-0.52)^2)

/-- The function h is differentiable, and its derivative at u is h'(u). -/
theorem hScore_deriv (u : ℝ) : HasDerivAt hScore (hSlope u) u := by
  have i := hasDerivAt_id' u
  have q := i.mul i
  have d := q.mul (((i.const_mul (-0.026 : ℝ)).const_add (0.3888 : ℝ)).add (q.const_mul (0.0125 : ℝ)))
  refine (d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ ?_)).congr_deriv ?_
  · change hScore v = v*v*(0.3888 + -0.026*v + 0.0125*(v*v))
    unfold hScore aScore
    ring
  · change (1*u + u*1)*(0.3888 + -0.026*u + 0.0125*(u*u)) +
      u*u*(-0.026*1 + 0.0125*(1*u + u*1)) = hSlope u
    unfold hSlope
    ring

/-- h(v) = h(u) + h'(u)(v-u) + k(u,v)(v-u)². -/
theorem hScore_expansion (u v : ℝ) :
    hScore v = hScore u + hSlope u * (v-u) + kScore u v * (v-u)^2 := by
  unfold hScore aScore hSlope kScore
  ring

/-- 0.368 ≤ k(u,v) ≤ 0.49 on the interval. -/
theorem kScore_range {u v : ℝ} (hu : u ∈ Icc (-(3/4)) (5/4)) (hv : v ∈ Icc (-(3/4)) (5/4)) :
    0.368 ≤ kScore u v ∧ kScore u v ≤ 0.49 := by
  have e : kScore u v = Domino.Transport.remainder u v := by
    unfold kScore Domino.Transport.remainder
    ring
  have h := Domino.Transport.both hu hv
  rw [e]
  exact ⟨le_of_eq_of_le (by norm_num) h.1,h.2.trans_eq (by norm_num)⟩

private theorem below (y : ℝ) {u : ℝ} (hu : u ∈ Icc (-(3/4)) (5/4)) : y*u - hScore u ≤ hStar y := by
  rw [hStar_eq,hScore_eq]
  exact Domino.Transport.maximum y hu

/-- For every y the function yu - h(u) has a maximum on -3/4 ≤ u ≤ 5/4. Its value is h*(y), and it is attained at ψ(y)
and at no other point. -/
theorem maximum_unique (y : ℝ) :
    (ψ y ∈ Icc (-(3/4)) (5/4) ∧ IsMaxOn (fun u ↦ y*u - hScore u) (Icc (-(3/4)) (5/4)) (ψ y)) ∧
      y * ψ y - hScore (ψ y) = hStar y ∧
      ∀ u ∈ Icc (-(3/4)) (5/4), IsMaxOn (fun u ↦ y*u - hScore u) (Icc (-(3/4)) (5/4)) u → u = ψ y := by
  obtain ⟨mem,top,only⟩ := ψ_spec y
  refine ⟨⟨mem,isMaxOn_iff.mpr fun u hu ↦ (below y hu).trans_eq top.symm⟩,top,fun u hu m ↦ ?_⟩
  exact only u hu (le_antisymm (below y hu) (top.symm.trans_le (isMaxOn_iff.mp m (ψ y) mem)))

/-- ψ is nondecreasing with ψ(0) = 0 and |ψ(x) - ψ(y)| ≤ |x-y|/0.736. -/
theorem ψ_monotone : Monotone ψ ∧ ψ 0 = 0 ∧ ∀ x y, |ψ x - ψ y| ≤ |x-y| / 0.736 := by
  refine ⟨Domino.Transport.monotone,Domino.Transport.response_zero,fun x y ↦ ?_⟩
  refine (Domino.Transport.response_bound x y).trans_eq ?_
  ring

/-- info: 'PaperLower.hScore_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hScore_deriv
/-- info: 'PaperLower.maximum_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms maximum_unique

end
end PaperLower
