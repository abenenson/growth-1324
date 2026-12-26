module

public import Growth1324.Lower.Law.FixedSize.WeightChange

/-! # The near-critical change of measure for real forest pairs

One-sided marked series at a turning point give two-sided slopes by
reflection. For positive `z`, vertex slope and damping `δ`, excess greater than `2*δ` forces divergence of the damped mass.
-/
@[expose] public section
namespace Domino.Motif
open Checker.Direct.Cuts Forest Real Finset Transfer
noncomputable section

namespace Frozen

variable {m : Menu} (t : Frozen m)

/-- The excess per vertex of the weighted log change. -/
def excess (z τ : ℝ) (ρ : m.Term → ℝ) :=
  t.baseline z τ + ∑ i, t.cost i * ρ i

end Frozen

variable {c : Curve} {N : ℝ}

/-- The red statistic is evaluated on the reflected second component.
Both child-price products are included in the reference measure. -/
def Twig.two_sides {f : Forest → ℝ}
    (s : Series c size Twig.reference (fun p ↦ f p.1) N) :
    Series c size Twig.reference (fun p ↦ f p.1 + f p.2) (N+N) := by
  have swap (x : ℝ) (h : HasSum
      (fun p ↦ c.T x ^ size p * Twig.reference p * f p.1) (s.f x)) :
      HasSum (fun p ↦ c.T x ^ size p * Twig.reference p * (f p.1+f p.2)) (s.f x+s.f x) := by
    have k : HasSum (fun p ↦ c.T x ^ size p * Twig.reference p * f p.2) (s.f x) := by
      apply (Equiv.prodComm Forest Forest).hasSum_iff.mpr h |>.congr_fun
      intro p
      change _ = c.T x ^ size p.swap * Twig.reference p.swap * f p.2
      rw [size_swap,Twig.symmetric]
    simpa only [mul_add] using h.add k
  exact ⟨fun x ↦ s.f x + s.f x,swap _ s.endpoint,fun i ↦ swap _ (s.interior i),s.deriv.add s.deriv⟩

namespace Frozen
variable {m : Menu} (t : Frozen m) {ρ : m.Term → ℝ} {z δ : ℝ}

/-- The weighted one-sided difference quotient has limit
twice the vertex slope times the damped excess. -/
theorem marked_slope
    (all : Series c size Twig.reference (fun p ↦ (nodes p.1:ℝ)) N)
    (marks : ∀ i, Series c size Twig.reference (fun p ↦ m.counts i p.1) (ρ i*N)) :
    Slope size (c.reference size Twig.reference) c.q c.s
      (fun p ↦ t.marked z (c.T c.w) p - 2*δ*size p)
      ((N+N)*(t.excess z (c.T c.w) ρ - 2*δ)) := by
  have tot : Slope size (c.reference size Twig.reference) c.q c.s
      (fun p ↦ (size p:ℝ)) (N+N) := by
    simpa only [size,Nat.cast_add] using (Twig.two_sides (f := fun f ↦ (nodes f:ℝ)) all).slope
  have side (i : m.Term) : Slope size (c.reference size Twig.reference) c.q c.s
      (m.countsBoth i) (ρ i*(N+N)) := by
    rw [mul_add]
    exact (Twig.two_sides (f := m.counts i) (marks i)).slope
  have main := (tot.scale (t.baseline z (c.T c.w))).add
    (Slope.total univ _ _ (fun i ↦ (side i).scale (t.cost i)))
  have sub := main.add (tot.scale (-(2*δ)))
  simp only [neg_mul,← sub_eq_add_neg] at sub
  rw [excess,mul_comm (N+N),sub_mul,add_mul,sum_mul]
  simp only [mul_assoc] at sub ⊢
  exact sub

/-- The damped series diverges when the excess per vertex is larger than `2*δ`.
The analytic inputs are slopes of series with the actual shuffle factors. -/
theorem diverges (hz : 0 < z) (hp : 0 < N) (hd : 0 < δ)
    (all : Series c size Twig.reference (fun p ↦ (nodes p.1:ℝ)) N)
    (marks : ∀ i, Series c size Twig.reference (fun p ↦ m.counts i p.1) (ρ i*N))
    (test : 2*δ < t.excess z (c.T c.w) ρ) :
    ¬ Summable (fun p ↦ t.mass z p * exp (-(δ*size p))) := by
  have s := t.marked_slope (z := z) (δ := δ) all marks
  have h := critical_divergence size (c.reference size Twig.reference)
    (t.marked z (c.T c.w)) (fun p ↦ mul_nonneg (pow_nonneg c.pos.le _) (Twig.reference_nn p))
    c.q c.s (fun r ↦ div_nonneg (c.nn r) c.pos.le)
    (fun r ↦ (div_le_one c.pos).mpr (c.upper r))
    (fun r ↦ inv_nonneg.mpr (sub_nonneg.mpr (c.below r).le)) c.stationary hd
    (mul_pos (add_pos hp hp) (sub_pos.mpr test)) s.finite s.limit
  intro sum
  apply h
  refine sum.congr fun p ↦ ?_
  rw [Curve.reference,sub_eq_add_neg,exp_add,← mul_assoc,t.reweight p hz c.pos]

end Frozen
end
end Domino.Motif
