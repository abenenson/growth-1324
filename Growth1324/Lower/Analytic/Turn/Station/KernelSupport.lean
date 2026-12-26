module

public import Growth1324.Lower.Analytic.Turn.Station.Ordered.MonotoneRadical
public import Growth1324.Lower.Analytic.Turn.Station.QuadraticSupport

/-! # Ordered remainder and quadratic support for the chosen kernel -/
@[expose] public section
namespace Domino.Motif.Eight.Station
open Forest Weights Filter Topology Set
noncomputable section


/-- Exact cut formula at every differentiable point with nonzero gap. -/
theorem cut_formula {s t : ℝ} (a : DifferentiableAt ℝ u t) (b : DifferentiableAt ℝ k t)
    (p : 1-k t*s ≠ 0) :
    cutValue s t = pureValue s t + t * (deriv u t * (1-k t*s)⁻¹ +
      u t * (deriv k t*s*(1-k t*s)⁻¹*(1-k t*s)⁻¹)) := by
  have d := (b.mul_const s).const_sub 1
  have e : DifferentiableAt ℝ (fun z ↦ u z / (1-k z*s)) t := a.div d p
  unfold cutValue pureValue
  rw [deriv_fun_mul differentiableAt_fun_id e,deriv_id'',
    deriv_fun_div a d p,deriv_const_sub,deriv_mul_const]
  field_simp
  ring
  exact b

theorem gap_pos (x : Point) (h : x ∈ rect) : 0 < 1-k (T x)*S x := by
  exact k_bound (time_mem h).1 (time_hi (time_mem h)) (h.2.1.trans (by norm_num))

theorem ordered_red :
    Good (fun x ↦ pureValue (S x) (T x)) ∧ Good (fun x ↦ cutValue (S x) (T x)) := by
  have s := marker_ord (n := 2)
  have t := size_ord (n := 2)
  have i := (red_k.val.mul s).invSub (c := 1) gap_pos
  have r : Good (fun x ↦ pureValue (S x) (T x)) := by
    apply (red_u.val.mul i).transfer
    intro x _
    filter_upwards with y
    exact (div_eq_mul_inv _ _).symm
  refine ⟨r,?_⟩
  apply (r.add (t.mul ((red_u.slope.mul i).add
    (red_u.val.mul (((red_k.slope.mul s).mul i).mul i))))).transfer
  intro x hx
  have j : ContinuousAt (fun y ↦ 1-k (T y)*S y) x := continuousAt_const.sub
    (((red_k.an _ (time_mem hx)).continuousAt.comp (t.base.an x hx).continuousAt).mul
      (s.base.an x hx).continuousAt)
  filter_upwards [time_near (red_u.an _ (time_mem hx)).eventually_analyticAt,
    time_near (red_k.an _ (time_mem hx)).eventually_analyticAt,
    j.eventually_ne (gap_pos x hx).ne'] with y a b p
  exact (cut_formula a.differentiableAt b.differentiableAt p).symm
/-- On `rect`, the remainder is ordered through two levels of marker and value partials. -/
theorem ordered_remainder : Ordered 2 remainder := by
  exact (sources_of_red red_u.val ordered_red.1 ordered_red.2).ordered safe_rect

variable {x y : Point}

theorem criticalAnalytic8 (hx : x ∈ rect) : AnalyticAt ℝ (critical kernel8) x := by
  exact (ordered_remainder.station hx).2.2

theorem domain_rect : domain ⊆ rect := by
  obtain ⟨_,_,_,_,a,_,_,b,_,_,c⟩ := geometry
  exact Icc_subset_Icc le_rfl ⟨a,b,c⟩
/-- Under `PathChecks8`, the value partial of `G` is below `-1/20` throughout `domain`. -/
theorem Gz_neg (p : PathChecks8) (hx : x ∈ domain) : part false G x < -1/20 := by
  exact vertical_bound p ordered_remainder.Gz hx

/-- The only numerical premise used here is the high-corner vertical bound. -/
theorem support8 (p : PathChecks8) (hx : x ∈ domain) (hy : y ∈ domain)
    (same : x.2.1 = y.2.1) (ord : x ≤ y ∨ y ≤ x) (gx : G x = 0) (gy : G y = 0) :
    F x + M x*(S y-S x) + T x*chosen.ell*(S y-S x)^2 ≤ F y := by
  exact ordered_remainder.support8 (domain_rect hx) (domain_rect hy) same ord gx gy
    ((Gz_neg p hx).trans (by norm_num))

end
end Domino.Motif.Eight.Station
