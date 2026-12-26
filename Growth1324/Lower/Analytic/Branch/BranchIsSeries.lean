module

public import Growth1324.Lower.Analytic.Branch.StationarySystem
public import Mathlib.Topology.Order.IntermediateValue

/-! # Identifying a stationary branch with the physical sum

`OriginKernel.identify` proves the missing equality near zero by solving
the first stationary equation on the physical sum at fixed marker.
The second equation follows by differentiation and the two solutions
then agree by local injectivity.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Filter Topology Set
noncomputable section

/-- Kernel data independent of the proposed branch. The identity is only
required on the small region where the actual series already converges. -/
structure OriginKernel (K : Point → ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 K startPoint
  axis : ∀ a, K (0,0,a) = 1-a
  physical : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), z.1 ∈ Ioo 0 z.2 →
    K (z.1,z.2,localValue z.1 z.2) = rawK z.1 z.2

variable {K : Point → ℝ} {s t : ℝ}

def liftPoint (z : ℝ × ℝ) : Point := (z.1,z.2,localValue z.1 z.2)

theorem lift_cont (hs : |s| < 1) (ht : |t| < 1/10) :
    ContinuousAt liftPoint (s,t) := by
  exact continuousAt_fst.prodMk_nhds (continuousAt_snd.prodMk_nhds (local_cont hs ht))

theorem lift_limit : Tendsto liftPoint (𝓝 (0,0)) (𝓝 startPoint) := by
  have e : liftPoint (0,0) = startPoint := by simp [liftPoint, startPoint, local_zero]
  rw [← e]
  exact lift_cont (by norm_num) (by norm_num)

private theorem wedge {P : ℝ × ℝ → Prop} (h : ∀ᶠ z in 𝓝 (0,0), P z) :
    ∀ᶠ s in 𝓝[>] 0, ∀ t ∈ Icc s (2*s), P (s,t) := by
  obtain ⟨r,hr,k⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (half_pos hr))] with s hs ls t ht
  change 0 < s at hs
  apply k
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
    abs_of_pos hs, abs_of_pos (hs.trans_le ht.1)]
  constructor <;> linarith [ht.2]

private theorem bracket (hs : s ∈ Ioo 0 (1/100))
    (a : partialA K (liftPoint (s,s)) < -(3/4))
    (b : -(5/4) < partialA K (liftPoint (s,2*s))) :
    firstEq K (liftPoint (s,s)) < 0 ∧ 0 < firstEq K (liftPoint (s,2*s)) := by
  obtain ⟨h,l⟩ := hs
  simp only [firstEq, liftPoint, chosen] at *
  constructor
  · nlinarith [mul_lt_mul_of_pos_left a h]
  nlinarith [mul_lt_mul_of_pos_left b h]

private theorem seed_second (hs : s ∈ Ioo 0 t) (ht : t ∈ Ioo 0 (1/10))
    (hk : ContDiffAt ℝ 2 K (liftPoint (s,t)))
    (eq : ∀ᶠ z in 𝓝 (s,t), z.1 ∈ Ioo 0 z.2 → K (liftPoint z) = rawK z.1 z.2)
    (f : firstEq K (liftPoint (s,t)) = 0) :
    secondEq K (liftPoint (s,t)) = 0 := by
  have a := local_analytic ht ((abs_of_pos hs.1).trans_lt hs.2)
  refine second_of_first (b := baseValue t) (A := fun y ↦ localValue y t)
    (hk.differentiableAt (by norm_num)) a.differentiableAt.hasDerivAt ?_ f
  have u := (tendsto_id (x := 𝓝 s)).prodMk_nhds (tendsto_const_nhds (x := t))
  filter_upwards [u.eventually eq, Ioo_mem_nhds hs.1 hs.2] with y ey hy
  simp only [id_eq] at ey
  exact (show chosen.x*t*(1+y)*(localValue y t-baseValue t) +
      y*K (liftPoint (y,t)) = 0 by rw [ey hy]; exact seed_kernel ht hy)

/-- Existence on the actual sum, arbitrarily close to the origin,
without using a candidate solution or the inverse function theorem. -/
theorem OriginKernel.physical_solution (k : OriginKernel K)
    {U : Set Point} (hu : U ∈ 𝓝 startPoint) :
    ∀ᶠ s in 𝓝[>] 0, ∃ t ∈ Ioo s (2*s), liftPoint (s,t) ∈ U ∧
      critical K (liftPoint (s,t)) = (s,0,0) := by
  have c : ContinuousAt (partialA K) startPoint :=
    (partial_smooth k.smooth _).continuousAt
  have m := partial_origin k.smooth k.axis
  have b := c.tendsto.eventually (Ioo_mem_nhds
    (show -(5/4) < partialA K startPoint by rw [m]; norm_num)
    (show partialA K startPoint < -(3/4) by rw [m]; norm_num))
  have l := lift_limit.eventually
    ((k.smooth.eventually (by decide)).and (b.and (eventually_mem_set.mpr hu)))
  have j : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), z.1 ∈ Ioo 0 z.2 →
      K (liftPoint z) = rawK z.1 z.2 := k.physical
  filter_upwards [wedge (l.and j.eventually_nhds), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/100 by norm_num))]
    with s h ps ls
  change 0 < s at ps
  have u : s ≤ 2*s := by linarith
  have q := bracket ⟨ps,ls⟩ (h s (left_mem_Icc.mpr u)).1.2.1.2
    (h (2*s) (right_mem_Icc.mpr u)).1.2.1.1
  have d : ContinuousOn (fun t ↦ firstEq K (liftPoint (s,t))) (Icc s (2*s)) := by
    intro t ht
    have a := (critical_smooth (h t ht).1.1).continuousAt.snd.fst
    have e := lift_cont (s := s) (t := t) (by rw [abs_of_pos ps]; linarith)
      (by rw [abs_of_pos (ps.trans_le ht.1)]; linarith [ht.2])
    exact ((a.comp e).comp (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc u d (show (0:ℝ) ∈ _ from ⟨q.1.le,q.2.le⟩)
  have a := ht.1.lt_of_ne (fun eq ↦ q.1.ne (eq.symm ▸ e))
  have r := ht.2.lt_of_ne (fun eq ↦ q.2.ne' (eq ▸ e))
  have v := h t ht
  have g := seed_second ⟨ps,a⟩ ⟨ps.trans a, by linarith⟩ v.1.1 v.2 e
  exact ⟨t,⟨a,r⟩,v.1.2.2,Prod.ext rfl (Prod.ext e g)⟩

/-- Agreement follows from convergence to `startPoint` as `s → 0⁺` and
the stationary equations on the proposed branch. -/
theorem OriginKernel.identify (k : OriginKernel K) {T Y : ℝ → ℝ}
    (lim : Tendsto (fun s ↦ (s,T s,Y s)) (𝓝[>] 0) (𝓝 startPoint))
    (stat : ∀ᶠ s in 𝓝[>] 0, critical K (s,T s,Y s) = (s,0,0)) :
    ∀ᶠ s in 𝓝[>] 0, Physical T Y s := by
  obtain ⟨U,hu,inj⟩ := critical_unique k.smooth k.axis
  filter_upwards [lim.eventually (eventually_mem_set.mpr hu), stat,
    k.physical_solution hu, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1/20 by norm_num))] with s h a b ps ls
  change 0 < s at ps
  obtain ⟨t,ht,v,e⟩ := b
  have p : (s,T s,Y s) = (s,t,localValue s t) := inj h v (a.trans e.symm)
  obtain ⟨u,r⟩ := Prod.mk.inj (Prod.mk.inj p).2
  rw [Physical, u, r]
  exact (origin_sum (by rw [abs_of_pos ps]; linarith)
    (by rw [abs_of_pos (ps.trans ht.1)]; linarith [ht.2])).hasSum

/-- Discharges the local identity in `Regular` for a stationary solution. -/
theorem OriginKernel.regular (k : OriginKernel K) {T Y : ℝ → ℝ} {w : ℝ}
    (lim : Tendsto (fun s ↦ (s,T s,Y s)) (𝓝[>] 0) (𝓝 startPoint))
    (stat : ∀ᶠ s in 𝓝[>] 0, critical K (s,T s,Y s) = (s,0,0))
    (ha : ∀ x ∈ Ioo 0 w, AnalyticAt ℝ T x ∧ AnalyticAt ℝ Y x ∧ 0 < T x ∧ 0 < deriv T x) :
    Regular T Y w := by
  exact ⟨ha,k.identify lim stat⟩

end
end Domino.Motif.Eight
