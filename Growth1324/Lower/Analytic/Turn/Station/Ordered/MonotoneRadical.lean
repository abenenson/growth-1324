module

public import Growth1324.Lower.Analytic.Turn.Station.Ordered.SizeInput

/-! # Monotone radical and signed-free derivative of the empty red source -/
@[expose] public section
namespace Domino.Motif.Eight.Station
open Forest Weights Filter Topology Set
noncomputable section


open scoped ContDiff
variable {t : ℝ}

theorem Red.mono {f : ℝ → ℝ} (h : Red f) : MonotoneOn f times := by
  have mem (s : ℝ) (hs : s ∈ times) : ((0,s,1) : Point) ∈ rect :=
    ⟨⟨le_rfl,hs.1,le_rfl⟩,by norm_num,hs.2,by norm_num⟩
  intro x hx y hy l
  exact h.val.base.mono (mem x hx) (mem y hy) ⟨le_rfl,l,le_rfl⟩

theorem radical_near (h : t ∈ times) :
    ∀ᶠ r in 𝓝 t, 0 < chosen.U r ∧ 0 < disc r := by
  have a : Continuous chosen.U := by unfold U; fun_prop
  have b : Continuous disc := by unfold disc U L; fun_prop
  exact (a.continuousAt.eventually (lt_mem_nhds (lt_trans (by norm_num)
    (bounds h.1 (time_hi h)).1))).and
    (b.continuousAt.eventually (lt_mem_nhds (disc_pos h.1 (time_hi h))))

theorem root_an (h : t ∈ times) : AnalyticAt ℝ v t := by
  have a : ContDiffAt ℝ ω chosen.U t := by unfold U; fun_prop
  have b : ContDiffAt ℝ ω disc t := by unfold disc U L; fun_prop
  obtain ⟨l,d⟩ := (radical_near h).self_of_nhds
  have j : 0 < chosen.U t + Real.sqrt (disc t) := add_pos l (Real.sqrt_pos.mpr d)
  exact (contDiffAt_const.div (a.add (b.sqrt d.ne')) j.ne').analyticAt

theorem root_order : Good (fun x ↦ v (T x)) := by
  apply size_lift (fun _ h ↦ root_an h) (fun _ h ↦ (red_bounds h).1.le)
  intro x hx y hy le
  have j := red_loss_full.mono hx hy le
  have k := red_beta.mono hx hy le
  have a := (radical_near hx).self_of_nhds.1
  have b := (radical_near hy).self_of_nhds.1
  have l : chosen.U y ≤ chosen.U x := by linarith
  have d : disc y ≤ disc x := by
    change chosen.U y ^ 2 - 4*y^2*chosen.x*chosen.L y ≤
      chosen.U x ^ 2 - 4*x^2*chosen.x*chosen.L x
    unfold beta at k
    linarith only [k,pow_le_pow_left₀ b.le l 2]
  exact div_le_div_of_nonneg_left (by norm_num) (add_pos_of_pos_of_nonneg b (Real.sqrt_nonneg _))
    (add_le_add l (Real.sqrt_le_sqrt d))

/-- The quadratic is valid on an open neighborhood, even at time zero. -/
theorem redGerm8 (h : t ∈ times) :
    ∀ᶠ r in 𝓝 t, 1 + beta r*v r*v r = chosen.U r*v r ∧
      0 < chosen.U r - 2*beta r*v r := by
  filter_upwards [radical_near h] with r hr
  have sq := Real.sq_sqrt hr.2.le
  have e : disc r = chosen.U r^2 - 4*beta r := by unfold disc beta; ring
  have pos := Real.sqrt_pos.mpr hr.2
  have p := add_pos hr.1 pos
  have id : chosen.U r - 2*beta r*v r = Real.sqrt (disc r) := by
    unfold v
    field_simp
    linarith only [sq,e]
  refine ⟨?_,id.symm ▸ pos⟩
  unfold v
  field_simp
  linarith only [sq,e]

theorem red_v : Red v := by
  let H := fun t ↦ 1-chosen.U t
  have b : Red H := red_loss_full
  have j := root_order
  have k := red_beta
  have g := b.val.add (((ordered_const (show (0:ℝ) ≤ 2 by norm_num)).mul k.val).mul j)
  have inv := g.invSub (c := 1) (by
    intro x hx
    have p := (redGerm8 (time_mem hx)).self_of_nhds.2
    unfold H
    linarith only [p])
  refine ⟨fun _ h ↦ root_an h,j,?_⟩
  apply (((b.slope.mul j).add ((k.slope.mul j).mul j)).mul inv).transfer
  intro x hx
  apply time_near (p := fun t ↦ (deriv H t*v t + deriv beta t*v t*v t) *
    (1-(H t+2*beta t*v t))⁻¹ = deriv v t)
  have h := time_mem hx
  filter_upwards [(redGerm8 h).eventually_nhds,(root_an h).eventually_analyticAt,
    (b.an _ h).eventually_analyticAt,(k.an _ h).eventually_analyticAt] with t he va ha ba
  have eq : v =ᶠ[𝓝 t] fun r ↦ 1+H r*v r+beta r*v r*v r := by
    filter_upwards [he] with r hr
    unfold H
    linarith only [hr.1]
  have nz : 0 < 1-(H t+2*beta t*v t) := by
    have p := (show ∀ᶠ r in 𝓝 t, 1 + beta r*v r*v r = chosen.U r*v r ∧
      0 < chosen.U r - 2*beta r*v r from he).self_of_nhds.2
    unfold H
    linarith only [p]
  have a := va.differentiableAt.hasDerivAt
  have m := ((hasDerivAt_const t (1:ℝ)).add (ha.differentiableAt.hasDerivAt.mul a)).add
    ((ba.differentiableAt.hasDerivAt.mul a).mul a)
  have l := a.unique (m.congr_of_eventuallyEq eq)
  rw [← div_eq_mul_inv,div_eq_iff nz.ne']
  simp only [Pi.mul_apply] at l
  linarith only [l]

theorem u_identity (h : t ∈ times) :
    ∀ᶠ r in 𝓝 t, u r * (1-(loss r+beta r*v r)) = 1 ∧ 0 < u r := by
  have co : ContinuousAt (fun r ↦ 1+p r) t := by
    have k := (root_an h).continuousAt
    unfold p
    fun_prop
  have pp : 0 < 1+p t := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (mul_nonneg h.1 x_pos.le) (red_bounds h).1.le)
  filter_upwards [redGerm8 h,co.eventually (lt_mem_nhds pp),
    (root_an h).continuousAt.eventually (lt_mem_nhds (red_bounds h).1)] with r e a b
  refine ⟨?_,div_pos b a⟩
  rw [u,div_mul_eq_mul_div,div_eq_iff (show 0 < 1+p r from a).ne',one_mul]
  have j : 1-loss r = chosen.U r + r*chosen.x := by unfold loss U; ring
  unfold p
  linear_combination v r * j - e.1
/-- The empty red source `u` satisfies `Red`, including the bounds on its size derivative. -/
theorem red_u : Red u := by
  have g := red_loss.add (red_beta.mul red_v)
  have pos (r : ℝ) (hr : r ∈ times) : 0 < 1-(loss r+beta r*v r) := by
    have h := (u_identity hr).self_of_nhds
    exact pos_of_mul_pos_right (lt_of_lt_of_eq one_pos h.1.symm) h.2.le
  refine (g.inverse pos).transfer ?_
  intro t h
  filter_upwards [u_identity h] with r he
  exact (eq_inv_of_mul_eq_one_left he.1).symm
/-- The factor `k` satisfies `Red`, including the bounds on its size derivative. -/
theorem red_k : Red k := by
  exact (red_time.mul red_L).mul red_v

end
end Domino.Motif.Eight.Station
