module

public import Growth1324.Lower.Analytic.Endpoint.SimpleSite

/-! # Physical endpoint germs and the scalar divisor model -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

variable {T Y : ℝ → ℝ} {w D s : ℝ}

/-- The physical vertical coordinate at fixed size. -/
def markerValue (t s : ℝ) := localValue s t

/-- The divisor computed using only the scalar series and the explicit frozen block. -/
def markerDiv (k : Option ℕ) (t s : ℝ) := (frozenBlock k (s,t,markerValue t s)).divisor s

theorem Turn.marker_analytic (h : Turn T Y w D) (hs : s ∈ Ioo 0 w) :
    AnalyticAt ℝ (markerValue (T w)) s := by
  refine analytic_weighted_sum (F := fun p : Pair ↦ fun y ↦ chosen.marker y p.2.mirror)
    (g := fun p ↦ T w ^ size p * reference p)
    (fun _ ↦ marker_power Power.identity _) (show w < w+1 by linarith) ?_
    (by rw [abs_of_pos hs.1]; exact hs.2)
  refine (HasSum.summable h.sum_end).congr fun p ↦ ?_
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg h.size_pos.le _) (reference_nn _))]
  rfl

theorem Turn.marker_safe (h : Turn T Y w D) (hs : s ∈ Ioo 0 w)
    (safe : safeAt s (T w) (markerValue (T w) s)) :
    ∀ᶠ y in 𝓝 s, safeAt y (T w) (markerValue (T w) y) := by
  have j := kernel8_smooth (x := (s,T w,markerValue (T w) s)) (hs.2.le.trans h.small)
    h.size_pos.le h.upper safe
  exact (continuousAt_id.prodMk (continuousAt_const.prodMk
    (h.marker_analytic hs).continuousAt)).eventually j.2

/-- Obtain the endpoint value of the actual weighted blue vector by a size limit. -/
theorem Turn.marker_Q (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (hs : s ∈ Ioo 0 w)
    (safe : safeAt s (T w) (markerValue (T w) s)) :
    six blueCount chosen.blue s (T w) = fullQ (s,T w,markerValue (T w) s) := by
  have sm := hs.2.le.trans h.small
  have j := (continuousWithinAt_const (b := s)).prodMk
    (h.flat.continuousWithinAt.prodMk (h.left_local (Ioo_subset_Icc_self hs)))
  have q := (full_smooth (z := (s,T w,markerValue (T w) s)) sm h.size_pos.le h.upper safe).2.2
  have v : LeftSix w (fun x ↦ fullQ (s,T x,markerValue (T x) s)) :=
    q.pack.continuousAt.comp_continuousWithinAt_of_eq j rfl
  have b := h.fixed_six o blue_sub (G := chosen.blue) (fun a ↦ by
    rw [blue,abs_of_pos (positive _)]
    exact (price_range _).2.trans (cutCount_one _)) s (Ioo_subset_Icc_self hs)
  have k := kernel8_smooth (x := (s,T w,markerValue (T w) s)) sm h.size_pos.le h.upper safe
  refine b.eq v ?_
  filter_upwards [h.near,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs.2),
    j.tendsto.eventually k.2] with x hx sx safe'
  exact (h.regular.full hx.1 hs.1 (show s < x from sx).le sm hx.2.1 safe').2.2

/-- Equality as germs transfers derivatives of all orders, even at a divisor zero. -/
theorem Turn.marker_block (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (safe : safeAt s (T w) (markerValue (T w) s)) (k : Option ℕ) :
    siteBlock k (T w) =ᶠ[𝓝 s] fun y ↦ frozenBlock k (y,T w,markerValue (T w) y) := by
  filter_upwards [h.marker_safe hs safe,Ioo_mem_nhds hs.1 hs.2] with y a hy
  unfold siteBlock frozenBlock
  rw [h.marker_Q o hy a]

theorem Turn.marker_divisor (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (safe : safeAt s (T w) (markerValue (T w) s)) (k : Option ℕ) :
    siteDiv k (T w) =ᶠ[𝓝 s] markerDiv k (T w) := by
  filter_upwards [h.marker_block o hs safe k] with y e
  exact congrArg (fun b : Block ↦ b.divisor y) e

/-- Residual in marker and value coordinates, keeping size and the anchor fixed. -/
def residual8 (t a : ℝ) (z : ℝ × ℝ) := vertical z.1 t a z.2

theorem residual8_diff {t y : ℝ} (a : ℝ) (hs : 0 < s) (sm : s ≤ 1) (lo : 0 ≤ t)
    (hi : t ≤ 1/5) (safe : safeAt s t y) : DifferentiableAt ℝ (residual8 t a) (s,y) := by
  have d := (kernel8_smooth (x := (s,t,y)) sm lo hi safe).1.differentiableAt (by norm_num)
  have g : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ (z.1,t,z.2)) (s,y) := by fun_prop
  have b : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ chosen.cs z.1 t * (z.2-a)) (s,y) := by
    unfold cs
    have e : (s,y).1 ≠ 0 := hs.ne'
    fun_prop
  exact (d.comp (s,y) g).add b

/-- An implicit derivative at the actual physical marker value. -/
theorem Turn.marker_deriv (h : Turn T Y w D) (hs : s ∈ Ioo 0 w)
    (safe : safeAt s (T w) (markerValue (T w) s)) :
    let J := fderiv ℝ (residual8 (T w) (baseValue (T w))) (s,markerValue (T w) s)
    J (0,1) ≠ 0 → deriv (markerValue (T w)) s = -J (1,0) / J (0,1) := by
  let J := fderiv ℝ (residual8 (T w) (baseValue (T w))) (s,markerValue (T w) s)
  have v := (h.marker_analytic hs).differentiableAt.hasDerivAt
  have d := residual8_diff (baseValue (T w)) hs.1 (hs.2.le.trans h.small) h.size_pos.le
    h.upper safe
  have e := d.hasFDerivAt.comp_hasDerivAt_of_eq s ((hasDerivAt_id' s).prodMk v) rfl
  have zero : J (1,deriv (markerValue (T w)) s) = 0 := by
    refine e.unique ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds hs.1 hs.2,h.marker_safe hs safe] with y hy a
    exact h.vertical_zero hy a
  have pair (m : ℝ) : ((1,m) : ℝ × ℝ) = (1,0) + m • (0,1) := by ext <;> simp
  rw [pair,map_add,map_smul,smul_eq_mul] at zero
  dsimp only
  intro nz
  exact (eq_div_iff nz).mpr (eq_neg_of_add_eq_zero_right zero)

end
end Domino.Motif.Eight
