module

public import Growth1324.Lower.Markers.States.SiteShape
public import Growth1324.Lower.Analytic.Turn.Divisors.LocalTurnBox
public import Growth1324.Lower.Analytic.Turn.Graph.FirstCrossing

/-! # Lower bounds for `siteDiv (some 0)` at a first crossing

The facts about the crossing come from
`FirstCrossing.turn`, `FirstCrossing.off`, the marker interval and the wide box. The
floor `L_floor` takes the place of
`Eight.root_order`. -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

variable {T Y : ℝ → ℝ} {w D t r : ℝ}

/-! ## The endpoint block is the diagonal limit of site blocks

The dominated convergence proof is split into two steps. -/

theorem strip_cont (a u : Forest) : Continuous (fun s ↦ chosen.strip s a u) := by
  induction u with
  | nil => exact continuous_const
  | node b u _ ih =>
    exact continuous_const.add
      ((continuous_const.add (continuous_const.mul continuous_id')).mul ih)

theorem weighed_joint {M : ℝ → Obs} (cm : ∀ a, Continuous (fun s ↦ M s a)) (p : Pair) :
    Continuous (fun z : ℝ × ℝ ↦ weighed blueCount chosen.blue (M z.1) z.2 p) := by
  have m : Continuous (fun z : ℝ × ℝ ↦ M z.1 p.2) := (cm p.2).comp continuous_fst
  have r : Continuous (fun z : ℝ × ℝ ↦ raw blueCount z.2 p) :=
    (((continuous_snd.pow _).mul continuous_const).mul continuous_const).mul continuous_const
  exact (r.mul continuous_const).mul m

theorem weighed_le {L K : Obs} {t₁ : ℝ} (ht : t ∈ Icc 0 t₁) (hm : ∀ a, |L a| ≤ K a) (p : Pair) :
    ‖weighed blueCount chosen.blue L t p‖ ≤ ‖weighed blueCount chosen.blue K t₁ p‖ := by
  have r : |raw blueCount t p| ≤ |raw blueCount t₁ p| := by
    rw [abs_of_nonneg (blue_raw_nn ht.1 p),abs_of_nonneg (blue_raw_nn (ht.1.trans ht.2) p)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ht.1 ht.2 _) (mass_pos _).le) (mass_pos _).le) (Nat.cast_nonneg _)
  simp only [weighed,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_right r (abs_nonneg _))
    ((hm _).trans (le_abs_self _)) (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Dominated convergence with the marker and the size moving together. -/
theorem Turn.diag_total (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) {M : ℝ → Obs}
    (cm : ∀ a, Continuous (fun s ↦ M s a))
    (bd : ∀ s ∈ Icc 0 w, ∀ a, |M s a| ≤ chosen.marker w a) :
    ContinuousWithinAt (fun x ↦ total blueCount chosen.blue (T x) (M x)) (Iio w) w := by
  have a := (h.endpoint_raw o blue_sub blue_abs_cut (M := chosen.marker w)
    (small_marker h.pos.le le_rfl)).norm
  have b (z : ℝ × ℝ) (hz : z ∈ Icc 0 w ×ˢ Icc 0 (T w)) (p : Pair) :
      ‖weighed blueCount chosen.blue (M z.1) z.2 p‖ ≤
        ‖weighed blueCount chosen.blue (chosen.marker w) (T w) p‖ :=
    weighed_le hz.2 (bd z.1 hz.1) p
  have c : ContinuousOn (fun z : ℝ × ℝ ↦ total blueCount chosen.blue z.2 (M z.1))
      (Icc 0 w ×ˢ Icc 0 (T w)) := by
    refine (continuousOn_tsum
      (f := fun p (z : ℝ × ℝ) ↦ weighed blueCount chosen.blue (M z.1) z.2 p)
      (fun p ↦ (weighed_joint cm p).continuousOn) a (fun p z hz ↦ b z hz p)).congr ?_
    exact fun z hz ↦ total_of_raw (a.of_norm_bounded (b z hz)).hasSum
  have e : Tendsto (fun x ↦ (x,T x)) (𝓝[<] w) (𝓝[Icc 0 w ×ˢ Icc 0 (T w)] (w,T w)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
      h.flat.continuousWithinAt.tendsto,?_⟩
    filter_upwards [h.near] with x hx
    exact ⟨⟨hx.1.1.le,hx.1.2.le⟩,(h.interior x hx.1).2.2.1.le,
      (h.regular.upper h.flat.continuousWithinAt hx.1).le⟩
  have r := (c (w,T w)
    ⟨right_mem_Icc.mpr h.pos.le,right_mem_Icc.mpr h.size_pos.le⟩).tendsto.comp e
  exact r

theorem Turn.blue_end (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) :
    six blueCount chosen.blue w (T w) = fullQ (w,T w,Y w) := by
  have n (a : Forest) := h.diag_total o (M := fun _ ↦ iso a) (fun _ ↦ continuous_const)
    (fun _ _ ↦ small_iso h.pos.le a)
  have m := h.diag_total o (M := fun s ↦ chosen.marker s) marker_cont
    (fun _ hs ↦ small_marker hs.1 hs.2)
  have k (a : Forest) := h.diag_total o (M := fun s ↦ chosen.strip s a) (strip_cont a)
    (fun _ hs ↦ small_strip hs.1 hs.2 a)
  have a : ContinuousWithinAt (fun x ↦ pack (six blueCount chosen.blue x (T x))) (Iio w) w :=
    ((n nil).prodMk ((n leaf).prodMk m)).prodMk
      ((k leaf).prodMk ((k twig).prodMk (k two)))
  have b : Tendsto (fun x ↦ pack (six blueCount chosen.blue x (T x))) (𝓝[<] w)
      (𝓝 (pack (fullQ (tangent w (T w) (Y w) D w)))) := Tracks.limit h.full_pair.2
  have e := tendsto_nhds_unique a.tendsto b
  rw [tangent_center] at e
  exact congrArg unpack e

theorem Turn.end_div (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (i : Option ℕ) :
    siteDiv i (T w) w = (frozenBlock i (w,T w,Y w)).divisor w := by
  simp only [siteDiv,siteBlock,frozenBlock,h.blue_end o]

/-! ## Monotonicity up to the endpoint -/

theorem blend_zero (Q Z : Six) : blend Q Z 0 = Q := by
  cases Q
  simp [blend,Six.plus,Six.scale]

/-- The shape chain states the marked response on the open interval. With zero feedback the
same cone argument includes the endpoint. -/
theorem Turn.sitePhi_K (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) :
    MarkerK (Ioc 0 w) (fun s ↦ sitePhi (T w) s 0) := by
  have q : SixK (Ioc 0 w) (siteQ (T w)) :=
    (blue_K (G := chosen.blue) (A := fun s ↦ six blueCount chosen.blue s (T w))
      (convex_Ioc _ _) (fun _ hs ↦ hs.1.le) h.size_pos.le (fun _ ↦ (positive _).le)
      (fun _ hs ↦ h.blue_sum o ⟨hs.1.le,hs.2⟩ blue_abs_cut)).scale h.size_pos.le
  have d (s : ℝ) (_ : s ∈ Ioc 0 w) : 0 < 1-(siteQ (T w) s).empty := by
    change 0 < 1-T w*(six blueCount chosen.blue s (T w)).empty
    rw [h.blue_empty o s]
    exact div_pos (add_pos one_pos (p_bounds h.size_pos h.upper).1)
      (v_bounds h.size_pos.le h.upper).1
  refine (normalized_K (I := Ioc 0 w) h.size_pos (fun _ hs ↦ hs.1.le) q d).congr
    fun s _ ↦ ?_
  dsimp only
  rw [sitePhi,phiAt,normalized_response (r := 0) _ _ _ (by norm_num),blend_zero]

/-- Interior divisor against the endpoint divisor, the same slot `some d` on both sides. -/
theorem Turn.right_floor (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hr : r ∈ Ioc 0 w) (d : ℕ) :
    redDiv (T w) r - redDiv (T w) w + (frozenBlock (some d) (w,T w,Y w)).divisor w ≤
      siteDiv (some d) (T w) r := by
  have m : sitePhi (T w) r 0 ≤ sitePhi (T w) w 0 :=
    (h.sitePhi_K o).mono hr ⟨h.pos,le_rfl⟩ hr.2
  have e := h.end_div o (some d)
  rw [response_some] at e
  rw [response_some]
  linarith only [m,e]

/-! ## The red divisor has an exact difference -/

theorem redDiv_closed (hr : 0 < r) :
    redDiv t r = chosen.U t-t*chosen.L t*r-chosen.x*t/r := by
  have e := chosen.denominator r t hr.ne'
  unfold redDiv
  apply mul_left_cancel₀ hr.ne'
  rw [e,mul_sub,mul_sub,mul_div_cancel₀ _ hr.ne']
  ring

theorem red_change (hr : 0 < r) (hw : 0 < w) :
    redDiv t w-redDiv t r = t*(w-r)*(chosen.x/(r*w)-chosen.L t) := by
  rw [redDiv_closed hr,redDiv_closed hw]
  have a := hr.ne'
  have b := hw.ne'
  field_simp
  ring

/-- `t₁`, `w₁` and `c` are rounded up. `r₀`, `w₀` and `l₀` are rounded down. -/
theorem red_test {r₀ w₀ w₁ t₁ l₀ c : ℝ} (r0 : 0 < r₀) (w0 : 0 < w₀)
    (lo : r₀ ≤ r) (hr : r ≤ w) (wl : w₀ ≤ w) (wh : w ≤ w₁)
    (ht : 0 ≤ t) (hi : t ≤ t₁) (hl : l₀ ≤ chosen.L t)
    (nn : 0 ≤ chosen.x/(r₀*w₀)-l₀)
    (chk : t₁*(w₁-r₀)*(chosen.x/(r₀*w₀)-l₀) ≤ c) :
    redDiv t w-redDiv t r ≤ c := by
  have rp : 0 < r := r0.trans_le lo
  have wp : 0 < w := w0.trans_le wl
  have a : chosen.x/(r*w) ≤ chosen.x/(r₀*w₀) :=
    div_le_div₀ x_pos.le le_rfl (mul_pos r0 w0) (mul_le_mul lo wl w0.le rp.le)
  have b : 0 ≤ w-r := sub_nonneg.mpr hr
  rw [red_change rp wp]
  calc
    _ ≤ t*(w-r)*(chosen.x/(r₀*w₀)-l₀) :=
      mul_le_mul_of_nonneg_left (sub_le_sub a hl) (mul_nonneg ht b)
    _ ≤ t₁*(w₁-r₀)*(chosen.x/(r₀*w₀)-l₀) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hi (sub_le_sub wh lo) b (ht.trans hi)) nn
    _ ≤ c := chk

/-- All three coefficients of `L` are positive. -/
theorem L_floor (ht : 0 ≤ t) : 71/100 ≤ chosen.L t := by
  norm_num [Weights.L,Weights.m,Weights.ell,Weights.y,Weights.c,Weights.d,chosen]
  linarith [ht,sq_nonneg t]

end
end Domino.Motif.Eight

/-! ## Rational floors at the first crossing -/

namespace Domino.Motif.Eight.Trajectory
open Station Set
noncomputable section

variable {f : ℝ → Point} {w D r : ℝ}

theorem roughBox : 487/1000 < left ∧ right < 488/1000 ∧ 177/1000 < tlo ∧ thi < 178/1000 := by
  norm_num [left,right,tlo,thi,Station.center]

/-- Three-digit bounds for marker and size. The endpoint divisor also needs the separate `edge` estimate. -/
theorem FirstCrossing.numbers (h : FirstCrossing f w D) :
    487/1000 < w ∧ w < 488/1000 ∧ 177/1000 ≤ size8 f w ∧ size8 f w ≤ 178/1000 := by
  obtain ⟨a,b,c,d⟩ := roughBox
  have x := h.widePoint
  exact ⟨a.trans h.marker.1,h.marker.2.trans b,c.le.trans x.1.2.1,x.2.2.1.trans d.le⟩

theorem FirstCrossing.edge (h : FirstCrossing f w D) :
    98/1000 ≤ (frozenBlock (some 0) (w,size8 f w,value8 f w)).divisor w := by
  have a : ((BlockDiv.cutResult.lo:ℤ):ℝ) ≤
      (frozenBlock (some 0) (w,size8 f w,value8 f w)).divisor w*((Compact.scale 12:ℤ):ℝ) :=
    (BlockDiv.enclosures h.widePoint 0).1.mem.1
  norm_num [BlockDiv.cutResult,Compact.scale] at a
  linarith only [a]

/-- One rational test at `r₀` gives a floor on the whole interval from `r₀` to the turn. -/
theorem FirstCrossing.site_floor (h : FirstCrossing f w D) {r₀ c : ℝ} (r0 : 0 < r₀)
    (nn : 0 ≤ chosen.x/(r₀*(487/1000))-71/100)
    (chk : 178/1000*(488/1000-r₀)*(chosen.x/(r₀*(487/1000))-71/100) ≤ c)
    (hr : r ∈ Ico r₀ w) : 98/1000-c ≤ siteDiv (some 0) (size8 f w) r := by
  obtain ⟨a,b,_,d⟩ := h.numbers
  have u : redDiv (size8 f w) w-redDiv (size8 f w) r ≤ c :=
    red_test r0 (by norm_num) hr.1 hr.2.le a.le b.le h.turn.size_pos.le d
      (L_floor h.turn.size_pos.le) nn chk
  have v := h.turn.right_floor h.off ⟨r0.trans_le hr.1,hr.2.le⟩ 0
  linarith only [u,v,h.edge]

theorem FirstCrossing.near_floor (h : FirstCrossing f w D) (hr : r ∈ Ico (7/20) w) :
    107/10000 ≤ siteDiv (some 0) (size8 f w) r := by
  have a := h.site_floor (r₀ := 7/20) (c := 873/10000) (by norm_num) (by norm_num [chosen])
    (by norm_num [chosen]) hr
  linarith only [a]

/-- The right sign on the whole interval `[7/20,w)`. -/
theorem FirstCrossing.right (h : FirstCrossing f w D) (hr : r ∈ Ico (7/20) w) :
    0 ≤ siteDiv (some 0) (size8 f w) r :=
  (by norm_num : (0:ℝ) ≤ 107/10000).trans (h.near_floor hr)

theorem FirstCrossing.near_mem (h : FirstCrossing f w D) : (7/20 : ℝ) ∈ Ico (7/20) w :=
  ⟨le_rfl,lt_trans (by norm_num) h.numbers.1⟩

theorem FirstCrossing.far_mem (h : FirstCrossing f w D) : (487/1000 : ℝ) ∈ Ico (7/20) w :=
  ⟨by norm_num,h.numbers.1⟩

theorem FirstCrossing.right_inside (_ : FirstCrossing f w D) (hr : r ∈ Ico (7/20) w) :
    r ∈ Ioo 0 w := ⟨lt_of_lt_of_le (by norm_num) hr.1,hr.2⟩

/-- Close to the turn almost nothing is lost. -/
theorem FirstCrossing.far_floor (h : FirstCrossing f w D) :
    975/10000 ≤ siteDiv (some 0) (size8 f w) (487/1000) := by
  have a := h.site_floor (r₀ := 487/1000) (c := 1/2000) (r := 487/1000) (by norm_num)
    (by norm_num [chosen]) (by norm_num [chosen]) ⟨le_rfl,h.numbers.1⟩
  linarith only [a]

/-- The same test is valid left of the root. It then bounds how negative the divisor is. -/
theorem FirstCrossing.low_floor (h : FirstCrossing f w D) :
    -(281/1000) ≤ siteDiv (some 0) (size8 f w) (19/100) := by
  have a := h.site_floor (r₀ := 19/100) (c := 379/1000) (r := 19/100) (by norm_num)
    (by norm_num [chosen]) (by norm_num [chosen])
    ⟨le_rfl,lt_trans (by norm_num) h.numbers.1⟩
  linarith only [a]

end
end Domino.Motif.Eight.Trajectory
