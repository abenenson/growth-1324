module

public import Growth1324.Lower.Analytic.Kernel.FlatTurn

/-! # Flatness of the actual sum at simple interior sites -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section


variable {T Y S : ℝ → ℝ} {w D : ℝ}

/-- A triangular scalar solve lifts flat input data to a flat dependent variable. -/
theorem flat_implicit {F : Point → ℝ} {X : ℝ → Point}
    (cx : ContinuousWithinAt X (Iio w) w)
    (sf : ContDiffAt ℝ 1 F (X w)) (nz : partialA F (X w) ≠ 0)
    (flat : HasDerivWithinAt (fun r ↦ ((X r).1,(X r).2.1,F (X r)))
      (0 : Point) (Iio w) w) :
    HasDerivWithinAt X 0 (Iio w) w := by
  let g (p : Point) := (p.1,p.2.1,F p)
  have h : ContDiffAt ℝ 1 g (X w) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk sf)
  let L := fderiv ℝ g (X w)
  have val (a : Point) : L a = (a.1,a.2.1,fderiv ℝ F (X w) a) := by
    have d := (hasFDerivAt_fst (𝕜 := ℝ) (p := X w)).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := X w)).fst.prodMk
        (sf.differentiableAt one_ne_zero).hasFDerivAt)
    exact congrArg (fun l : Point →L[ℝ] Point ↦ l a) d.fderiv
  have i : Function.Injective L := by
    intro a b e
    have p := (map_sub L a b).trans (sub_eq_zero.mpr e)
    rw [val] at p
    obtain ⟨u,v⟩ := Prod.mk.inj p
    obtain ⟨r,k⟩ := Prod.mk.inj v
    have l : a-b = (a-b).2.2 • ((0,0,1) : Point) := by
      apply Prod.ext
      · simpa using u
      apply Prod.ext
      · simpa using r
      simp
    have n : (a-b).2.2 = 0 := by
      have q := congrArg (fderiv ℝ F (X w)) l
      rw [k,map_smul,smul_eq_mul] at q
      exact (mul_eq_zero.mp q.symm).resolve_right nz
    exact sub_eq_zero.mp (l.trans (by rw [n, zero_smul]))
  have j := LinearMap.surjective_of_injective (f := L.toLinearMap) i
  let E := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr i)
    (LinearMap.range_eq_top.mpr j)
  have d : HasStrictFDerivAt g (E : Point →L[ℝ] Point) (X w) :=
    h.hasStrictFDerivAt_fderiv one_ne_zero
  have f := d.to_localInverse.hasFDerivAt.comp_hasDerivWithinAt_of_eq w flat rfl
  rw [map_zero] at f
  exact f.congr_of_eventuallyEq
    ((cx.tendsto.eventually d.eventually_left_inverse).mono fun _ e ↦ e.symm)
    d.localInverse_apply_image.symm

/-- Dominate the varying interior marker by the endpoint physical series. -/
theorem Turn.site_limit (h : Turn T Y w D) (cs : ContinuousWithinAt S (Iio w) w)
    (hs : S w ∈ Ioo 0 w) :
    ContinuousWithinAt (fun r ↦ localValue (S r) (T r)) (Iio w) w := by
  let U := Icc (0,0) (w,T w)
  have u : (S w,T w) ∈ U := ⟨⟨hs.1.le,h.size_pos.le⟩,hs.2.le,le_rfl⟩
  have c : ContinuousOn (fun z : ℝ × ℝ ↦ localValue z.1 z.2) U := by
    have t := h.regular.endpoint h.pos h.flat.continuousWithinAt h.slope.continuousWithinAt
    refine continuousOn_tsum (f := fun p (z : ℝ × ℝ) ↦ term p z.1 z.2) ?_
      (HasSum.summable t) ?_
    · intro p
      exact (((continuous_snd.pow _).mul continuous_const).mul
        ((marker_cont _).comp continuous_fst)).continuousOn
    intro p z hz
    obtain ⟨a,b⟩ := term_range p hz.1.1 hz.2.1 hz.1.2 hz.2.2
    rwa [Real.norm_eq_abs, abs_of_nonneg a]
  refine (c _ u).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨cs.tendsto.prodMk_nhds
    h.flat.continuousWithinAt.tendsto,?_⟩)
  filter_upwards [h.near,cs.tendsto.eventually (Ioo_mem_nhds hs.1 hs.2)] with r hr sr
  exact ⟨⟨sr.1.le,(h.interior r hr.1).2.2.1.le⟩,
    sr.2.le,(h.regular.upper h.flat.continuousWithinAt hr.1).le⟩

def siteMap (x : Point) :=
  kernel8 x + chosen.cs x.1 x.2.1 * x.2.2

def sitePoint (S T : ℝ → ℝ) (x : ℝ) : Point := (S x,T x,localValue (S x) (T x))

theorem Turn.site_eq (h : Turn T Y w D) (cs : ContinuousWithinAt S (Iio w) w)
    (hs : S w ∈ Ioo 0 w) (safe : safeAt (S w) (T w) (localValue (S w) (T w))) :
    ∀ᶠ r in 𝓝[<] w, siteMap (sitePoint S T r) = chosen.cs (S r) (T r) * baseValue (T r) := by
  have c := cs.prodMk (h.flat.continuousWithinAt.prodMk (h.site_limit cs hs))
  have k := kernel8_smooth (x := sitePoint S T w) (hs.2.le.trans h.small)
    h.size_pos.le h.upper safe
  have lt := cs.tendsto.eventually_lt (tendsto_id.mono_left nhdsWithin_le_nhds) hs.2
  filter_upwards [c.tendsto.eventually k.2, h.near,lt,
    cs.tendsto.eventually (lt_mem_nhds hs.1)] with r a b l p
  have g := h.regular.residual b.1 p l.le (l.le.trans (b.1.2.le.trans h.small)) b.2.1 a
  dsimp only [siteMap,sitePoint]
  linear_combination g

theorem site_smooth {x : Point} (pos : 0 < x.1) (sm : x.1 ≤ 1)
    (lo : 0 ≤ x.2.1) (hi : x.2.1 ≤ 1/5) (safe : safeAt x.1 x.2.1 x.2.2) :
    ContDiffAt ℝ 1 siteMap x := by
  have k := (kernel8_smooth sm lo hi safe).1
  refine (k.of_le (by norm_num)).add ?_
  have n := pos.ne'
  unfold cs
  fun_prop

/-- Fixed markers are allowed, as are moving sites of zero left velocity.
Simplicity is required only in the value coordinate at the limit. -/
theorem Turn.flat_site (h : Turn T Y w D) (ds : HasDerivWithinAt S 0 (Iio w) w)
    (hs : S w ∈ Ioo 0 w) (safe : safeAt (S w) (T w) (localValue (S w) (T w)))
    (nz : partialA siteMap (sitePoint S T w) ≠ 0) :
    HasDerivWithinAt (fun r ↦ localValue (S r) (T r)) 0 (Iio w) w := by
  have c : ContinuousWithinAt (sitePoint S T) (Iio w) w :=
    ds.continuousWithinAt.prodMk (h.flat.continuousWithinAt.prodMk
      (h.site_limit ds.continuousWithinAt hs))
  have k := site_smooth (x := sitePoint S T w) hs.1 (hs.2.le.trans h.small)
    h.size_pos.le h.upper safe
  have m : HasDerivWithinAt (fun r ↦ chosen.cs (S r) (T r) * baseValue (T r)) 0
      (Iio w) w := by
    simpa only [cs,Function.comp_def,one_div,neg_zero,zero_div,zero_mul,mul_zero,zero_add,
      add_zero] using!
      (((h.flat.const_mul chosen.x).mul ((ds.inv hs.1.ne').const_add 1)).mul h.flat_base)
  have e := h.site_eq ds.continuousWithinAt hs safe
  have l := tendsto_nhds_unique (k.continuousAt.tendsto.comp c.tendsto)
    (m.continuousWithinAt.tendsto.congr' (e.mono fun _ g ↦ g.symm))
  have d := m.congr_of_eventuallyEq e l
  have f := flat_implicit c k nz (ds.prodMk (h.flat.prodMk d))
  exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt w
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt w f)

theorem Turn.flat_small_root (h : Turn T Y w D) :
    HasDerivWithinAt (fun r ↦ p (T r)) 0 (Iio w) w := by
  have j : ContDiffAt ℝ 3 p (T w) :=
    (contDiffAt_id.mul contDiffAt_const).mul (root_smooth contDiffAt_id h.size_pos.le h.upper)
  have k := (j.differentiableAt (by norm_num)).hasDerivAt.comp_hasDerivWithinAt w h.flat
  rw [mul_zero] at k
  exact k

/-- A flat simple site with parameter pair (size, unmarked sum).
The equation need only hold strictly before the endpoint. -/
theorem Turn.flat_zero (h : Turn T Y w D) (c : ContinuousWithinAt S (Iio w) w)
    {F : Point → ℝ} (smooth : ContDiffAt ℝ 1 F (T w,baseValue (T w),S w))
    (simple : partialA F (T w,baseValue (T w),S w) ≠ 0)
    (eq : ∀ᶠ r in 𝓝[<] w, F (T r,baseValue (T r),S r) = 0) :
    HasDerivWithinAt S 0 (Iio w) w := by
  have v := h.flat.continuousWithinAt.prodMk (h.flat_base.continuousWithinAt.prodMk c)
  have e := tendsto_nhds_unique (smooth.continuousAt.tendsto.comp v.tendsto)
    (tendsto_const_nhds.congr' (eq.mono fun _ a ↦ a.symm))
  have a := (hasDerivAt_const w (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq eq e
  have b := flat_implicit v smooth simple (h.flat.prodMk (h.flat_base.prodMk a))
  exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt w
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt w b)

end
end Domino.Motif.Eight
