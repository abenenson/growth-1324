module

public import Growth1324.Lower.Analytic.Kernel.SmoothKernel

/-! # Flatness at a stationary turn of the eight-price equation -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section


/-- Conditions on the scalar branch alone. The endpoint is approached from below. -/
structure Turn (T Y : ℝ → ℝ) (w D : ℝ) : Prop where
  origin : Tendsto (fun s ↦ (s,T s,Y s)) (𝓝[>] 0) (𝓝 startPoint)
  interior : ∀ x ∈ Ioo 0 w, AnalyticAt ℝ T x ∧ AnalyticAt ℝ Y x ∧ 0 < T x ∧ 0 < deriv T x
  stat : ∀ x ∈ Ioo 0 w, critical kernel8 (x,T x,Y x) = (x,0,0)
  pos : 0 < w
  small : w ≤ 1
  upper : T w ≤ 1/5
  safe : safeAt w (T w) (Y w)
  flat : HasDerivWithinAt T 0 (Iio w) w
  slope : HasDerivWithinAt Y D (Iio w) w

variable {T Y : ℝ → ℝ} {w D x : ℝ}
/-- The scalar turn conditions imply regularity, including agreement with the series near zero. -/
theorem Turn.regular (h : Turn T Y w D) : Regular T Y w := by
  refine regular8 h.origin ?_ h.interior
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h.pos)]
    with s hs le
  exact h.stat s ⟨hs,le⟩

theorem Turn.size_pos (h : Turn T Y w D) : 0 < T w := by
  obtain ⟨a,ha⟩ := exists_between h.pos
  exact (h.interior a ha).2.2.1.trans (h.regular.upper h.flat.continuousWithinAt ha)

theorem Turn.lift (h : Turn T Y w D) :
    HasDerivWithinAt (fun s ↦ (s,T s,Y s)) (1,0,D) (Iio w) w := by
  exact (hasDerivAt_id' w).hasDerivWithinAt.prodMk (h.flat.prodMk h.slope)

theorem Turn.near (h : Turn T Y w D) :
    ∀ᶠ s in 𝓝[<] w, s ∈ Ioo 0 w ∧ T s < 1/5 ∧ safeAt s (T s) (Y s) := by
  have f := kernel8_smooth (x := (w,T w,Y w)) h.small h.size_pos.le h.upper h.safe
  filter_upwards [h.lift.continuousWithinAt.tendsto.eventually f.2, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h.pos)] with s a b c
  exact ⟨⟨c,b⟩,(h.regular.upper h.flat.continuousWithinAt ⟨c,b⟩).trans_le h.upper,a⟩

theorem Turn.at_end (h : Turn T Y w D) : critical kernel8 (w,T w,Y w) = (w,0,0) := by
  have k := kernel8_smooth (x := (w,T w,Y w)) h.small h.size_pos.le h.upper h.safe
  have f := (critical_smooth k.1).continuousAt.tendsto.comp h.lift.continuousWithinAt.tendsto
  have g : Tendsto (fun s ↦ (s,0,0) : ℝ → Point) (𝓝[<] w) (𝓝 (w,0,0)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  exact tendsto_nhds_unique f (g.congr' (h.near.mono fun s hs ↦ (h.stat s hs.1).symm))

theorem Regular.local_eq (h : Regular T Y w) (hx : x ∈ Ioo 0 w) :
    localValue x (T x) = Y x := by
  exact (h.physical hx).tsum_eq

theorem Turn.kernel_eq (h : Turn T Y w D) :
    ∀ᶠ s in 𝓝[<] w, kernel8 (s,T s,Y s) = physicalK T Y s := by
  filter_upwards [h.near] with s hs
  obtain ⟨hx,hi,safe⟩ := hs
  rw [← h.regular.local_eq hx] at safe
  have k := h.regular.kernel8_value hx hx.1 le_rfl (hx.2.le.trans h.small) hi safe
  rw [rawK, h.regular.local_eq hx] at k
  exact k

theorem Turn.flat_base (h : Turn T Y w D) :
    HasDerivWithinAt (baseValue ∘ T) 0 (Iio w) w := by
  have k := kernel8_smooth (x := (w,T w,Y w)) h.small h.size_pos.le h.upper h.safe
  have l := (k.1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivWithinAt_of_eq
    w h.lift rfl
  have v : (1,0,D) = ((1,0,0) : Point) + D • ((0,0,1) : Point) := by
    ext <;> simp
  rw [v, map_add, map_smul, smul_eq_mul, mul_comm D] at l
  obtain ⟨a,b⟩ := Prod.mk.inj (Prod.mk.inj h.at_end).2
  exact h.regular.stationary h.pos h.flat h.slope h.kernel_eq l a b
/-- At a turn, every nonnegative root weight bounded by `cutCount` gives a sum with zero left derivative. -/
theorem Turn.flat_roots (h : Turn T Y w D) {M : Obs}
    (hm : ∀ f, M f ∈ Icc 0 (cutCount f)) :
    HasDerivWithinAt (fun s ↦ ∑' p, T s ^ size p * reference p * M p.1)
      0 (Iio w) w := by
  exact h.regular.flat_roots h.pos h.flat h.slope.continuousWithinAt h.flat_base hm

/-- The physical interior site satisfies the scalar residual. -/
theorem Regular.residual (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    {s : ℝ} (hs : 0 < s) (le : s ≤ x) (sm : s ≤ 1) (hi : T x < 1/5)
    (safe : safeAt s (T x) (localValue s (T x))) :
    kernel8 (s,T x,localValue s (T x)) +
      chosen.cs s (T x) * (localValue s (T x) - baseValue (T x)) = 0 := by
  rw [h.kernel8_value hx hs le sm hi safe,rawK]
  have e := (h.red weight_one hx hs le).value
  rw [h.zero_value hx, h.six_site weight_one hx hs.le le, ← local_series] at e
  linear_combination -e

end
end Domino.Motif.Eight
