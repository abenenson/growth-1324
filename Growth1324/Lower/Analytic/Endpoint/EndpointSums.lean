module

public import Growth1324.Lower.Analytic.Endpoint.EndpointDerivative

/-! # Endpoint summability with a root cut and a simultaneous marker -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section


variable {T Y : ℝ → ℝ} {w D x : ℝ}

theorem cut_range (a : Forest) : cutCount a ∈ Icc 0 (cutCount a) := by
  exact ⟨zero_le_one.trans (cutCount_one a),le_rfl⟩

theorem cut_start : cutCount nil = 1 := by
  simp [cutCount,splits]

theorem cut_grow (a c : Forest) : cutCount (grow a c) = cutCount a + 1 := by
  have j := cutCount_join a (node c nil)
  rw [cutCount_node,cut_start] at j
  unfold grow
  linarith

theorem Regular.cut_state (h : Regular T Y w) (hx : x ∈ Ioo 0 w) :
    six blueCount cutCount x (T x) = transfer (siteBlock (some 0) (T x) x).Q
      zeroSix (siteBlock (some 0) (T x) x).Z (six blueCount (fun _ ↦ 1) x (T x))
      (six allCount cutCount x (T x)) (six blueCount cutCount x (T x)) := by
  have e : fromList cutCount =
      outer cutCount chosen.blue + outer (fun _ ↦ 1) chosen.blue := by
    funext a c
    simp only [fromList,outer,Pi.add_apply,cut_grow]
    ring
  have a := h.product hx hx.1.le le_rfl (cut_weight cut_range) weight_blue
  have b := h.product hx hx.1.le le_rfl weight_one weight_blue
  have g := a.add b
  rw [← e] at g
  have l := g.finish
  rw [cut_start] at l
  refine l.trans ?_
  rw [h.blue hx hx.1.le le_rfl]
  simp only [transfer,siteBlock,Six.withStart,Six.scale,Six.cat,Six.plus,zeroSix,Six.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

def cutAnchor (t : ℝ) := ∑' p, t ^ size p * reference p * cutCount p.1

theorem Turn.cut_pair (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) :
    let z := tangent w (T w) (Y w) D
    let m := fun x ↦ frozenBlock (some 0) (z x)
    Tracks w (fun x ↦ (six allCount cutCount x (T x)).val)
      (fun x ↦ (m x).rhs x (fullW (z x)) (cutAnchor (T w)) / (m x).divisor x) := by
  let z := tangent w (T w) (Y w) D
  have a : (frozenBlock (some 0) (z w)).Pivots := by
    unfold z
    rw [tangent_center]
    exact o.pivots _
  have n : (frozenBlock (some 0) (z w)).divisor w ≠ 0 := by
    unfold z
    rw [tangent_center]
    exact o.divisor _
  have j := h.block_pair (some 0)
  have k := h.track_six (full_smooth (z := (w,T w,Y w)) h.small h.size_pos.le h.upper h.safe).1
  have b := tracks_flat (h.flat_roots cut_range)
  have v := (j.solve a k (tracks_const 0)).linear j.size
  refine ((v.sub ((j.size.cs h.pos).mul b)).div (j.divisor h.pos a) n).congr ?_
  filter_upwards [h.near,j.pivots a,(j.divisor h.pos a).ne n] with x hx p e
  obtain ⟨u,t,m⟩ := hx
  have r := h.regular.red (cut_weight cut_range) u u.1 le_rfl
  have q := h.regular.total_pair (cut_weight cut_range) u (small_marker le_rfl u.1.le)
  simp only [marker_zero,mul_one] at q
  rw [← q.tsum_eq] at r
  have g := (siteBlock (some 0) (T x) x).residual p r (h.regular.cut_state u)
  rw [← h.regular.local_eq u] at m
  have l := (h.regular.full u u.1 le_rfl (u.2.le.trans h.small) t m).1
  rw [h.regular.local_eq u] at l
  rw [l] at g
  exact ((div_eq_iff e).mpr (g.trans (mul_comm _ _))).symm

theorem Turn.endpoint_cut (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) :
    Summable (fun p ↦ term p w (T w) * cutCount p.1) := by
  apply HasSum.summable
  refine endpoint_sum (f := fun x p ↦ term p x (T x)*cutCount p.1)
    (fun p ↦ mul_nonneg (term_range p h.pos.le le_rfl h.size_pos.le le_rfl).1
      (cut_range p.1).1) ?_ (h.cut_pair o).limit ?_
  · intro p
    exact ((((h.flat.continuousWithinAt.tendsto.pow _).mul_const _).mul
      ((marker_cont p.2.mirror).continuousWithinAt.tendsto))).mul_const _
  filter_upwards [h.near] with x hx
  constructor
  · apply (h.regular.total_pair (cut_weight cut_range) hx.1
      (small_marker hx.1.1.le le_rfl)).congr_fun
    intro p
    unfold term
    ring
  intro p
  have e := term_range p hx.1.1.le hx.1.2.le (h.interior x hx.1).2.2.1.le
    (h.regular.upper h.flat.continuousWithinAt hx.1).le
  exact ⟨mul_nonneg e.1 (cut_range _).1,mul_le_mul_of_nonneg_right e.2 (cut_range _).1⟩

theorem Turn.endpoint_raw (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    {N : Forest → Forest → ℕ} (hn : N ≤ allCount) {G M : Obs}
    (hg : ∀ a, |G a| ≤ cutCount a) (hm : ∀ a, |M a| ≤ chosen.marker w a) :
    Summable (weighed N G M (T w)) := by
  have e := (h.endpoint_cut o).comp_injective
    (show Function.Injective (fun p : Pair ↦ (p.1,p.2.mirror)) from by
      intro p q he
      exact Prod.ext (Prod.mk.inj he).1 (by
        simpa using congrArg Forest.mirror (Prod.mk.inj he).2))
  refine e.of_norm_bounded fun p ↦ ?_
  have a := mul_nonneg (mul_nonneg (pow_nonneg h.size_pos.le (size p))
    (mass_pos p.1.mirror).le) (mass_pos p.2).le
  have m : raw N (T w) p ≤ raw allCount (T w) p :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hn p.1 p.2)) a
  have l : 0 ≤ raw N (T w) p := mul_nonneg a (Nat.cast_nonneg _)
  rw [raw_reflect] at m
  rw [weighed,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg l]
  simp only [Function.comp_apply,term,mirror_mirror]
  rw [show size (p.1,p.2.mirror) = size p by simp [size,Checker.Direct.Cuts.nodes_mirror],
    mul_right_comm _ (chosen.marker w p.2)]
  exact mul_le_mul (mul_le_mul m (hg _) (abs_nonneg _) (l.trans m)) (hm _)
    (abs_nonneg _) (mul_nonneg (l.trans m) (cut_range _).1)

theorem Turn.fixed_total (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    {N : Forest → Forest → ℕ} (hn : N ≤ allCount) {G M : Obs}
    (hg : ∀ a, |G a| ≤ cutCount a) (hm : ∀ a, |M a| ≤ chosen.marker w a) :
    ContinuousWithinAt (fun x ↦ total N G (T x) M) (Iio w) w := by
  have a := (h.endpoint_raw o hn hg hm).norm
  have u (t : ℝ) (ht : t ∈ Icc 0 (T w)) (p : Pair) :
      ‖weighed N G M t p‖ ≤ ‖weighed N G M (T w) p‖ := by
    simp only [weighed,raw,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg ht.1,
      abs_of_pos h.size_pos]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 _) (abs_nonneg _))
        (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)
  have c : ContinuousOn (fun t ↦ total N G t M) (Icc 0 (T w)) := by
    refine (continuousOn_tsum (f := fun p t ↦ weighed N G M t p)
      (fun _ ↦ by unfold weighed raw; fun_prop) a (fun p t ht ↦ u t ht p)).congr ?_
    exact fun t ht ↦ total_of_raw (a.of_norm_bounded (u t ht)).hasSum
  refine (c _ (right_mem_Icc.mpr h.size_pos.le)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨h.flat.continuousWithinAt.tendsto,?_⟩)
  filter_upwards [h.near] with x hx
  exact ⟨(h.interior x hx.1).2.2.1.le,(h.regular.upper h.flat.continuousWithinAt hx.1).le⟩

def LeftSix (w : ℝ) (A : ℝ → Six) :=
  ContinuousWithinAt (fun x ↦ pack (A x)) (Iio w) w
/-- At an off-site turn, all six coordinates are left-continuous at fixed `s ∈ [0,w]` when `N ≤ allCount` and `|G| ≤ cutCount`. -/
theorem Turn.fixed_six (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    {N : Forest → Forest → ℕ} (hn : N ≤ allCount) {G : Obs}
    (hg : ∀ a, |G a| ≤ cutCount a) (s : ℝ) (hs : s ∈ Icc 0 w) :
    LeftSix w (fun x ↦ six N G s (T x)) := by
  have a (r : Forest) := h.fixed_total o hn hg (small_iso h.pos.le r)
  have j := h.fixed_total o hn hg (small_marker hs.1 hs.2)
  have l (r : Forest) := h.fixed_total o hn hg (small_strip hs.1 hs.2 r)
  exact ((a nil).prodMk ((a leaf).prodMk j)).prodMk
    ((l leaf).prodMk ((l twig).prodMk (l two)))

end
end Domino.Motif.Eight
