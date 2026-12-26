module

public import Growth1324.Lower.Markers.States.MonotoneAggregate

/-! # The visible-order clients on top of the bridge

The state sum `stateSum` and its facts `Turn.slice_residual` and
`Turn.stateSum_nonneg` are those of the bridge. The gain of a slice is
`siteRatio`. Before division by `chosen.cs`, the four weights are `1`, `lastCoeff`,
`treeCoeff` and `pairCoeff`, and `readBeta_formula` writes the read
out. -/
@[expose] public section
namespace Domino.Motif.Eight
open Weights Forest Filter Topology Set
noncomputable section

variable {m : Menu} (f : Frozen m) {T Y : ℝ → ℝ} {w D s t l r : ℝ}

/-! ## The four visible coordinates carry the order -/

/-- Order on `val`, `l`, `tree`, `ll` only. The slots `empty` and `single` are free. -/
structure SeenLE (A B : Six) : Prop where
  v : A.val ≤ B.val
  l : A.l ≤ B.l
  tr : A.tree ≤ B.tree
  ll : A.ll ≤ B.ll

theorem SeenLE.refl (A : Six) : SeenLE A A := ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩

theorem SeenLE.trans {A B C : Six} (h : SeenLE A B) (k : SeenLE B C) : SeenLE A C :=
  ⟨h.v.trans k.v,h.l.trans k.l,h.tr.trans k.tr,h.ll.trans k.ll⟩

theorem Turn.readBeta_mono (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) {A B : Six} (e : SeenLE A B) :
    readBeta s (T w) A ≤ readBeta s (T w) B := by
  obtain ⟨a,b,c⟩ := h.visible_positive o hs
  rw [readBeta_formula s (T w) A,readBeta_formula s (T w) B]
  refine div_le_div_of_nonneg_right ?_ (h.site_cs_pos hs).le
  unfold visible
  exact add_le_add (add_le_add (add_le_add e.v (mul_le_mul_of_nonneg_left e.l a.le))
    (mul_le_mul_of_nonneg_left e.tr b.le)) (mul_le_mul_of_nonneg_left e.ll c.le)

/-! ## Bounds from a certified part of the gain

`siteRatio` is the gain. The real bounds below may be rational and need not be exact. -/

/-- Left of the root: `-a` is an UPPER bound of the gain. -/
theorem Turn.betaV_low (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) {a : ℝ} (ha : siteRatio s (T w) ≤ -a) (na : 0 ≤ a) :
    readBeta s (T w) (weightedB₁ f s (T w)) ≤ (1-a)*betaV f (T w) := by
  have e := h.weighted_residual f o hs
  have i := mul_le_mul_of_nonneg_right ha (h.stateSum_nonneg f o (Ioo_subset_Icc_self hs))
  have j := mul_le_mul_of_nonneg_left (h.betaV_le_state f o (Ioo_subset_Icc_self hs)) na
  linear_combination i + j + e

/-- Right of the root: `b` is a LOWER bound of the gain. -/
theorem Turn.betaV_high (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) {b : ℝ} (hb : b ≤ siteRatio s (T w)) (nb : 0 ≤ b) :
    (1+b)*betaV f (T w) ≤ readBeta s (T w) (weightedB₁ f s (T w)) := by
  have e := h.weighted_residual f o hs
  have i := mul_le_mul_of_nonneg_right hb (h.stateSum_nonneg f o (Ioo_subset_Icc_self hs))
  have j := mul_le_mul_of_nonneg_left (h.betaV_le_state f o (Ioo_subset_Icc_self hs)) nb
  linear_combination i + j - e

/-- The client `betaV_box`, over the residual of the bridge. -/
theorem Turn.betaV_box (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hl : l ∈ Ioo 0 w) (hr : r ∈ Ioo 0 w)
    (lo : siteDiv (some 0) (T w) l ≤ 0) (hi : 0 ≤ siteDiv (some 0) (T w) r)
    {B C : Six} (u : SeenLE B (weightedB₁ f l (T w))) (v : SeenLE (weightedB₁ f r (T w)) C) :
    betaV f (T w) ∈ Icc (readBeta l (T w) B) (readBeta r (T w) C) := by
  have ka : siteRatio l (T w) ≤ -0 := by
    rw [neg_zero]
    exact div_nonpos_of_nonpos_of_nonneg lo (h.site_cs_pos hl).le
  have kb : 0 ≤ siteRatio r (T w) := div_nonneg hi (h.site_cs_pos hr).le
  have x := h.betaV_low f o hl ka le_rfl
  have y := h.betaV_high f o hr kb le_rfl
  rw [sub_zero,one_mul] at x
  rw [add_zero,one_mul] at y
  exact ⟨(h.readBeta_mono o hl u).trans x,y.trans (h.readBeta_mono o hr v)⟩

/-- `betaV_box` with the certified part of both gains divided out. -/
theorem Turn.betaV_sharp (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hl : l ∈ Ioo 0 w) (hr : r ∈ Ioo 0 w) {a b : ℝ}
    (ha : siteRatio l (T w) ≤ -a) (na : 0 ≤ a) (a1 : a < 1)
    (hb : b ≤ siteRatio r (T w)) (nb : 0 ≤ b)
    {B C : Six} (u : SeenLE B (weightedB₁ f l (T w))) (v : SeenLE (weightedB₁ f r (T w)) C) :
    betaV f (T w) ∈ Icc (readBeta l (T w) B/(1-a)) (readBeta r (T w) C/(1+b)) := by
  have x := (h.readBeta_mono o hl u).trans (h.betaV_low f o hl ha na)
  have y := (h.betaV_high f o hr hb nb).trans (h.readBeta_mono o hr v)
  exact ⟨(div_le_iff₀ (sub_pos.mpr a1)).mpr (x.trans_eq (mul_comm _ _)),
    (le_div_iff₀ (add_pos_of_pos_of_nonneg one_pos nb)).mpr ((mul_comm _ _).trans_le y)⟩

/-! ## Two slices together -/

/-- Any nonnegative mix `c` (at `l`) and `d` (at `r`) with `c*a ≤ d*b` bounds the total from
above. Here `-a` is a LOWER bound of the left gain and `b` a lower bound of the right one.
The right gain is nonnegative. Use `c = 0, d = 1` for `betaV_high` or `c = b, d = a` with `0 ≤ a` for the secant. -/
theorem Turn.betaV_mix (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hl : l ∈ Ioo 0 w) (hr : r ∈ Ioo 0 w) (le : l ≤ r) {a b c d : ℝ}
    (ha : -a ≤ siteRatio l (T w)) (hb : b ≤ siteRatio r (T w)) (nb : 0 ≤ b)
    (nc : 0 ≤ c) (nd : 0 ≤ d) (bal : c*a ≤ d*b) :
    (c*(1-a)+d*(1+b))*betaV f (T w) ≤
      c*readBeta l (T w) (weightedB₁ f l (T w)) +
        d*readBeta r (T w) (weightedB₁ f r (T w)) := by
  have el := h.weighted_residual f o hl
  have er := h.weighted_residual f o hr
  have nl := h.stateSum_nonneg f o (Ioo_subset_Icc_self hl)
  have mo := h.stateSum_mono f o hl.1.le le hr.2.le
  have i := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha nl) nc
  have j := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (nl.trans mo)) nd
  have k := mul_le_mul_of_nonneg_left mo (mul_nonneg nd nb)
  have q := mul_le_mul_of_nonneg_left (h.betaV_le_state f o (Ioo_subset_Icc_self hl))
    (sub_nonneg.mpr bal)
  linear_combination i + j + k + q - c*el - d*er

/-- Secant bound with rational gains. No exact gain and no zero of the divisor is needed. -/
theorem Turn.betaV_secant (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hl : l ∈ Ioo 0 w) (hr : r ∈ Ioo 0 w) (le : l ≤ r) {a b : ℝ}
    (ha : -a ≤ siteRatio l (T w)) (na : 0 ≤ a) (hb : b ≤ siteRatio r (T w)) (nb : 0 ≤ b) :
    (a+b)*betaV f (T w) ≤ b*readBeta l (T w) (weightedB₁ f l (T w)) +
      a*readBeta r (T w) (weightedB₁ f r (T w)) := by
  have e := h.betaV_mix f o hl hr le ha hb nb nb na (mul_comm b a).le
  linear_combination e

/-- With the exact gains the whole secant excess is one product. It vanishes when either
gain does, or when the state sum is the same at both slices. -/
theorem Turn.secant_excess (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hl : l ∈ Ioo 0 w) (hr : r ∈ Ioo 0 w) :
    siteRatio r (T w)*readBeta l (T w) (weightedB₁ f l (T w)) -
        siteRatio l (T w)*readBeta r (T w) (weightedB₁ f r (T w)) -
        (siteRatio r (T w)-siteRatio l (T w))*betaV f (T w) =
      -siteRatio l (T w)*siteRatio r (T w)*(stateSum f r (T w)-stateSum f l (T w)) := by
  linear_combination siteRatio r (T w)*h.weighted_residual f o hl -
    siteRatio l (T w)*h.weighted_residual f o hr

/-- Secant bound from one-sided source vectors. Both are UPPER vectors. -/
theorem Turn.betaV_secant_seen (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hl : l ∈ Ioo 0 w) (hr : r ∈ Ioo 0 w) (le : l ≤ r) {a b : ℝ}
    (ha : -a ≤ siteRatio l (T w)) (na : 0 ≤ a) (hb : b ≤ siteRatio r (T w)) (nb : 0 ≤ b)
    {B C : Six} (u : SeenLE (weightedB₁ f l (T w)) B) (v : SeenLE (weightedB₁ f r (T w)) C) :
    (a+b)*betaV f (T w) ≤ b*readBeta l (T w) B + a*readBeta r (T w) C :=
  (h.betaV_secant f o hl hr le ha na hb nb).trans
    (add_le_add (mul_le_mul_of_nonneg_left (h.readBeta_mono o hl u) nb)
      (mul_le_mul_of_nonneg_left (h.readBeta_mono o hr v) na))

/-! ## Source error, kept apart from the off-root term -/

/-- The bridge's `sourceError` is the change of the read, and nothing else. -/
theorem Turn.source_gap (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (B : Six) :
    readBeta s (T w) B - readBeta s (T w) (weightedB₁ f s (T w)) = sourceError f s (T w) B := by
  linear_combination h.two_errors f o hs B - h.weighted_residual f o hs

/-- Both budgets stay visible in the conclusion. -/
theorem Turn.betaV_secant_sources (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hl : l ∈ Ioo 0 w) (hr : r ∈ Ioo 0 w) (le : l ≤ r) {a b : ℝ}
    (ha : -a ≤ siteRatio l (T w)) (na : 0 ≤ a) (hb : b ≤ siteRatio r (T w)) (nb : 0 ≤ b)
    {B C : Six} {ε η : ℝ} (x : |sourceError f l (T w) B| ≤ ε)
    (y : |sourceError f r (T w) C| ≤ η) :
    (a+b)*betaV f (T w) ≤ b*(readBeta l (T w) B+ε) + a*(readBeta r (T w) C+η) := by
  have p : readBeta l (T w) (weightedB₁ f l (T w)) ≤ readBeta l (T w) B+ε := by
    linarith only [h.source_gap f o hl B,(abs_le.mp x).1]
  have q : readBeta r (T w) (weightedB₁ f r (T w)) ≤ readBeta r (T w) C+η := by
    linarith only [h.source_gap f o hr C,(abs_le.mp y).1]
  exact (h.betaV_secant f o hl hr le ha na hb nb).trans
    (add_le_add (mul_le_mul_of_nonneg_left p nb) (mul_le_mul_of_nonneg_left q na))

/-! ## The kernel responses that a cell evaluator needs -/

/-- `lastCoeff` as two successive divisions, the form that directed cells evaluate. -/
theorem lastCoeff_nested (s t : ℝ) : lastCoeff s t =
    (chosen.dl s t + (t*(siteQ t s).empty*(chosen.y*chosen.dt s t+chosen.dll s t) +
      (siteQ t s).single*chosen.dll s t)/readDen s t)/readDen s t := by
  unfold lastCoeff
  ring

theorem Turn.blue_start (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (s : ℝ) :
    (siteQ (T w) s).empty = T w*(fullQ (w,T w,Y w)).empty := by
  have a := h.blue_empty o s
  have b := one_sub_tE w (Y w) h.size_pos h.upper
  change T w*(six blueCount chosen.blue s (T w)).empty = _
  linarith only [a,b]

theorem Turn.blue_single (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (s : ℝ) :
    (siteQ (T w) s).single = T w*(fullQ (w,T w,Y w)).single := by
  have e := (h.fixed_total o blue_sub blue_abs_cut (small_iso h.pos.le leaf)).tendsto
  have g := h.full_pair.2.single.limit
  have eq : (six blueCount chosen.blue s (T w)).single =
      (fullQ (tangent w (T w) (Y w) D w)).single := tendsto_nhds_unique e g
  rw [tangent_center] at eq
  exact congrArg (T w * ·) eq

end
end Domino.Motif.Eight
