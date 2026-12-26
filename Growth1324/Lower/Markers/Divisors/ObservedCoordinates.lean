module

public import Growth1324.Lower.Markers.Divisors.InteriorResidual

/-! # The four coordinates observed by the promoted zero-offset solve -/
@[expose] public section
namespace Domino.Motif.Eight
open Weights Set
noncomputable section

def readDen (s t : ℝ) := 1 - (siteQ t s).empty

def lastCoeff (s t : ℝ) :=
  chosen.dl s t / readDen s t +
    (t * (siteQ t s).empty * (chosen.y * chosen.dt s t + chosen.dll s t) +
      (siteQ t s).single * chosen.dll s t) / readDen s t ^ 2

def treeCoeff (s t : ℝ) := chosen.dt s t / readDen s t
def pairCoeff (s t : ℝ) := chosen.dll s t / readDen s t

def visible (s t : ℝ) (B : Six) :=
  B.val + lastCoeff s t * B.l + treeCoeff s t * B.tree + pairCoeff s t * B.ll

/-- No cancellation by the block denominator. This also works at a zero pivot. -/
theorem readBeta_formula (s t : ℝ) (B : Six) :
    readBeta s t B = visible s t B / chosen.cs s t := by
  unfold readBeta
  congr 1
  simp only [J,Block.solve,Block.valPart,Block.valDen,Block.lastPart,Block.treePart,
    Block.twoPart,Block.den,Block.coeff,siteBlock,feedbackBlock,zeroSix,zero_mul,mul_zero,
    sub_zero,add_zero,visible,lastCoeff,treeCoeff,pairCoeff,readDen,siteQ,
    div_eq_mul_inv,← inv_pow]
  ring

variable {s t : ℝ}

theorem readMap_ker_iff (hc : chosen.cs s t ≠ 0) (B : Packed) :
    B ∈ LinearMap.ker (readMap s t) ↔ visible s t (unpack B) = 0 := by
  rw [LinearMap.mem_ker,readMap_apply,readBeta_formula,div_eq_zero_iff]
  simp only [hc,or_false]

theorem readMap_onto (hc : chosen.cs s t ≠ 0) : Function.Surjective (readMap s t) := by
  intro y
  refine ⟨((0,0,y * chosen.cs s t),(0,0,0)),?_⟩
  rw [readMap_apply,readBeta_formula]
  simp only [visible,unpack,mul_zero,add_zero,mul_div_cancel_right₀ _ hc]

theorem readMap_nullity (hc : chosen.cs s t ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (readMap s t)) = 5 := by
  have e := (readMap s t).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (readMap_onto hc),finrank_top] at e
  have dim : Module.finrank ℝ Packed = 6 := by
    simp only [Packed,Point,Module.finrank_prod,Module.finrank_self]
  rw [dim,Module.finrank_self] at e
  exact Nat.add_left_cancel (show 1 + Module.finrank ℝ (LinearMap.ker (readMap s t)) = 1 + 5 from e)

theorem readMap_degenerate (hc : chosen.cs s t = 0) :
    readMap s t = 0 ∧ Module.finrank ℝ (LinearMap.ker (readMap s t)) = 6 := by
  have e : readMap s t = 0 := by simp [readMap,hc]
  refine ⟨e,?_⟩
  rw [e,LinearMap.ker_zero,finrank_top]
  simp only [Packed,Point,Module.finrank_prod,Module.finrank_self]

theorem Turn.visible_positive {T Y : ℝ → ℝ} {w D : ℝ} (h : Turn T Y w D)
    (o : OffSite w (T w) (Y w)) (hs : s ∈ Ioo 0 w) :
    0 < lastCoeff s (T w) ∧ 0 < treeCoeff s (T w) ∧ 0 < pairCoeff s (T w) := by
  have p := (h.site_forms o (hs.2.le.trans h.small) (some 0)).2.2.2
  have hd : 0 < readDen s (T w) := by
    simpa only [Block.den,siteBlock,feedbackBlock,zeroSix,zero_mul,sub_zero,readDen,siteQ] using p
  obtain ⟨l,a,b⟩ := J_coeffs_pos h.size_pos hs.1.le
  have q := (h.siteQ_pos o hs).1
  have hy : 0 < chosen.y := by norm_num [y,chosen]
  exact ⟨add_pos_of_pos_of_nonneg (div_pos l hd)
    (div_nonneg (add_nonneg (mul_nonneg (mul_nonneg h.size_pos.le q.e)
      (add_pos (mul_pos hy a) b).le) (mul_nonneg q.j b.le)) (sq_nonneg _)),
    div_pos a hd,div_pos b hd⟩

/-- Coordinate error budget for arbitrary signed sources. -/
def visibleBudget (s t : ℝ) (E : Six) :=
  (E.val + |lastCoeff s t| * E.l + |treeCoeff s t| * E.tree +
    |pairCoeff s t| * E.ll) / |chosen.cs s t|

structure VisibleBox (B C E : Six) : Prop where
  v : |B.val - C.val| ≤ E.val
  l : |B.l - C.l| ≤ E.l
  tree : |B.tree - C.tree| ≤ E.tree
  pair : |B.ll - C.ll| ≤ E.ll

theorem VisibleBox.bound {B C E : Six} (h : VisibleBox B C E) (s t : ℝ) :
    |readMap s t (pack B - pack C)| ≤ visibleBudget s t E := by
  rw [readMap_apply,readBeta_formula,abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  change |B.val - C.val + lastCoeff s t * (B.l - C.l) + treeCoeff s t * (B.tree - C.tree) +
    pairCoeff s t * (B.ll - C.ll)| ≤ _
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h.v ?_)) ?_)) ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h.l (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h.tree (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h.pair (abs_nonneg _)

end
end Domino.Motif.Eight
