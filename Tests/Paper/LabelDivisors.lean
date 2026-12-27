import Growth1324.Lower.Analytic.Turn.Station.Comparisons
import Growth1324.Lower.Markers.Divisors.ClosedForms
import Tests.Paper.EmptyForest

/-! # The divisors for the labels

Appendix E.1. To solve (57) one divides by the coefficients and determinants of (53), with other values of 𝖾. They
are positive for 0 ≤ s ≤ 1/2 and 0 ≤ t ≤ 9/50. -/

namespace PaperLower.LabelDivisors
open Domino Domino.Motif Domino.Checker.Direct.Cuts Finset PaperLower.EmptyForest
noncomputable section

/-- 𝗐, the coordinate of W^ϖ at 𝟏_{U=∅}, Appendix D.2. For U = ∅ no interleaving ends with a vertex of U, so this is
the sum A_𝐗(𝟏_{U=∅}) with 𝐗 = ϖ*. -/
def wEmpty (t : ℝ) : ℝ := A t (fun T ↦ ϖ T.mirror) (indicator .nil)

/-- The determinant (53) of a system with two unknowns. Here Z_∅ is the first coordinate of Z. -/
def det (s t e : ℝ) : ℝ :=
  (1 - t*wEmpty t)*(1 - t*priceX*e) - t^2*e*(priceX*wEmpty t + (vecZ s t).empty)

/-- The second form of (53). -/
theorem det_eq (s t e : ℝ) : det s t e = 1 - t*wEmpty t - t*e*(priceX + t*(vecZ s t).empty) := by
  rw [det]
  ring

/-! ### The number 𝗐 -/

/-- The pairs (T,∅). -/
def alone (T : Forest) : Forest × Forest := (T,.nil)

theorem alone_inj : Function.Injective alone := fun _ _ h ↦ congrArg Prod.fst h

/-- The weight of a tree whose child forest is F, without the factor t for the root. -/
def treeWeight (t : ℝ) (F : Forest) : ℝ := t^nodes F * σ F * ϖ F

theorem alone_term (t : ℝ) (T : Forest) :
    pairTerm t (fun T ↦ ϖ T.mirror) (indicator .nil) (alone T) = treeWeight t T.mirror := by
  have one : shuffles (T,Forest.nil.mirror) = 1 := by
    have e := Eight.allCount_eq T .nil
    rw [Eight.all_empty,Nat.cast_one] at e
    exact e.symm
  change t^(nodes T + 0) * (shuffles (T,Forest.nil.mirror) * σ T.mirror * σ .nil) * ϖ T.mirror *
    indicator .nil .nil = _
  rw [one,σ_nil,indicator,ite_eq_left rfl,Nat.add_zero,treeWeight,nodes_mirror]
  ring

/-- The mirror image, as a permutation of the plane forests. -/
def flip : Forest ≃ Forest := ⟨Forest.mirror,Forest.mirror,Forest.mirror_mirror,Forest.mirror_mirror⟩

theorem hasSum_alone {t a : ℝ} :
    HasSum (pairTerm t (fun T ↦ ϖ T.mirror) (indicator .nil)) a ↔ HasSum (treeWeight t) a := by
  have zero (p : Forest × Forest) (h : p ∉ Set.range alone) :
      pairTerm t (fun T ↦ ϖ T.mirror) (indicator .nil) p = 0 := by
    have ne : p.2 ≠ .nil := fun e ↦ h ⟨p.1,Prod.ext rfl e.symm⟩
    rw [pairTerm,indicator,ite_eq_right ne,mul_zero]
  have e : pairTerm t (fun T ↦ ϖ T.mirror) (indicator .nil) ∘ alone = treeWeight t ∘ flip :=
    funext (alone_term t)
  rw [← alone_inj.hasSum_iff zero,e]
  exact flip.hasSum_iff

theorem ϖ_range (F : Forest) : 0 < ϖ F ∧ ϖ F ≤ 1 := by
  rw [ϖ_eq]
  exact ⟨Eight.positive F,(Eight.price_range F).2⟩

theorem forest_nonneg {t : ℝ} (ht : 0 ≤ t) (F : Forest) : 0 ≤ t^nodes F * σ F :=
  mul_nonneg (pow_nonneg ht _) (σ_pos F).le

/-- The sum of t^|F| σ(F) over all forests. -/
theorem forest_summable {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/5) :
    Summable (fun F ↦ t^nodes F * σ F) := by
  refine (Eight.pure_forest le_rfl zero_le_one ht ht').congr fun F ↦ ?_
  rw [Eight.oneSide,Eight.chosen.marker_zero,mul_one,σ_eq]

theorem tree_summable {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/5) : Summable (treeWeight t) :=
  Summable.of_nonneg_of_le (fun F ↦ mul_nonneg (forest_nonneg ht F) (ϖ_range F).1.le)
    (fun F ↦ mul_le_of_le_one_right (forest_nonneg ht F) (ϖ_range F).2) (forest_summable ht ht')

/-- The series for 𝗐 converges for 0 ≤ t ≤ 1/5. -/
theorem wEmpty_hasSum {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/5) :
    HasSum (pairTerm t (fun T ↦ ϖ T.mirror) (indicator .nil)) (wEmpty t) :=
  (hasSum_alone.mpr (tree_summable ht ht').hasSum).summable.hasSum

/-- The forest with the first tree •c and the remaining forest F. -/
def graft (q : Forest × Forest) : Forest := .node q.1 q.2

theorem graft_inj : Function.Injective graft := fun _ _ h ↦
  Prod.ext (Forest.node.inj h).1 (Forest.node.inj h).2

/-- The part of a sum over the nonempty forests. -/
def tail (f : Forest → ℝ) (F : Forest) : ℝ := if F = .nil then 0 else f F

theorem tail_graft (f : Forest → ℝ) (q : Forest × Forest) : tail f (graft q) = f (graft q) := by
  have ne : graft q ≠ .nil := by simp [graft]
  exact ite_eq_right ne

theorem tail_zero (f : Forest → ℝ) {F : Forest} (h : F ∉ Set.range graft) : tail f F = 0 := by
  cases F with
  | nil => exact ite_eq_left rfl
  | node c F => exact (h ⟨(c,F),rfl⟩).elim

theorem add_tail (f : Forest → ℝ) (F : Forest) : f F = (if F = .nil then f .nil else 0) + tail f F := by
  unfold tail
  split_ifs with e
  · rw [e,add_zero]
  · rw [zero_add]

/-- A sum over all forests is the term of ∅ and the sum over the first tree and the remaining forest. -/
theorem hasSum_graft {f : Forest → ℝ} {b : ℝ} (h : HasSum (fun q ↦ f (graft q)) b) :
    HasSum f (f .nil + b) := by
  have t : HasSum (tail f) b :=
    (graft_inj.hasSum_iff fun _ hF ↦ tail_zero f hF).mp (h.congr_fun (tail_graft f))
  exact ((hasSum_ite_eq Forest.nil (f .nil)).add t).congr_fun (add_tail f)

/-- t^|F| σ(F), the term of A_∅(1). -/
def forestWeight (t : ℝ) (F : Forest) : ℝ := t^nodes F * σ F

theorem weight_nil (t : ℝ) : forestWeight t .nil = 1 := by
  rw [forestWeight,show nodes Forest.nil = 0 from rfl,pow_zero,σ_nil,mul_one]

theorem weight_graft (t : ℝ) (q : Forest × Forest) :
    forestWeight t (graft q) = t*(treeWeight t q.1 * forestWeight t q.2) := by
  rw [graft,forestWeight,forestWeight,treeWeight,nodes,σ_node]
  ring

/-- The first tree contributes the factor t𝗐, so A_∅(1) = 1 + t𝗐 A_∅(1). -/
theorem first_tree {t a : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/5) (h : HasSum (forestWeight t) a) :
    a = 1 + t*(wEmpty t*a) := by
  have g : HasSum (treeWeight t) (wEmpty t) := hasSum_alone.mp (wEmpty_hasSum ht ht')
  have both : Summable fun q : Forest × Forest ↦ treeWeight t q.1 * forestWeight t q.2 :=
    g.summable.mul_of_nonneg h.summable
      (fun F ↦ mul_nonneg (forest_nonneg ht F) (ϖ_range F).1.le) (forest_nonneg ht)
  have e := h.unique (hasSum_graft (((g.mul h both).mul_left t).congr_fun (weight_graft t)))
  rwa [weight_nil] at e

/-- 1 - t𝗐 = 1/A_∅(1). -/
theorem one_sub_wEmpty {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/5) :
    1 - t*wEmpty t = (1 + Eight.p t)/Eight.v t := by
  have hv := (Eight.v_bounds ht.le ht').1
  have hp := (Eight.p_bounds ht ht').1
  have h := closed_sum (s := 0) ⟨le_rfl,zero_le_one⟩ ht ht'
  rw [mₛ_zero,mul_zero,sub_zero,div_one] at h
  have e := first_tree ht.le ht' (h.congr_fun fun F ↦ (mul_one (forestWeight t F)).symm)
  have q : Eight.u t * (1 + Eight.p t) = Eight.v t := div_mul_cancel₀ _ (by linarith)
  rw [eq_div_iff hv.ne',← q]
  linear_combination (1 + Eight.p t)*e

/-! ### The blocks of the library -/

/-- The number 𝖾 for ε = 1, which is `none` in the library, and for ε = 0. -/
def feedback (ε : Option ℕ) (e : ℝ) : ℝ :=
  match ε with
  | none => e
  | some _ => 0

theorem total_eq {t : ℝ} (s a : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/5) :
    1 - t*(Eight.fullQ (s,t,a)).empty = 1 - t*wEmpty t := by
  rcases ht.eq_or_lt with e | h
  · rw [← e,zero_mul,zero_mul]
  · exact (Eight.one_sub_tE s a h ht').trans (one_sub_wEmpty h ht').symm

theorem marked_eq {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ t) (ht' : t ≤ 1/5) :
    t*Eight.pureValue s t = t*A t (indicator .nil) (mₛ s) := by
  rcases ht.eq_or_lt with e | h
  · rw [← e,zero_mul,zero_mul]
  · rw [A_beside,(closed_sum hs h ht').tsum_eq]
    rfl

/-- The three numbers by which the library divides are the determinant for the coordinate 𝟏_{U=∅}, the coefficient
1 - t𝗑𝖾 and the determinant for the coordinate m_s. -/
theorem block_eq {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ t) (ht' : t ≤ 1/5) (a : ℝ) (ε : Option ℕ) :
    let m := Eight.frozenBlock ε (s,t,a)
    m.den m.R.empty = det s t (feedback ε 1) ∧
      m.valDen = 1 - t*priceX*feedback ε (A t (indicator .nil) (mₛ s)) ∧
      m.den m.R.val = det s t (feedback ε (A t (indicator .nil) (mₛ s))) := by
  have q := total_eq s a ht ht'
  have v := marked_eq hs ht ht'
  cases ε with
  | none =>
    simp only [Eight.Block.den,Eight.Block.valDen,Eight.frozenBlock,Eight.feedbackBlock,Eight.Six.scale,
      Eight.pureSix,Eight.restore,Eight.unitSix,feedback,det_eq,vecZ_eq,priceX_eq]
    refine ⟨?_,?_,?_⟩
    · linear_combination q
    · linear_combination -Eight.chosen.x*v
    · linear_combination q - (Eight.chosen.x + t*(Eight.lastSix s t).empty)*v
  | some n =>
    simp only [Eight.Block.den,Eight.Block.valDen,Eight.frozenBlock,Eight.feedbackBlock,Eight.Six.scale,
      Eight.zeroSix,feedback,det_eq]
    refine ⟨?_,?_,?_⟩
    · linear_combination q
    · ring
    · linear_combination q

/-- All divisors of the library are positive for 0 ≤ s ≤ 1 and 0 ≤ t ≤ 1/5. -/
theorem block_positive {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ t) (ht' : t ≤ 1/5) (a : ℝ)
    (ε : Option ℕ) : (Eight.frozenBlock ε (s,t,a)).Positive := by
  rcases ht.eq_or_lt with e | h
  · obtain ⟨b,c,d⟩ := block_eq hs ht ht' a ε
    refine ⟨lt_of_lt_of_eq ?_ b.symm,lt_of_lt_of_eq ?_ c.symm,lt_of_lt_of_eq ?_ d.symm⟩
    · rw [det_eq,← e]
      norm_num
    · rw [← e]
      norm_num
    · rw [det_eq,← e]
      norm_num
  · exact (Eight.frozen_forms h ht' hs.2 a ε).2

end
end PaperLower.LabelDivisors

namespace PaperLower
open PaperLower.EmptyForest PaperLower.LabelDivisors Tests.Paper.ForestSums
open Domino Domino.Checker.Direct.Cuts

/-- The bound for A_∅(m_s) in Appendix E.1. For 0 ≤ s ≤ 1/2 and 0 ≤ t ≤ 9/50 the generating function χ(t) of the plane
forests and the series A_∅(m_s) converge, and A_∅(m_s) ≤ (1 - 1.5 tχ(t))⁻¹ < 1.61. -/
theorem empty_bound {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) (1/2)) (ht : t ∈ Set.Icc (0:ℝ) (9/50)) :
    Summable (fun F : Forest ↦ t^nodes F) ∧
      Summable (pairTerm t (indicator .nil) (mₛ s)) ∧
      A t (indicator .nil) (mₛ s) ≤ (1 - 1.5*t*forestGF t)⁻¹ ∧
      (1 - 1.5*t*forestGF t)⁻¹ < 1.61 := by
  obtain ⟨sm,lt⟩ := forestGF_bound ⟨ht.1,ht.2.trans (by norm_num)⟩
  have pos : 0 ≤ forestGF t := tsum_nonneg fun F ↦ pow_nonneg ht.1 (nodes F)
  have le : t*forestGF t ≤ 9/50*(139/100) := mul_le_mul ht.2 lt.le pos (by norm_num)
  have d : 0 < 1 - 1.5*t*forestGF t := by
    norm_num at le ⊢
    linarith
  have count (n : ℕ) : ∑ F ∈ layer n, t^nodes F ≤ forestGF t :=
    sm.sum_le_tsum _ fun F _ ↦ pow_nonneg ht.1 (nodes F)
  have step (c F : Forest) : Motif.Eight.mass (.node c F) * Motif.Eight.chosen.marker s (.node c F) ≤
      3/2 * (Motif.Eight.mass F * Motif.Eight.chosen.marker s F) :=
    (weight_step hs.1 c F).trans
      (mul_le_mul_of_nonneg_right (by linarith [hs.2]) (weight_nonneg hs.1 F))
  have fixed : 1 + t*(3/2)*(forestGF t*(1 - 1.5*t*forestGF t)⁻¹) ≤ (1 - 1.5*t*forestGF t)⁻¹ := by
    have e := mul_inv_cancel₀ d.ne'
    generalize (1 - 1.5*t*forestGF t)⁻¹ = R at e ⊢
    refine le_of_eq ?_
    linear_combination -e
  have h := whole_sum (fun F ↦ mul_nonneg (pow_nonneg ht.1 (nodes F)) (weight_nonneg hs.1 F))
    (weighted_bound (w := fun F ↦ Motif.Eight.mass F * Motif.Eight.chosen.marker s F) ht.1
      (by norm_num) pos (inv_pos.mpr d).le count (weight_nonneg hs.1)
      (by simp [Motif.Eight.mass,Motif.Eight.Weights.marker]) step fixed)
  have term (F : Forest) : t^nodes F * (Motif.Eight.mass F * Motif.Eight.chosen.marker s F) =
      t^nodes F * σ F * mₛ s F := by
    rw [σ_eq,mₛ_eq,mul_assoc]
  refine ⟨sm,(hasSum_beside.mpr (h.1.congr term).hasSum).summable,?_,?_⟩
  · rw [A_beside,← tsum_congr term]
    exact h.2
  · rw [inv_eq_one_div,div_lt_iff₀ d]
    norm_num at le ⊢
    linarith

/-- The divisors for the labels, Appendix E.1. In the region of Appendix D.2 the coefficients 1 - t𝗑𝖾 and the
determinants (53) are positive for 𝖾 = 0, for 𝖾 = 1 and for 𝖾 = A_∅(m_s). The series for 𝗐 and A_∅(m_s)
converge. -/
theorem label_divisors {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) (1/2)) (ht : t ∈ Set.Icc (0:ℝ) (9/50)) :
    Summable (pairTerm t (fun T ↦ ϖ T.mirror) (indicator .nil)) ∧
      Summable (pairTerm t (indicator .nil) (mₛ s)) ∧
      ∀ e : ℝ, e = 0 ∨ e = 1 ∨ e = A t (indicator .nil) (mₛ s) →
        0 < 1 - t*priceX*e ∧
        0 < (1 - t*wEmpty t)*(1 - t*priceX*e) - t^2*e*(priceX*wEmpty t + (vecZ s t).empty) := by
  have hs' : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1,hs.2.trans (by norm_num)⟩
  have ht' : t ≤ 1/5 := ht.2.trans (by norm_num)
  refine ⟨(wEmpty_hasSum ht.1 ht').summable,(empty_bound hs ht).2.1,?_⟩
  have first := block_eq hs' ht.1 ht' 1 none
  have second := block_eq hs' ht.1 ht' 1 (some 0)
  have firstPos := block_positive hs' ht.1 ht' 1 none
  have secondPos := block_positive hs' ht.1 ht' 1 (some 0)
  rintro e (rfl | rfl | rfl)
  · exact ⟨by norm_num,secondPos.1.trans_eq second.1⟩
  · refine ⟨?_,firstPos.1.trans_eq first.1⟩
    have := ht.2
    norm_num [priceX]
    linarith
  · exact ⟨firstPos.2.1.trans_eq first.2.1,firstPos.2.2.trans_eq first.2.2⟩

/-- The same for the divisors of the library, which are those numbers by `block_eq`. -/
theorem label_blocks {x : ℝ × ℝ × ℝ} (hx : x ∈ Motif.Eight.Station.rect) (ε : Option ℕ) :
    (Motif.Eight.frozenBlock ε x).Positive :=
  block_positive ⟨hx.1.1,hx.2.1.trans (by norm_num)⟩ hx.1.2.1 (hx.2.2.1.trans (by norm_num)) x.2.2 ε

/-- info: 'PaperLower.empty_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms empty_bound
/-- info: 'PaperLower.label_divisors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms label_divisors
/-- info: 'PaperLower.label_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms label_blocks

end PaperLower
