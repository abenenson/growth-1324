import Tests.Paper.DirectionVector
import Tests.Paper.LabelDivisors

/-! # The determinant of a system with two unknowns

Appendix D.2 bounds (53) from below by 0.40. The numbers 𝗐 and A_∅(1) are at most χ(t), because all prices are at
most 1. Here 𝗐 and Z_∅ are the coordinates of the printed vectors of sums W^ϖ and Z at 𝟏_{U=∅}. -/

namespace PaperLower.Determinant
open Domino Domino.Motif Domino.Checker.Direct.Cuts PaperLower.EmptyForest PaperLower.LabelDivisors
open Tests.Paper.ForestSums
noncomputable section

/-! ### The coordinates at 𝟏_{U=∅} -/

/-- For U = ∅ an interleaving is empty or ends with a vertex of T. So W_𝐗 and A_𝐗 have the same terms there. -/
theorem last_term (t : ℝ) (X : Forest → ℝ) (p : Forest × Forest) :
    lastTerm t X (one .nil) p = pairTerm t X (indicator .nil) p := by
  obtain ⟨T,U⟩ := p
  cases U with
  | nil =>
    have b : Bₜ T .nil = B₂ T .nil := by rw [Bₜ,Eight.blue_empty,B₂_eq,Eight.all_empty]
    have o : one .nil = indicator .nil := rfl
    change t^(nodes T + 0) * (Bₜ T .nil * σ T.mirror * σ .nil) * X T * one .nil .nil =
      t^(nodes T + 0) * (B₂ T .nil * σ T.mirror * σ .nil) * X T * indicator .nil .nil
    rw [b,o]
  | node H G =>
    have ne : Forest.node H G ≠ .nil := by simp
    have z : indicator .nil (.node H G) = 0 := ite_eq_right ne
    change _ * one .nil (.node H G) = _ * indicator .nil (.node H G)
    rw [one_ne ne,z,mul_zero,mul_zero]

/-- 𝗐, the coordinate of the vector of sums W^ϖ at 𝟏_{U=∅}, for all real s and t. -/
theorem w_sum (s t : ℝ) : (vecW s t ϖstar).empty = wEmpty t := tsum_congr (last_term t ϖstar)

/-- W_F(𝟏_{U=∅}) has only the term of the pair (F,∅). -/
theorem single_sum (t : ℝ) (F : Forest) :
    HasSum (lastTerm t (one F) (one .nil)) (t^nodes F * σ F.mirror) := by
  have v : lastTerm t (one F) (one .nil) (F,.nil) = t^nodes F * σ F.mirror := by
    change t^(nodes F + 0) * (Bₜ F .nil * σ F.mirror * σ .nil) * one F F * one .nil .nil = _
    rw [Bₜ,Eight.blue_empty,Nat.cast_one,σ_nil,one_self,one_self,Nat.add_zero]
    ring
  have z : ∀ p ≠ ((F,.nil) : Forest × Forest), lastTerm t (one F) (one .nil) p = 0 := by
    rintro ⟨T,U⟩ ne
    by_cases hT : T = F
    · have hU : U ≠ .nil := fun e ↦ ne (Prod.ext hT e)
      change _ * one .nil U = 0
      rw [one_ne hU,mul_zero]
    · change _ * one F T * _ = 0
      rw [one_ne hT,mul_zero,zero_mul]
  have h := hasSum_single (f := lastTerm t (one F) (one .nil)) (F,.nil) z
  rwa [v] at h

theorem single_coordinate (s t : ℝ) (F : Forest) : (vecW s t (one F)).empty = t^nodes F * σ F.mirror :=
  (single_sum t F).tsum_eq

/-- The vector Z after (52), (eq:child), as the page prints it, with the vectors of sums W_•, W_{•(•)} and W_{••}. -/
def sumZ (s t : ℝ) : Eight.Six :=
  (((Eight.unitSix.scale (0.5161 - priceX)).plus
    ((vecW s t (one Eight.leaf)).scale ((0.5684 - priceX) * 0.7651))).plus
    ((vecW s t (one Eight.twig)).scale ((0.6471 - priceX) * 0.7489))).plus
    ((vecW s t (one Eight.two)).scale ((0.6539 - priceX) * 0.6224))

/-- The coordinate Z_∅ of the vector Z. -/
theorem vecZ_empty (s t : ℝ) : (vecZ s t).empty =
    -(2104/10000 + 1581/10000*(7651/10000)*t +
      (794/10000*(7489/10000)*(7651/10000) + 726/10000*(6224/10000))*t^2) := by
  simp only [vecZ,priceX,Eight.leafSix,Eight.twigSix,Eight.twoSix,Eight.oneSix,Eight.pureSix,Eight.restore,
    Eight.unitSix,Eight.Six.plus,Eight.Six.cat,Eight.Six.withStart,Eight.Six.scale,Eight.Weights.y,Eight.chosen]
  ring

/-- Z_∅, the coordinate of the printed vector Z at 𝟏_{U=∅}, for all real s and t. -/
theorem Z_sum (s t : ℝ) : (sumZ s t).empty = (vecZ s t).empty := by
  have leaf : σ Eight.leaf = 1 := by
    rw [show Eight.leaf = .node .nil .nil from rfl,σ_node,σ_nil,show ϖ .nil = 1 from rfl,mul_one,mul_one]
  have price : ϖ Eight.leaf = 0.7651 := by
    rw [show Eight.leaf = .node .nil .nil from rfl,ϖ,ite_eq_left rfl,ite_eq_left rfl]
  have twig : σ Eight.twig = 0.7651 := by
    rw [show Eight.twig = .node Eight.leaf .nil from rfl,σ_node,σ_nil,leaf,price,mul_one,mul_one]
  have two : σ Eight.two = 1 := by
    rw [show Eight.two = .node .nil Eight.leaf from rfl,σ_node,σ_nil,leaf,show ϖ .nil = 1 from rfl,mul_one,mul_one]
  have a : (vecW s t (one Eight.leaf)).empty = t := by
    rw [single_coordinate,show nodes Eight.leaf = 1 from rfl,show Eight.leaf.mirror = Eight.leaf from rfl,leaf,
      pow_one,mul_one]
  have b : (vecW s t (one Eight.twig)).empty = t^2 * 0.7651 := by
    rw [single_coordinate,show nodes Eight.twig = 2 from rfl,show Eight.twig.mirror = Eight.twig from rfl,twig]
  have c : (vecW s t (one Eight.two)).empty = t^2 := by
    rw [single_coordinate,show nodes Eight.two = 2 from rfl,show Eight.two.mirror = Eight.two from rfl,two,mul_one]
  simp only [vecZ_empty,sumZ,priceX,Eight.unitSix,Eight.Six.plus,Eight.Six.scale,a,b,c]
  ring

theorem vecZ_nonpos (s : ℝ) {t : ℝ} (ht : 0 ≤ t) : (vecZ s t).empty ≤ 0 := by
  rw [vecZ_empty]
  exact neg_nonpos.mpr (by positivity)

/-! ### The estimates -/

/-- A_∅(1) is the sum of t^|U| σ(U). -/
theorem one_eq (t : ℝ) : A t (indicator .nil) (fun _ ↦ 1) = ∑' U, forestWeight t U :=
  (A_beside t _).trans (tsum_congr fun U ↦ mul_one (forestWeight t U))

theorem one_summable {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/5) :
    Summable (pairTerm t (indicator .nil) fun _ ↦ 1) := by
  have h : Summable (fun U ↦ t^nodes U * σ U * (1:ℝ)) :=
    (forest_summable ht ht').congr fun U ↦ (mul_one (t^nodes U * σ U)).symm
  exact ((hasSum_beside (M := fun _ ↦ 1)).mpr h.hasSum).summable

theorem wEmpty_eq {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/5) : wEmpty t = ∑' F, treeWeight t F :=
  (hasSum_alone.mp (wEmpty_hasSum ht ht')).tsum_eq.symm

theorem wEmpty_nonneg {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/5) : 0 ≤ wEmpty t := by
  rw [wEmpty_eq ht ht']
  exact tsum_nonneg fun F ↦ mul_nonneg (forest_nonneg ht F) (ϖ_range F).1.le

theorem wEmpty_le {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/5) : wEmpty t ≤ A t (indicator .nil) (fun _ ↦ 1) := by
  rw [wEmpty_eq ht ht',one_eq]
  exact (tree_summable ht ht').tsum_le_tsum
    (fun F ↦ mul_le_of_le_one_right (forest_nonneg ht F) (ϖ_range F).2) (forest_summable ht ht')

theorem one_le {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (1/5)) : A t (indicator .nil) (fun _ ↦ 1) ≤ forestGF t := by
  rw [one_eq]
  exact (forest_summable ht.1 ht.2).tsum_le_tsum
    (fun F ↦ mul_le_of_le_one_right (pow_nonneg ht.1 (nodes F)) ((σ_eq F).trans_le (mass_le_one F)))
    (forestGF_bound ht).1

/-- The estimate with t ≤ 0.18, 𝗐 ≤ 1.39, 0 ≤ 𝖾 ≤ 2.6 and Z_∅ ≤ 0. -/
theorem lower_bound {t w e z : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (9/50)) (hw : 0 ≤ w) (hw' : w ≤ 139/100)
    (he : 0 ≤ e) (he' : e ≤ 13/5) (hz : z ≤ 0) : 0.40 < 1 - t*w - t*e*(priceX + t*z) := by
  have x : 0 ≤ priceX := by norm_num [priceX]
  have a : t*w ≤ 251/1000 := (mul_le_mul ht.2 hw' hw (by norm_num)).trans (by norm_num)
  have b : t*e ≤ 9/50*(13/5) := mul_le_mul ht.2 he' he (by norm_num)
  have c : t*e*priceX ≤ 341/1000 := (mul_le_mul_of_nonneg_right b x).trans (by norm_num [priceX])
  have d : t*e*(t*z) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht.1 he) (mul_nonpos_of_nonneg_of_nonpos ht.1 hz)
  refine lt_of_eq_of_lt (by norm_num : (0.40:ℝ) = 2/5) ?_
  rw [mul_add]
  linarith

end
end PaperLower.Determinant

namespace PaperLower
open PaperLower.EmptyForest PaperLower.LabelDivisors PaperLower.Determinant Tests.Paper.ForestSums
open Domino Domino.Checker.Direct.Cuts

/-- (53), (eq:determinant) and the estimates before it, Appendix D.2. The numbers 𝗐 and Z_∅ are the coordinates of the
printed vectors of sums W^ϖ and Z at 𝟏_{U=∅}. For 0 ≤ t ≤ 9/50 the series for 𝗐, for Z_∅, for E = A_∅(1) and for χ(t)
converge, 0 ≤ 𝗐 ≤ E ≤ χ(t) < 1.39 and Z_∅ ≤ 0. For 1 ≤ a ≤ 13/5 and 𝖾 = E or 𝖾 = a the two forms of the determinant are
equal and larger than 0.40. The numbers 𝗐 and Z_∅ do not depend on s, so s is arbitrary here. -/
theorem eq_determinant (s : ℝ) {t a : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (9/50)) (ha : a ∈ Set.Icc (1:ℝ) (13/5))
    {w Z₀ : ℝ} (hw : w = (vecW s t ϖstar).empty) (hZ : Z₀ = (sumZ s t).empty) :
    Summable (lastTerm t ϖstar (one .nil)) ∧
      (∀ F, Summable (lastTerm t (one F) (one .nil))) ∧
      Summable (pairTerm t (indicator .nil) fun _ ↦ 1) ∧
      Summable (fun F : Forest ↦ t^nodes F) ∧
      0 ≤ w ∧ w ≤ A t (indicator .nil) (fun _ ↦ 1) ∧
      A t (indicator .nil) (fun _ ↦ 1) ≤ forestGF t ∧ forestGF t < 1.39 ∧
      Z₀ ≤ 0 ∧
      ∀ e : ℝ, e = A t (indicator .nil) (fun _ ↦ 1) ∨ e = a →
        (1 - t*w)*(1 - t*priceX*e) - t^2*e*(priceX*w + Z₀) = 1 - t*w - t*e*(priceX + t*Z₀) ∧
        0.40 < 1 - t*w - t*e*(priceX + t*Z₀) := by
  rw [w_sum] at hw
  rw [Z_sum] at hZ
  subst hw hZ
  have ht' : t ≤ 1/5 := ht.2.trans (by norm_num)
  obtain ⟨sm,lt⟩ := forestGF_bound ⟨ht.1,ht'⟩
  have w := wEmpty_nonneg ht.1 ht'
  have we := wEmpty_le ht.1 ht'
  have eg := one_le ⟨ht.1,ht'⟩
  have z := vecZ_nonpos s ht.1
  refine ⟨(wEmpty_hasSum ht.1 ht').summable.congr fun p ↦ (last_term t ϖstar p).symm,
    fun F ↦ (single_sum t F).summable,one_summable ht.1 ht',sm,w,we,eg,lt.trans_eq (by norm_num),z,?_⟩
  intro e he
  have range : 0 ≤ e ∧ e ≤ 13/5 := by
    rcases he with h | h
    · rw [h]
      exact ⟨w.trans we,(eg.trans lt.le).trans (by norm_num)⟩
    · rw [h]
      exact ⟨zero_le_one.trans ha.1,ha.2⟩
  exact ⟨det_eq s t e,lower_bound ht w ((we.trans eg).trans lt.le) range.1 range.2 z⟩

/-- info: 'PaperLower.Determinant.w_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms w_sum
/-- info: 'PaperLower.Determinant.Z_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Z_sum
/-- info: 'PaperLower.eq_determinant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_determinant

end PaperLower
