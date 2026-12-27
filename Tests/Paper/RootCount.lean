import Tests.Paper.EmptyForest

/-! # The sum over the forests with k roots

Section 5.3 bounds the terms of 𝓕(s,t) with T = ∅ by the number k of the roots of U. Each root tree contributes at most
the factor 2tχ(t). -/

namespace PaperLower.RootCount
open Domino Domino.Motif Domino.Checker.Direct.Cuts Finset PaperLower.EmptyForest Tests.Paper.ForestSums
noncomputable section

/-- The term t^|F| σ(F) m_s(F) if F has k roots, and 0 otherwise. -/
def rootPart (s t : ℝ) (k : ℕ) (F : Forest) : ℝ :=
  if (rootForests F).length = k then t^nodes F * (Eight.mass F * Eight.chosen.marker s F) else 0

theorem rootPart_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (k : ℕ) (F : Forest) : 0 ≤ rootPart s t k F := by
  unfold rootPart
  split_ifs
  · exact mul_nonneg (pow_nonneg ht _) (weight_nonneg hs F)
  · exact le_rfl

theorem rootPart_node {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (k : ℕ) (c F : Forest) :
    rootPart s t (k+1) (.node c F) ≤ (1+s)*t*(t^nodes c * rootPart s t k F) := by
  by_cases e : (rootForests F).length = k
  · have e' : (rootForests (.node c F)).length = k+1 := congrArg Nat.succ e
    rw [rootPart,rootPart,ite_eq_left e',ite_eq_left e,nodes]
    refine (mul_le_mul_of_nonneg_left (weight_step hs c F) (pow_nonneg ht _)).trans_eq ?_
    ring
  · have e' : (rootForests (.node c F)).length ≠ k+1 := fun h ↦ e (Nat.succ.inj h)
    rw [rootPart,rootPart,ite_eq_right e',ite_eq_right e]
    exact le_of_eq (by rw [mul_zero,mul_zero])

theorem rootPart_sum {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t)
    (sm : Summable fun F : Forest ↦ t^nodes F) (k n : ℕ) :
    ∑ F ∈ layer n, rootPart s t k F ≤ (2*t*forestGF t)^k := by
  have pos : 0 ≤ forestGF t := tsum_nonneg fun F ↦ pow_nonneg ht (nodes F)
  have base : 0 ≤ 2*t*forestGF t := mul_nonneg (mul_nonneg zero_le_two ht) pos
  cases n with
  | zero =>
    rw [show layer 0 = ∅ from rfl,sum_empty]
    exact pow_nonneg base k
  | succ n =>
  induction k generalizing n with
  | zero =>
    have o : rootPart s t 0 .nil = 1 := by
      rw [rootPart,ite_eq_left (show (rootForests .nil).length = 0 from rfl),
        show nodes Forest.nil = 0 from rfl,pow_zero,one_mul]
      simp [Eight.mass,Eight.Weights.marker]
    have z : ∑ c ∈ layer n, ∑ F ∈ layer n, rootPart s t 0 (.node c F) = 0 :=
      sum_eq_zero fun c _ ↦ sum_eq_zero fun F _ ↦ ite_eq_right (Nat.succ_ne_zero _)
    exact (layer_sum (rootPart_nonneg hs ht 0) n).trans (le_of_eq (by rw [o,z,add_zero,pow_zero]))
  | succ k ih =>
    have o : rootPart s t (k+1) .nil = 0 := ite_eq_right (Nat.succ_ne_zero k).symm
    have e : ∑ c ∈ layer n, ∑ F ∈ layer n, rootPart s t (k+1) (.node c F) ≤
        2*t*((∑ c ∈ layer n, t^nodes c) * ∑ F ∈ layer n, rootPart s t k F) := by
      rw [sum_mul_sum,mul_sum]
      refine sum_le_sum fun c _ ↦ ?_
      rw [mul_sum]
      refine sum_le_sum fun F _ ↦ (rootPart_node hs ht k c F).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) ht)
        (mul_nonneg (pow_nonneg ht _) (rootPart_nonneg hs ht k F))
    have previous : ∑ F ∈ layer n, rootPart s t k F ≤ (2*t*forestGF t)^k :=
      (sum_le_sum_of_subset_of_nonneg (layer_sub n.le_succ) fun F _ _ ↦
        rootPart_nonneg hs ht k F).trans (ih n)
    have b : (∑ c ∈ layer n, t^nodes c) * ∑ F ∈ layer n, rootPart s t k F ≤
        forestGF t * (2*t*forestGF t)^k :=
      mul_le_mul (sm.sum_le_tsum _ fun F _ ↦ pow_nonneg ht (nodes F)) previous
        (sum_nonneg fun F _ ↦ rootPart_nonneg hs ht k F) pos
    refine (layer_sum (rootPart_nonneg hs ht (k+1)) n).trans ?_
    rw [o,zero_add]
    refine (e.trans (mul_le_mul_of_nonneg_left b (mul_nonneg zero_le_two ht))).trans_eq ?_
    ring

theorem ω_nil (U : Forest) : ω .nil U = σ U := by
  have one : B₂ .nil U = 1 := by
    have e := Eight.allCount_eq .nil U
    rw [Eight.blank_count,Nat.cast_one] at e
    exact e.symm
  rw [ω,one,show Forest.nil.mirror = Forest.nil from rfl,σ_nil,one_mul,one_mul]

end
end PaperLower.RootCount

namespace PaperLower
open PaperLower.RootCount Tests.Paper.ForestSums Domino Domino.Checker.Direct.Cuts

/-- The bound for the forests U with k roots, Section 5.3. For 0 ≤ t ≤ 1/5 the generating function χ(t) of the plane forests converges,
χ(t) < 1.39 and 2tχ(t) < 1. For |s| ≤ 1 the terms of 𝓕(s,t) with T = ∅ for which U has k roots converge absolutely, and
the sum of their absolute values is at most (2tχ(t))^k. -/
theorem root_count_bound {s t : ℝ} (hs : |s| ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/5) :
    Summable (fun F : Forest ↦ t^nodes F) ∧ forestGF t < 1.39 ∧ 2*t*forestGF t < 1 ∧
      ∀ k : ℕ,
        Summable (fun U : {U : Forest // (rootForests U).length = k} ↦
          |t^nodes U.1 * ω .nil U.1 * mₛ s U.1|) ∧
        ∑' U : {U : Forest // (rootForests U).length = k}, |t^nodes U.1 * ω .nil U.1 * mₛ s U.1| ≤
          (2*t*forestGF t)^k := by
  obtain ⟨sm,lt⟩ := forestGF_bound ⟨ht,ht'⟩
  have pos : 0 ≤ forestGF t := tsum_nonneg fun F ↦ pow_nonneg ht (nodes F)
  have le : t*forestGF t ≤ 1/5*(139/100) := mul_le_mul ht' lt.le pos (by norm_num)
  refine ⟨sm,lt.trans_eq (by norm_num),by linarith,fun k ↦ ?_⟩
  have h := whole_sum (rootPart_nonneg (abs_nonneg s) ht k)
    (rootPart_sum (abs_nonneg s) hs ht sm k)
  have term (U : {U : Forest // (rootForests U).length = k}) :
      |t^nodes U.1 * ω .nil U.1 * mₛ s U.1| ≤ rootPart |s| t k U.1 := by
    have mass := (Motif.Eight.mass_pos U.1).le
    rw [ω_nil,rootPart,ite_eq_left U.2,σ_eq,mₛ_eq,abs_mul,
      abs_of_nonneg (mul_nonneg (pow_nonneg ht (nodes U.1)) mass),mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Motif.Eight.abs_marker s U.1) mass) (pow_nonneg ht _)
  have inj : Function.Injective
      (Subtype.val : {U : Forest // (rootForests U).length = k} → Forest) := Subtype.val_injective
  have part : Summable fun U : {U : Forest // (rootForests U).length = k} ↦ rootPart |s| t k U.1 :=
    h.1.comp_injective inj
  have all : ∑' U : {U : Forest // (rootForests U).length = k}, rootPart |s| t k U.1 =
      ∑' U, rootPart |s| t k U :=
    inj.tsum_eq fun U hU ↦ ⟨⟨U,Classical.byContradiction fun n ↦ hU (ite_eq_right n)⟩,rfl⟩
  have abs := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) term part
  exact ⟨abs,(abs.tsum_le_tsum term part).trans (all.trans_le h.2)⟩

/-- info: 'PaperLower.root_count_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms root_count_bound

end PaperLower
