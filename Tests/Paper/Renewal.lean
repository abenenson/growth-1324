import Tests.Paper.Credit

/-! # The renewal inequality, equations (25) and (49)

Equation (25) bounds Z_j by a sum over all draws at gap j, at each number s' of the list. Equation
(49) gives the change of the right side from one gap to the next. All terms are as printed. -/
namespace PaperLower
open Domino Domino.Motif Domino.Motif.Bind Domino.Predictor
open Domino.Checker.Direct Domino.Checker.Direct.Cuts
open Finset
noncomputable section

attribute [local irreducible] Domino.Motif.Bind.Ticks.Real.ps Domino.Motif.Bind.Ticks.Full.sheet

/-! ### Equation (25) -/

/-- φ̄(y) = γ'(h*(y) - 0.00065) - γ'²/(2γ), Section 4.5. -/
def φbar (y : ℝ) : ℝ := γ' * (hStar y - 0.00065) - γ'^2 / (2*γ)

theorem φbar_eq (y : ℝ) : φbar y = Transport.Gibbs.discount y := by
  have e : (0.00065 : ℝ) = 65/100000 := by norm_num
  rw [φbar,hStar_eq,γ_eq,γ'_eq,e,Transport.Gibbs.discount]

/-- The numbers s' = -0.7, -0.65, …, 3.25 of the list in (L3). -/
def listSite (a : Fin 80) : ℝ := -0.7 + 0.05 * (a.val : ℝ)

theorem listSite_eq (a : Fin 80) : listSite a = Transport.Gibbs.site a := by
  rw [listSite,Transport.Gibbs.site]
  ring

/-- **Equation (25)**: under (L1), (L2) and (L3), for every forest F, every gap j of F and every
number s' of the list. -/
theorem renewal_bound (h₁ : L1) (h₂ : L2) (h₃ : L3) (F : Forest) {j : ℕ} (hj : j ≤ nodes F)
    (a : Fin 80) : Z F j ≤ 2 * Rj F j +
      ∑ i ∈ range j, Z F i * ∑ 𝔞, ν F i j 𝔞 * Real.exp (φbar (X 𝔞 - listSite a)) := by
  have lt : j < (Context.code F).length+1 := by
    rw [Context.code_length]
    omega
  have t := tests h₁ h₂ h₃ F ⟨j,lt⟩ a
  change law.prefixZ F j ≤ 2 * Jump.run (Cuts.rate Join.grid) (den Join.grid root8)
      ((Context.code F).take j) + ∑ b : Drawn F, law.prefixZ F b.1.val *
        (if b.1.val < j then LowerTop.assignment.table (Cuts.rate Join.grid) (den Join.grid root8)
          (Jump.suffix ((Context.code F).take j) b.1.val) b.2 else 0) *
        Real.exp (Transport.Gibbs.discount (X (origin b.2) - Transport.Gibbs.site a)) at t
  rw [marks_sum F hj (fun 𝔞 ↦ Real.exp (Transport.Gibbs.discount
    (X 𝔞 - Transport.Gibbs.site a))),Z_prefix F hj,rate_z,den_value,← Rj_eq F hj] at t
  refine t.trans_eq (congrArg (2 * Rj F j + ·) (sum_congr rfl fun i _ ↦ ?_))
  rw [mul_sum]
  exact sum_congr rfl fun 𝔞 _ ↦ by rw [φbar_eq,listSite_eq]

/-! ### The terms of equation (49) -/

/-- ν̄_{ij} = ∑_𝔞 ν_{(i,j]}(𝔞) d_𝔞 for given numbers d_𝔞. -/
def νbar (F : Forest) (d : Rep → ℝ) (i j : ℕ) : ℝ := ∑ 𝔞, ν F i j 𝔞 * d 𝔞

/-- Σ'_j = 2R_j + ∑_{i<j} Z_i ν̄_{ij}. -/
def rightSide (F : Forest) (d : Rep → ℝ) (j : ℕ) : ℝ :=
  2 * Rj F j + ∑ i ∈ range j, Z F i * νbar F d i j

/-- The surplus e_j = Σ'_j/Z_j - 1. -/
def surplus (F : Forest) (d : Rep → ℝ) (j : ℕ) : ℝ := rightSide F d j / Z F j - 1

/-- o_{ij}, the weight of an ordinary step from gap i to gap j: the sum of η(D(i,j)), if [i,j] is
closed, and of 1+η(∅), if i = j-1. -/
def stepWeight (F : Forest) (i j : ℕ) : ℝ :=
  (if Closed F ⟨i,j⟩ then η (between F ⟨i,j⟩) else 0) + if i+1 = j then 1 + η .nil else 0

/-- b_{ij} = ν̄_{ij} - ∑_{i<k<j} ν̄_{ik} o_{kj}. -/
def correction (F : Forest) (d : Rep → ℝ) (i j : ℕ) : ℝ :=
  νbar F d i j - ∑ k ∈ Ioo i j, νbar F d i k * stepWeight F k j

private theorem empty_code : Context.code .nil = [] :=
  List.length_eq_zero_iff.mp (Context.code_length .nil)

/-- 1+η(∅) = χ. -/
theorem one_add_η : 1 + η .nil = χ := by
  have e : η .nil = coefficient Join.grid root8 [] := by
    rw [η_eq,empty_code,coefficient,rate_z,den_value]
  rw [e,Jump.coefficient_nil root_ok,χ,← rate_z,Jump.origin root_ok,Jump.turn]
  ring

/-! ### The same terms in the library -/

private def process (F : Forest) (d : Rep → ℝ) : Driver :=
  LowerTop.assignment.process (fun r ↦ d (origin r)) root_ok law F

private theorem process_Z (F : Forest) (d : Rep → ℝ) {j : ℕ} (hj : j ≤ nodes F) :
    (process F d).Z j = Z F j :=
  (law.prefix_product F (process F d) (fun _ _ ↦ rfl) hj).trans (Z_prefix F hj)

private theorem process_R (F : Forest) (d : Rep → ℝ) {j : ℕ} (hj : j ≤ nodes F) :
    (process F d).R j = Rj F j := by
  change Jump.run (Cuts.rate Join.grid) (den Join.grid root8) ((Context.code F).take j) = _
  rw [rate_z,den_value,Rj_eq F hj]

private theorem process_M (F : Forest) (d : Rep → ℝ) {i j : ℕ} (hj : j ≤ nodes F) (ij : i < j) :
    (process F d).M i j = νbar F d i j := by
  change (if i < j then ∑ r, LowerTop.assignment.table (Cuts.rate Join.grid) (den Join.grid root8)
    (Jump.suffix ((Context.code F).take j) i) r * d (origin r) else 0) = _
  rw [ite_eq_left ij,Assignment.block _ (hj.trans_eq (Context.code_length F).symm),rate_z,
    den_value,νbar,ν_sum F hj ij.le]

private theorem process_Q (F : Forest) (d : Rep → ℝ) {i n : ℕ} (hi : i ≤ n) (hn : n < nodes F) :
    (process F d).Q i (n+1) = stepWeight F i (n+1) := by
  change Frozen.ordinary (Context.code F) (Cuts.rate Join.grid) (den Join.grid root8) i (n+1) = _
  rw [Assignment.ordinary_eq _ _ _ hi (hn.trans_eq (Context.code_length F).symm),rate_z,
    den_value,add_comm,stepWeight]
  refine congrArg₂ (· + ·) ?_ ?_
  · have iff : n+1-width (Context.code F) (n+1) ≤ i ↔ Closed F ⟨i,n+1⟩ := by
      have w : width (Context.code F) (n+1) = nodes (gapForest F (n+1)) := width_gap F hn
      rw [w]
      constructor
      · intro h
        exact ⟨show i ≤ n+1 by omega,hn,show n+1-i ≤ nodes (gapForest F (n+1)) by omega⟩
      · intro h
        have t : n+1-i ≤ nodes (gapForest F (n+1)) := h.2.2
        omega
    by_cases c : Closed F ⟨i,n+1⟩
    · rw [ite_eq_left c,ite_eq_left (iff.mpr c),η_eq,interval_label F c]
      rfl
    · rw [ite_eq_right c,ite_eq_right (fun h ↦ c (iff.mp h))]
  · have e : 1 + retained z [] [] / g₀ = 1 + η .nil := by rw [η_eq,empty_code]
    rw [e]
    simp only [Nat.add_right_cancel_iff]

private theorem process_W (F : Forest) (d : Rep → ℝ) {j : ℕ} (hj : j ≤ nodes F) :
    (process F d).W j = rightSide F d j := by
  rw [Driver.W,process_R F d hj,rightSide]
  refine congrArg (2 * Rj F j + ·) (sum_congr rfl fun i hi ↦ ?_)
  have ij := mem_range.mp hi
  rw [process_Z F d (ij.le.trans hj),process_M F d hj ij]

private theorem process_bill (F : Forest) (d : Rep → ℝ) {i n : ℕ} (hi : i ≤ n)
    (hn : n < nodes F) : (process F d).bill i (n+1) = correction F d i (n+1) := by
  rw [Driver.bill,process_M F d hn (Nat.lt_succ_of_le hi),correction]
  refine congrArg (νbar F d i (n+1) - ·) ?_
  have sub : Ioo i (n+1) ⊆ range (n+1) := fun k hk ↦ mem_range.mpr (mem_Ioo.mp hk).2
  refine (sum_subset sub fun k hk no ↦ ?_).symm.trans (sum_congr rfl fun k hk ↦ ?_)
  · have le : k ≤ i := le_of_not_gt fun h ↦ no (mem_Ioo.mpr ⟨h,mem_range.mp hk⟩)
    rw [(process F d).strict _ _ le,zero_mul]
  · obtain ⟨ik,kn⟩ := mem_Ioo.mp hk
    rw [process_M F d (Nat.le_of_lt (kn.trans_le hn)) ik,
      process_Q F d (Nat.le_of_lt_succ kn) hn]

/-! ### Equation (49) -/

/-- R_{j+1} = ∑_{i≤j} R_i o_{i,j+1}, before equation (49). -/
theorem Rj_step (F : Forest) {j : ℕ} (hj : j < nodes F) :
    Rj F (j+1) = ∑ i ∈ range (j+1), Rj F i * stepWeight F i (j+1) := by
  rw [← process_R F 0 hj,(process F 0).runs j]
  refine sum_congr rfl fun i hi ↦ ?_
  have ij := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [process_R F 0 (ij.trans hj.le),process_Q F 0 ij hj]

/-- **Equation (49)**: Σ'_{j+1} = ∑_{i≤j} Z_i (o_{i,j+1}(1+e_i) + b_{i,j+1}). -/
theorem rightSide_step (F : Forest) (d : Rep → ℝ) {j : ℕ} (hj : j < nodes F) :
    rightSide F d (j+1) = ∑ i ∈ range (j+1), Z F i *
      (stepWeight F i (j+1) * (1 + surplus F d i) + correction F d i (j+1)) := by
  rw [← process_W F d hj,(process F d).equation j]
  refine sum_congr rfl fun i hi ↦ ?_
  have ij := Nat.le_of_lt_succ (mem_range.mp hi)
  have hi' := ij.trans hj.le
  rw [Driver.combined,Driver.h,process_Z F d hi',process_Q F d ij hj,process_bill F d ij hj,
    process_W F d hi',surplus]
  ring

/-- The surplus at gap 0 is 1, since Σ'_0 = 2. -/
theorem surplus_zero (F : Forest) (d : Rep → ℝ) : surplus F d 0 = 1 := by
  rw [surplus,rightSide,range_zero,sum_empty,Rj_zero,Z_zero]
  norm_num

/-- The number b_{ij} vanishes unless i = j-1 or the block (i,j] is a paid label. -/
theorem correction_zero (F : Forest) (d : Rep → ℝ) {i j : ℕ} (long : i+1 < j)
    (free : ¬∃ r, PaidAt F i j r) : correction F d i j = 0 := by
  have last : j-1 ∈ Ioo i j := mem_Ioo.mpr ⟨by omega,by omega⟩
  have steps : ∑ k ∈ Ioo i j, νbar F d i k * stepWeight F k j =
      ∑ k ∈ (Ioo i j).filter (fun k ↦ Closed F ⟨k,j⟩), νbar F d i k * η (between F ⟨k,j⟩) +
        νbar F d i (j-1) * (1 + η .nil) := by
    simp only [stepWeight,mul_add,sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [sum_filter]
      refine sum_congr rfl fun k _ ↦ ?_
      split_ifs
      · rfl
      · exact mul_zero _
    · rw [← mul_add]
      refine (sum_eq_single_of_mem (j-1) last fun k hk ne ↦ ?_).trans ?_
      · have := (mem_Ioo.mp hk).2
        rw [ite_eq_right (by omega),mul_zero]
      · rw [ite_eq_left (by omega)]
  have grow : νbar F d i j = νbar F d i (j-1) * (1 + η .nil) +
      ∑ k ∈ (Ioo i j).filter (fun k ↦ Closed F ⟨k,j⟩), νbar F d i k * η (between F ⟨k,j⟩) := by
    simp only [νbar,sum_mul]
    rw [sum_comm,← sum_add_distrib]
    refine sum_congr rfl fun 𝔞 _ ↦ ?_
    rw [ν_step F free long,add_mul,sum_mul]
    refine congrArg₂ (· + ·) (by ring) (sum_congr rfl fun k _ ↦ by ring)
  rw [correction,steps,grow]
  ring

/-- info: 'PaperLower.renewal_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms renewal_bound
/-- info: 'PaperLower.Rj_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rj_step
/-- info: 'PaperLower.rightSide_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rightSide_step
/-- info: 'PaperLower.correction_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms correction_zero

end
end PaperLower
