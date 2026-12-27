import Tests.Paper.BlockMeasure
import Tests.Paper.Units

/-! # The random marks of a forest, Section 4.5, equation (34)

The numbers s_j exist, the draws define a probability law on words, and at gap 0 the draws stop.
Equation (34) compares this law with the weight ref(ξ). The conditional means of ψ(Y) and of
s_jψ(Y) are zero, where Y = X_𝔞 - s_j belongs to a draw at gap j. -/
namespace PaperLower
open Domino Domino.Motif Domino.Motif.Bind
open Domino.Checker.Direct Domino.Checker.Direct.Cuts
open Finset
noncomputable section

attribute [local irreducible] Domino.Motif.Bind.Ticks.Real.ps Domino.Motif.Bind.Ticks.Full.sheet

/-! ### The numbers s_j -/

theorem Z_pos (F : Forest) {j : ℕ} (hj : j ≤ nodes F) : 0 < Z F j :=
  prod_pos fun _ hi ↦ rate_pos F ((mem_Icc.mp hi).2.trans hj)

theorem Z_prefix (F : Forest) {j : ℕ} (hj : j ≤ nodes F) : law.prefixZ F j = Z F j := by
  induction j with
  | zero => simp [Frozen.prefixZ,Frozen.scanLog,Z]
  | succ j ih =>
    rw [law.prefix_step F hj,ih (Nat.le_of_succ_le hj),Z,Z,prod_Icc_succ_top (by omega),
      rate_eq F hj]

abbrev Drawn (F : Forest) :=
  Transport.Gibbs.Gap (Context.code F).length × Option PaidRow

theorem marks_sum (F : Forest) {j : ℕ} (hj : j ≤ nodes F) (f : Rep → ℝ) :
    ∑ a : Drawn F, law.prefixZ F a.1.val *
        (if a.1.val < j then LowerTop.assignment.table (Cuts.rate Join.grid) (den Join.grid root8)
          (Jump.suffix ((Context.code F).take j) a.1.val) a.2 else 0) * f (origin a.2) =
      ∑ i ∈ range j, ∑ 𝔞, Z F i * (ν F i j 𝔞 * f 𝔞) := by
  let G (i : ℕ) : ℝ := ∑ r : Option PaidRow, law.prefixZ F i *
    (if i < j then LowerTop.assignment.table (Cuts.rate Join.grid) (den Join.grid root8)
      (Jump.suffix ((Context.code F).take j) i) r else 0) * f (origin r)
  have len := Context.code_length F
  have sub : range j ⊆ range ((Context.code F).length+1) := fun i hi ↦
    mem_range.mpr (by have := mem_range.mp hi; omega)
  rw [Fintype.sum_prod_type]
  refine (Fin.sum_univ_eq_sum_range G _).trans ((sum_subset sub fun i _ hi ↦ ?_).symm.trans
    (sum_congr rfl fun i hi ↦ ?_))
  · refine sum_eq_zero fun r _ ↦ ?_
    rw [ite_eq_right (fun h ↦ hi (mem_range.mpr h)),mul_zero,zero_mul]
  · have lt := mem_range.mp hi
    rw [← mul_sum,ν_sum F hj lt.le,mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [ite_eq_left lt,Motif.Assignment.block _ (hj.trans_eq len.symm),
      Z_prefix F (lt.le.trans hj),rate_z,den_value,mul_assoc]

/-- **Lemma 20**, Section 4.5: at every gap j of F there is a number s_j in
[-0.7,3.25] with the two printed properties. -/
theorem exists_site (h₁ : L1) (h₂ : L2) (h₃ : L3) (F : Forest) :
    ∃ s : ℕ → ℝ, ∀ j ≤ nodes F, IsSite F s j := by
  let d := law.network root_ok (LowerTop.assignment.rows _ _) coord (score_range h₂) F
  have test : d.Tests := tests h₁ h₂ h₃ F
  have len := Context.code_length F
  refine ⟨fun j ↦ if h : j < (Context.code F).length+1 then d.pivot ⟨j,h⟩ else 0,
    fun j hj ↦ ?_⟩
  have lt : j < (Context.code F).length+1 := by omega
  let k : Transport.Gibbs.Gap (Context.code F).length := ⟨j,lt⟩
  let t : ℝ := d.pivot k
  have at_j : (if h : j < (Context.code F).length+1 then d.pivot ⟨j,h⟩ else 0) = t :=
    dite_eq_left lt
  obtain ⟨inside,zero⟩ := d.pivot_spec k
  have paid := test.paid k
  have moment : ∑ a : Drawn F, law.prefixZ F a.1.val *
      (if a.1.val < j then LowerTop.assignment.table (Cuts.rate Join.grid) (den Join.grid root8)
        (Jump.suffix ((Context.code F).take j) a.1.val) a.2 else 0) *
      (Real.exp (φ (X (origin a.2) - t)) * ψ (X (origin a.2) - t)) = 0 := by
    refine Eq.trans (sum_congr rfl fun a _ ↦ ?_) zero
    rw [φ_eq]
    exact (mul_assoc _ _ _).symm
  have total : d.den k = 2 * Rj F j + ∑ a : Drawn F, law.prefixZ F a.1.val *
      (if a.1.val < j then LowerTop.assignment.table (Cuts.rate Join.grid) (den Join.grid root8)
        (Jump.suffix ((Context.code F).take j) a.1.val) a.2 else 0) *
      Real.exp (φ (X (origin a.2) - t)) := by
    rw [Rj_eq F hj,← rate_z,← den_value]
    refine congrArg (2 * Jump.run (Cuts.rate Join.grid) (den Join.grid root8)
      ((Context.code F).take j) + ·) (sum_congr rfl fun a _ ↦ ?_)
    rw [φ_eq]
    rfl
  rw [marks_sum F hj (fun 𝔞 ↦ Real.exp (φ (X 𝔞 - t)) * ψ (X 𝔞 - t))] at moment
  rw [marks_sum F hj (fun 𝔞 ↦ Real.exp (φ (X 𝔞 - t)))] at total
  refine ⟨?_,?_,?_⟩
  · change (if h : j < (Context.code F).length+1 then d.pivot ⟨j,h⟩ else 0) ∈ _
    rw [at_j]
    have lo : -(7/10 : ℝ) ≤ t := inside.1
    have hi : t ≤ 13/4 := inside.2
    exact ⟨(by norm_num : (-0.7 : ℝ) = -(7/10)).trans_le lo,
      hi.trans_eq (by norm_num : (13/4 : ℝ) = 3.25)⟩
  · refine Eq.trans (sum_congr rfl fun i _ ↦ sum_congr rfl fun 𝔞 _ ↦ ?_) moment
    simp only [drawWeight,at_j]
    ring
  · have e : d.Z k = Z F j := Z_prefix F hj
    rw [e,total] at paid
    simp only [drawTotal,drawWeight,at_j]
    exact paid

/-! ### The law of the word -/

/-- R_j ≥ 1, "Blocks" in Section 4.2. -/
theorem one_le_Rj (F : Forest) {j : ℕ} (hj : j ≤ nodes F) : 1 ≤ Rj F j := by
  have h := Cuts.one_le_paths root_ok ((Context.code F).take j).length ((Context.code F).take j)
  rw [rate_z,den_value] at h
  rw [Rj_eq F hj]
  exact h

variable {F : Forest} {s : ℕ → ℝ}

theorem drawTotal_pos (hs : ∀ j ≤ nodes F, IsSite F s j) {j : ℕ} (hj : j ≤ nodes F) :
    0 < drawTotal F s j := (Z_pos F hj).trans_le (hs j hj).2.2

/-- At gap 0 the draws stop. -/
theorem stopProb_zero (F : Forest) (s : ℕ → ℝ) : stopProb F s 0 = 1 := by
  rw [stopProb,drawTotal,range_zero,sum_empty,add_zero,Rj_zero]
  norm_num

theorem stopProb_nonneg (hs : ∀ j ≤ nodes F, IsSite F s j) {j : ℕ} (hj : j ≤ nodes F) :
    0 ≤ stopProb F s j :=
  div_nonneg (mul_nonneg zero_le_two (zero_le_one.trans (one_le_Rj F hj)))
    (drawTotal_pos hs hj).le

theorem drawProb_nonneg (hs : ∀ j ≤ nodes F, IsSite F s j) {i j : ℕ} (hj : j ≤ nodes F)
    (ij : i < j) (𝔞 : Rep) : 0 ≤ drawProb F s j i 𝔞 :=
  div_nonneg (mul_nonneg (Z_pos F (ij.le.trans hj)).le
    (mul_nonneg (ν_nonneg F hj ij.le 𝔞) (Real.exp_pos _).le)) (drawTotal_pos hs hj).le

/-- The probabilities at gap j add up to 1. -/
theorem draw_sum (hs : ∀ j ≤ nodes F, IsSite F s j) {j : ℕ} (hj : j ≤ nodes F) :
    stopProb F s j + ∑ i ∈ range j, ∑ 𝔞, drawProb F s j i 𝔞 = 1 := by
  simp only [stopProb,drawProb,← sum_div]
  rw [← add_div]
  exact div_self (drawTotal_pos hs hj).ne'

private theorem word_step {j i : ℕ} {𝔞 : Rep} {ξ : List Mark} (h : IsWord j ((i,𝔞) :: ξ)) :
    i < j ∧ IsWord i ξ := List.isChain_cons_cons.mp h

/-- No word has a negative probability. -/
theorem wordProb_nonneg (hs : ∀ j ≤ nodes F, IsSite F s j) {j : ℕ} (hj : j ≤ nodes F)
    {ξ : List Mark} (h : IsWord j ξ) : 0 ≤ wordProb F s j ξ := by
  induction ξ generalizing j with
  | nil => exact stopProb_nonneg hs hj
  | cons a ξ ih =>
    obtain ⟨i,𝔞⟩ := a
    obtain ⟨ij,h⟩ := word_step h
    exact mul_nonneg (drawProb_nonneg hs hj ij 𝔞) (ih (ij.le.trans hj) h)

/-- **The probabilities of all words add up to 1.** -/
theorem wordProb_sum (hs : ∀ j ≤ nodes F, IsSite F s j) {j : ℕ} (hj : j ≤ nodes F) :
    ∑ ξ ∈ words j, wordProb F s j ξ = 1 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [sum_words]
    refine Eq.trans ?_ (draw_sum hs hj)
    refine congrArg (stopProb F s j + ·) (sum_congr rfl fun i hi ↦ sum_congr rfl fun 𝔞 _ ↦ ?_)
    have ij := mem_range.mp hi
    change ∑ ξ ∈ words i, drawProb F s j i 𝔞 * wordProb F s i ξ = _
    rw [← mul_sum,ih i ij (ij.le.trans hj),mul_one]

/-! ### Equation (34) -/

theorem ref_nonneg (F : Forest) {j : ℕ} (hj : j ≤ nodes F) {ξ : List Mark} (h : IsWord j ξ) :
    0 ≤ ref F j ξ := by
  induction ξ generalizing j with
  | nil => exact zero_le_one.trans (one_le_Rj F hj)
  | cons a ξ ih =>
    obtain ⟨i,𝔞⟩ := a
    obtain ⟨ij,h⟩ := word_step h
    exact mul_nonneg (ν_nonneg F hj ij.le 𝔞) (ih (ij.le.trans hj) h)

private theorem telescope (hs : ∀ j ≤ nodes F, IsSite F s j) {j : ℕ} (hj : j ≤ nodes F)
    {ξ : List Mark} (h : IsWord j ξ) :
    wordProb F s j ξ * Z F j ≤ 2 * ref F j ξ * Real.exp (Φ s j ξ) := by
  induction ξ generalizing j with
  | nil =>
    change stopProb F s j * Z F j ≤ 2 * Rj F j * Real.exp 0
    rw [Real.exp_zero,mul_one]
    refine (mul_le_mul_of_nonneg_left (hs j hj).2.2 (stopProb_nonneg hs hj)).trans_eq ?_
    exact div_mul_cancel₀ _ (drawTotal_pos hs hj).ne'
  | cons a ξ ih =>
    obtain ⟨i,𝔞⟩ := a
    obtain ⟨ij,h⟩ := word_step h
    have hi := ij.le.trans hj
    have cancel : drawProb F s j i 𝔞 * drawTotal F s j =
        Z F i * (ν F i j 𝔞 * Real.exp (φ (X 𝔞 - s j))) :=
      div_mul_cancel₀ _ (drawTotal_pos hs hj).ne'
    have c : 0 ≤ ν F i j 𝔞 * Real.exp (φ (X 𝔞 - s j)) :=
      mul_nonneg (ν_nonneg F hj ij.le 𝔞) (Real.exp_pos _).le
    have first : drawProb F s j i 𝔞 * wordProb F s i ξ * Z F j ≤
        drawProb F s j i 𝔞 * wordProb F s i ξ * drawTotal F s j :=
      mul_le_mul_of_nonneg_left (hs j hj).2.2
        (mul_nonneg (drawProb_nonneg hs hj ij 𝔞) (wordProb_nonneg hs hi h))
    have middle : drawProb F s j i 𝔞 * wordProb F s i ξ * drawTotal F s j =
        ν F i j 𝔞 * Real.exp (φ (X 𝔞 - s j)) * (wordProb F s i ξ * Z F i) := by
      rw [mul_right_comm,cancel]
      ring
    have last := mul_le_mul_of_nonneg_left (ih hi h) c
    change drawProb F s j i 𝔞 * wordProb F s i ξ * Z F j ≤
      2 * (ν F i j 𝔞 * ref F i ξ) * Real.exp (φ (X 𝔞 - s j) + Φ s i ξ)
    rw [Real.exp_add]
    refine (first.trans_eq middle).trans (last.trans_eq ?_)
    ring

/-- **Equation (34)**: P(ξ) e^{ℓ(F)-Φ(ξ)} ≤ ref(ξ) for every word ξ of marks of F. -/
theorem eq_credit (hs : ∀ j ≤ nodes F, IsSite F s j) {ξ : List Mark} (h : ξ ∈ words (nodes F)) :
    wordProb F s (nodes F) ξ * Real.exp (credit F - Φ s (nodes F) ξ) ≤ ref F (nodes F) ξ := by
  have t := telescope hs le_rfl (mem_words.mp h)
  rw [Z_last] at t
  rw [Real.exp_sub,exp_credit,← mul_div_assoc,div_le_iff₀ (Real.exp_pos _)]
  linarith

/-! ### The conditional means -/

/-- The gap at which the draws continue after the marks ζ. -/
def lastGap : ℕ → List Mark → ℕ
  | j, [] => j
  | _, (i,_) :: ζ => lastGap i ζ

/-- The probability that the draws from gap j on begin with the marks ζ and that the next draw is
the mark 𝔞 with the gap i. -/
def nextProb (F : Forest) (s : ℕ → ℝ) (j : ℕ) (ζ : List Mark) (i : ℕ) (𝔞 : Rep) : ℝ :=
  ∑ ξ ∈ words i, wordProb F s j (ζ ++ (i,𝔞) :: ξ)

/-- The conditional mean of f for the next draw, given that the draws begin with the marks ζ and do
not stop there. -/
def nextMean (F : Forest) (s : ℕ → ℝ) (j : ℕ) (ζ : List Mark) (f : Rep → ℝ) : ℝ :=
  (∑ i ∈ range (lastGap j ζ), ∑ 𝔞, nextProb F s j ζ i 𝔞 * f 𝔞) /
    ∑ i ∈ range (lastGap j ζ), ∑ 𝔞, nextProb F s j ζ i 𝔞

private theorem next_draw (hs : ∀ j ≤ nodes F, IsSite F s j) {j : ℕ} (hj : j ≤ nodes F)
    {ζ : List Mark} (h : IsWord j ζ) :
    lastGap j ζ ≤ nodes F ∧ ∃ c : ℝ, ∀ i < lastGap j ζ, ∀ 𝔞,
      nextProb F s j ζ i 𝔞 = c * drawProb F s (lastGap j ζ) i 𝔞 := by
  induction ζ generalizing j with
  | nil =>
    refine ⟨hj,1,fun i hi 𝔞 ↦ ?_⟩
    have ij : i < j := hi
    change ∑ ξ ∈ words i, drawProb F s j i 𝔞 * wordProb F s i ξ = 1 * drawProb F s j i 𝔞
    rw [← mul_sum,wordProb_sum hs (ij.le.trans hj),mul_one,one_mul]
  | cons a ζ ih =>
    obtain ⟨k,𝔠⟩ := a
    obtain ⟨kj,h⟩ := word_step h
    obtain ⟨le,c,hc⟩ := ih (kj.le.trans hj) h
    refine ⟨le,drawProb F s j k 𝔠 * c,fun i hi 𝔞 ↦ ?_⟩
    have e : nextProb F s k ζ i 𝔞 = c * drawProb F s (lastGap k ζ) i 𝔞 := hc i hi 𝔞
    change ∑ ξ ∈ words i, drawProb F s j k 𝔠 * wordProb F s k (ζ ++ (i,𝔞) :: ξ) =
      drawProb F s j k 𝔠 * c * drawProb F s (lastGap k ζ) i 𝔞
    rw [← mul_sum,mul_assoc]
    exact congrArg (drawProb F s j k 𝔠 * ·) e

/-- **The draws have centred scores**, the last paragraph of Section 4.5. Given all draws before it,
and given that it takes place at gap j, a draw satisfies E ψ(Y) = 0 and E s_jψ(Y) = 0 for
Y = X_𝔞 - s_j. Here j is the gap at which the marks ζ end. -/
theorem centred_draws (hs : ∀ j ≤ nodes F, IsSite F s j) {ζ : List Mark}
    (h : IsWord (nodes F) ζ) :
    nextMean F s (nodes F) ζ (fun 𝔞 ↦ ψ (X 𝔞 - s (lastGap (nodes F) ζ))) = 0 ∧
    nextMean F s (nodes F) ζ (fun 𝔞 ↦ s (lastGap (nodes F) ζ) *
      ψ (X 𝔞 - s (lastGap (nodes F) ζ))) = 0 := by
  obtain ⟨le,c,hc⟩ := next_draw hs le_rfl h
  have zero := (hs _ le).2.1
  have mean (u : ℝ) : ∑ i ∈ range (lastGap (nodes F) ζ), ∑ 𝔞,
      nextProb F s (nodes F) ζ i 𝔞 * (u * ψ (X 𝔞 - s (lastGap (nodes F) ζ))) = 0 := by
    have e : ∀ i ∈ range (lastGap (nodes F) ζ), ∑ 𝔞, nextProb F s (nodes F) ζ i 𝔞 *
        (u * ψ (X 𝔞 - s (lastGap (nodes F) ζ))) =
          c * u / drawTotal F s (lastGap (nodes F) ζ) *
            ∑ 𝔞, drawWeight F s (lastGap (nodes F) ζ) i 𝔞 *
              ψ (X 𝔞 - s (lastGap (nodes F) ζ)) := by
      intro i hi
      rw [mul_sum]
      refine sum_congr rfl fun 𝔞 _ ↦ ?_
      rw [hc i (mem_range.mp hi) 𝔞,drawProb]
      ring
    rw [sum_congr rfl e,← mul_sum,zero,mul_zero]
  have m := mean 1
  simp only [one_mul] at m
  have m' := mean (s (lastGap (nodes F) ζ))
  exact ⟨by simp only [nextMean,m,zero_div],by simp only [nextMean,m',zero_div]⟩

/-- info: 'PaperLower.exists_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_site
/-- info: 'PaperLower.stopProb_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stopProb_zero
/-- info: 'PaperLower.draw_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms draw_sum
/-- info: 'PaperLower.wordProb_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wordProb_sum
/-- info: 'PaperLower.eq_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_credit
/-- info: 'PaperLower.centred_draws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms centred_draws

end
end PaperLower
