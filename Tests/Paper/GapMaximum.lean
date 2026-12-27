import Tests.Paper.Definitions
import Growth1324.Upper.Reader.StoppedPaths.ReserveComparison
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Section 3.5, Lemma 11, the maximum principle for one gap and real functions -/
open Filter Topology
noncomputable section
namespace PaperUpper.Gap
open Signed Signed.Gap Signed.Gap.RealGap

variable {ι : Type} {α : ℚ} {B : Kernel ι} {U Y : ι → ℝ}

/-- (KY)(j), the expected value of Y after one token from the state j. The row `B j` lists the
probabilities of the tokens that do not fail, so a failing token counts as 0. -/
def expect (B : Kernel ι) (Y : ι → ℝ) (j : ι) : ℝ := row Y (B j)

/-- ΓU = ∑ₙ α (1-α)ⁿ Kⁿ U, the expected value of U after one gap. -/
def gap (α : ℚ) (B : Kernel ι) (U : ι → ℝ) (j : ι) : ℝ :=
  ∑' n : ℕ, (α : ℝ) * (1 - (α : ℝ))^n * ((expect B)^[n] U) j

/-- On a finite set of states every real function is a bounded limit of rational ones. -/
theorem approximate [Finite ι] (X : ι → ℝ) :
    ∃ (A : ℕ → Pay ι) (K : ℚ), Approx A X K := by
  have near (n : ℕ) (i : ι) :
      ∃ q : ℚ, X i - 1/((n:ℝ)+1) < q ∧ (q:ℝ) < X i + 1/((n:ℝ)+1) := by
    have d : (0:ℝ) < 1/((n:ℝ)+1) := Nat.one_div_pos_of_nat
    exact exists_rat_btwn (by linarith)
  choose A lo hi using near
  obtain ⟨C,hC⟩ := Finite.bddAbove_range fun i ↦ |X i|
  obtain ⟨K,hK⟩ := exists_rat_gt (C+1)
  refine ⟨A,K,⟨fun n i ↦ ?_,fun i ↦ ?_⟩⟩
  · rw [← Rat.cast_le (K := ℝ), absCast, abs_le]
    have c : |X i| ≤ C := hC ⟨i,rfl⟩
    have e : 1/((n:ℝ)+1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have a := abs_le.mp c
    constructor <;> linarith [lo n i, hi n i, a.1, a.2]
  · have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have l : Tendsto (fun n : ℕ ↦ X i - 1/((n:ℝ)+1)) atTop (𝓝 (X i)) := by
      simpa only [sub_zero] using t.const_sub (X i)
    have r : Tendsto (fun n : ℕ ↦ X i + 1/((n:ℝ)+1)) atTop (𝓝 (X i)) := by
      simpa only [add_zero] using t.const_add (X i)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le l r
      (fun n ↦ (lo n i).le) (fun n ↦ (hi n i).le)

theorem row_sum (s : Finset ℕ) (c : ℕ → ℝ) (f : ℕ → ι → ℝ) (r : Row ι) :
    row (fun j ↦ ∑ n ∈ s, c n * f n j) r = ∑ n ∈ s, c n * row (f n) r := by
  induction r with
  | nil => simp [row]
  | cons p r ih =>
    simp only [row, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- The first n terms of the series are the paths with fewer than n tokens. -/
theorem partial_sum [Finite ι] (U : ι → ℝ) (n : ℕ) (j : ι) :
    partialPay α B U n j =
      ∑ k ∈ Finset.range n, (α : ℝ) * (1 - (α : ℝ))^k * ((expect B)^[k] U) j := by
  obtain ⟨A,K,a⟩ := approximate U
  induction n generalizing j with
  | zero => simp [partialPay, paths]
  | succ n ih =>
    rw [recurrence a, update, funext ih, row_sum, Finset.sum_range_succ', Finset.mul_sum,
      add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Function.iterate_succ_apply']
      unfold expect
      ring
    · simp

theorem expect_bound (h : Law α B) {C : ℝ} (hC : 0 ≤ C) (b : ∀ j, |Y j| ≤ C) (j : ι) :
    |expect B Y j| ≤ C := by
  have m : (mass (B j) : ℝ) * C ≤ C :=
    mul_le_of_le_one_left hC (by exact_mod_cast h.bound j)
  have z : row (fun _ : ι ↦ (0:ℝ)) (B j) = 0 := by simp [row]
  have u := rowExcess (Z := Y) (W := fun _ ↦ 0) (B j) (h.weights j) (d := C)
    fun i ↦ by linarith [(abs_le.mp (b i)).2]
  have l := rowExcess (Z := fun _ ↦ 0) (W := Y) (B j) (h.weights j) (d := C)
    fun i ↦ by linarith [(abs_le.mp (b i)).1]
  rw [z] at u l
  exact abs_le.mpr ⟨by unfold expect; linarith, by unfold expect; linarith⟩

theorem gap_summable [Finite ι] (h : Law α B) (U : ι → ℝ) (j : ι) :
    Summable (fun n : ℕ ↦ (α : ℝ) * (1 - (α : ℝ))^n * ((expect B)^[n] U) j) := by
  obtain ⟨C,hC⟩ := Finite.bddAbove_range fun i ↦ |U i|
  have c (i : ι) : |U i| ≤ C := hC ⟨i,rfl⟩
  have nn : 0 ≤ C := (abs_nonneg _).trans (c j)
  have pos : (0:ℝ) < α := Rat.cast_pos.mpr h.pos
  have one : (α:ℝ) ≤ 1 := by exact_mod_cast h.one
  have q : 0 ≤ 1 - (α:ℝ) := sub_nonneg.mpr one
  have all (n : ℕ) : ∀ i, |((expect B)^[n] U) i| ≤ C := by
    induction n with
    | zero => exact c
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply']
      exact expect_bound h nn ih i
  refine Summable.of_norm_bounded
    (((summable_geometric_of_lt_one q (sub_lt_self 1 pos)).mul_left (α:ℝ)).mul_right C) fun n ↦ ?_
  have w : 0 ≤ (α:ℝ) * (1 - (α:ℝ))^n := mul_nonneg pos.le (pow_nonneg q n)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg w]
  exact mul_le_mul_of_nonneg_left (all n j) w

/-- The series is the limit over the stopped paths that the library uses for one gap. -/
theorem gap_eq [Finite ι] (h : Law α B) (U : ι → ℝ) (j : ι) : gap α B U j = value α B U j := by
  obtain ⟨A,K,a⟩ := approximate U
  have s := (gap_summable h U j).hasSum.tendsto_sum_nat
  simp only [← partial_sum] at s
  exact tendsto_nhds_unique s (converges h a j)

/-- The maximum principle for every finite set of states and every substochastic kernel. -/
theorem maximum [Finite ι] (h : Law α B)
    (super : ∀ j, (α : ℝ) * U j + (1 - (α : ℝ)) * expect B Y j ≤ Y j) (j : ι) :
    gap α B U j ≤ Y j := by
  obtain ⟨A,K,a⟩ := approximate U
  rw [gap_eq h]
  exact compareReal h (fun i ↦ (bellman h a i).le) super j

end PaperUpper.Gap

namespace PaperUpper

/-- A function of a record and a site. -/
abbrev Reward := Signed.Reserve pkt.n → ℝ

/-- KY, the expected value of Y after one token of the reader. A failing token counts as 0. -/
def K : Reward → Reward := Gap.expect (Scan.B pkt.e b)

/-- ΓU = ∑ₙ α (1-α)ⁿ Kⁿ U, the expected value of U after one gap of the reader. -/
def Γ (U : Reward) (j : Signed.Reserve pkt.n) : ℝ :=
  ∑' n : ℕ, (α : ℝ) * (1 - (α : ℝ))^n * (K^[n] U) j

theorem gapLaw : Signed.Gap.Law α (Scan.B pkt.e b) :=
  Scan.reserveLaw pkt.e b (by norm_num [α]) (by norm_num [α])

/-- Γ is the operator that the library uses for one gap of the reader. -/
theorem Γ_eq (U : Reward) (j : Signed.Reserve pkt.n) :
    Γ U j = Signed.Gap.RealGap.value α (Scan.B pkt.e b) U j :=
  Gap.gap_eq gapLaw U j

/-- Lemma 11. If two functions U and Y of a record and a site satisfy αU + (1-α)KY ≤ Y,
then ΓU ≤ Y. The series for ΓU converges for every U. -/
theorem lemma11 (U Y : Reward)
    (super : ∀ j, (α : ℝ) * U j + (1 - (α : ℝ)) * K Y j ≤ Y j) :
    ∀ j, Summable (fun n : ℕ ↦ (α : ℝ) * (1 - (α : ℝ))^n * (K^[n] U) j) ∧ Γ U j ≤ Y j :=
  fun j ↦ ⟨Gap.gap_summable gapLaw U j, Gap.maximum gapLaw super j⟩

/-- info: 'PaperUpper.lemma11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lemma11

end PaperUpper
