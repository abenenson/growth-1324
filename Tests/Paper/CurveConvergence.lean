import Tests.Paper.TurningCurve
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Section 5.3, absolute convergence on the curve with powers of 1 + n

The functions `θ` and `y₀` are those of `lemma22_curve`. -/
namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct.Cuts
open Set
noncomputable section

/-- The number n = |T| + |U| of a pair. -/
def total (p : Forest × Forest) : ℕ := nodes p.1 + nodes p.2

/-- For y < y' < y₀ the numbers (1+n)^k (θ(y)/θ(y'))ⁿ are bounded. -/
theorem power_bounded (k : ℕ) {q : ℝ} (pos : 0 < q) (lt : q < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (1 + n : ℝ)^k * q^n ≤ C := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_pos pos]
  obtain ⟨C,hC⟩ :=
    (summable_pow_mul_geometric_of_norm_lt_one k hq).tendsto_atTop_zero.bddAbove_range
  have bound (n : ℕ) : (1 + n : ℝ)^k * q^n ≤ C / q := by
    have h : ((n+1 : ℕ) : ℝ)^k * q^(n+1) ≤ C := hC (mem_range_self (n+1))
    rw [le_div_iff₀ pos]
    refine le_trans (le_of_eq ?_) h
    push_cast
    ring
  refine ⟨C / q,le_trans ?_ (bound 0),bound⟩
  positivity

/-- The sum for 𝓕(y,θ(y)) converges also after multiplication with (1+n)^k. -/
theorem convergence_with_power (k : ℕ) {y : ℝ} (hy : y ∈ Ioo 0 y₀) :
    Summable fun p ↦ (1 + total p : ℝ)^k * pairTerm (θ y) (fun _ ↦ 1) (mₛ y) p := by
  obtain ⟨y',l,u⟩ := exists_between hy.2
  have hy' : y' ∈ Ioo 0 y₀ := ⟨hy.1.trans l,u⟩
  have tx := θ_pos (Ioo_subset_Ioc_self hy)
  have ty := θ_pos (Ioo_subset_Ioc_self hy')
  have lt : θ y < θ y' := turn.regular.strict hy hy' l
  obtain ⟨C,hC,bound⟩ := power_bounded k (div_pos tx ty) ((div_lt_one ty).mpr lt)
  have mark (U : Forest) : 0 ≤ mₛ y U ∧ mₛ y U ≤ mₛ y' U := by
    have m := Eight.marker_mono hy.1.le l.le U
    rw [mₛ_eq,mₛ_eq]
    exact ⟨zero_le_one.trans m.1,m.2⟩
  refine Summable.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_)
    ((curve_series (Ioo_subset_Ioc_self hy')).summable.mul_left C)
  · exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg
      (pow_nonneg tx.le _) (ω_nonneg _ _)) zero_le_one) (mark p.2).1)
  have w := ω_nonneg p.1 p.2
  have pw : θ y^total p = (θ y / θ y')^total p * θ y'^total p := by
    rw [← mul_pow,div_mul_cancel₀ _ ty.ne']
  calc
    _ ≤ (1 + total p : ℝ)^k * (θ y^total p * ω p.1 p.2 * 1 * mₛ y' p.2) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mark p.2).2 ?_)
        (by positivity)
      exact mul_nonneg (mul_nonneg (pow_nonneg tx.le _) w) zero_le_one
    _ = ((1 + total p : ℝ)^k * (θ y / θ y')^total p) *
        (θ y'^total p * ω p.1 p.2 * 1 * mₛ y' p.2) := by
      rw [pw]
      ring
    _ ≤ C * (θ y'^total p * ω p.1 p.2 * 1 * mₛ y' p.2) := by
      refine mul_le_mul_of_nonneg_right (bound _) ?_
      exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg ty.le _) w) zero_le_one)
        ((mark p.2).1.trans (mark p.2).2)

/-- All sums A_𝐗(M) of the paper with |𝐗(T)| ≤ 𝖼(1+|T|) and |M(U)| ≤ m_y(U) converge absolutely
for t = θ(y) with y < y₀, also after multiplication with (1+n)^k. -/
theorem curve_convergence (k : ℕ) {y c : ℝ} (hy : y ∈ Ioo 0 y₀) {X M : Forest → ℝ}
    (hX : ∀ T, |X T| ≤ c * (1 + nodes T)) (hM : ∀ U, |M U| ≤ mₛ y U) :
    Summable fun p ↦ |(1 + total p : ℝ)^k * pairTerm (θ y) X M p| := by
  have hc : 0 ≤ c := by simpa [nodes] using (abs_nonneg _).trans (hX .nil)
  have tx := θ_pos (Ioo_subset_Ioc_self hy)
  refine Summable.of_nonneg_of_le (fun p ↦ abs_nonneg _) (fun p ↦ ?_)
    ((convergence_with_power (k+1) hy).mul_left c)
  have w := mul_nonneg (pow_nonneg tx.le (total p)) (ω_nonneg p.1 p.2)
  have x : |X p.1| ≤ c * (1 + total p) := by
    refine (hX p.1).trans (mul_le_mul_of_nonneg_left ?_ hc)
    have : (nodes p.1 : ℝ) ≤ total p := Nat.cast_le.mpr (Nat.le_add_right _ _)
    linarith
  have e : |(1 + total p : ℝ)^k * pairTerm (θ y) X M p| =
      (1 + total p : ℝ)^k * (θ y^total p * ω p.1 p.2 * |X p.1| * |M p.2|) := by
    change |(1 + total p : ℝ)^k * (θ y^total p * ω p.1 p.2 * X p.1 * M p.2)| = _
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg w,abs_of_nonneg (by positivity)]
  rw [e]
  calc
    _ ≤ (1 + total p : ℝ)^k *
        (θ y^total p * ω p.1 p.2 * (c * (1 + total p)) * mₛ y p.2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left x w) (hM p.2) (abs_nonneg _)
        (mul_nonneg w (by positivity))
    _ = c * ((1 + total p : ℝ)^(k+1) * (θ y^total p * ω p.1 p.2 * 1 * mₛ y p.2)) := by ring

/-- |μ(T*)| is at most a constant times 1 + |T|. -/
theorem statistic_linear (c : ℝ) : ∃ K : ℝ, ∀ T : Forest, |μ c T.mirror| ≤ K * (1 + nodes T) := by
  obtain ⟨K,hK,b⟩ := Eight.mark_bound law c
  refine ⟨K,fun T ↦ ?_⟩
  rw [μ_mirror]
  refine (b (T,.nil)).trans (mul_le_mul_of_nonneg_left ?_ hK)
  simp [Motif.size,nodes]

/-- The series of (S3) converges absolutely for t = θ(y) with y < y₀. -/
theorem slope_series_converges (c : ℝ) {y : ℝ} (hy : y ∈ Ioo 0 y₀) :
    Summable fun p ↦ |pairTerm (θ y) (fun T ↦ μ c T.mirror) (fun _ ↦ 1) p| := by
  obtain ⟨K,hK⟩ := statistic_linear c
  have h := curve_convergence 0 hy hK (M := fun _ ↦ 1) fun U ↦ by
    rw [abs_one,mₛ_eq]
    exact (Eight.marker_mono hy.1.le le_rfl U).1
  simpa only [pow_zero,one_mul] using h

/-- info: 'PaperLower.convergence_with_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms convergence_with_power
/-- info: 'PaperLower.curve_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms curve_convergence
/-- info: 'PaperLower.slope_series_converges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms slope_series_converges

end
end PaperLower
