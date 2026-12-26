module

public import Growth1324.Shared.Count
public import Mathlib.Analysis.SpecificLimits.Normed
public import Growth1324.Shared.Bridges
public import Growth1324.Shared.Limit

/-! # The radius of convergence of the generating function -/
@[expose] public section
namespace SeriesRadius
open StanleyWilf Filter Topology
noncomputable section

/-- Growth constant of the actual permutation counts. -/
def L : ℝ := limUnder atTop root

/-- Reciprocal of the growth constant. -/
def R : ℝ := L⁻¹

/-- Convergence for every t with 0 < t < r. This condition alone does not require 0 < r. -/
def Inside (r : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t < r → Summable (fun n : ℕ ↦ (count n : ℝ) * t ^ n)

private theorem term_eq {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    (count n : ℝ) * t ^ n = (root n * t) ^ n := by
  rw [mul_pow, root, one_div, Real.rpow_inv_natCast_pow (by positivity) hn]

/-- A positive limit identifies the interval of convergence below R. -/
theorem inside_of_limit (h : Tendsto root atTop (𝓝 L)) (hp : 0 < L) : Inside R := by
  intro t ht hr
  have lt : L * t < 1 := by
    rw [R, ← one_div, lt_div_iff₀ hp, mul_comm] at hr
    exact hr
  obtain ⟨b,hb,hb'⟩ := exists_between lt
  have bpos : 0 < b := (mul_pos hp ht).trans hb
  apply Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one bpos.le hb')
  filter_upwards [(h.mul_const t).eventually (gt_mem_nhds hb), eventually_ne_atTop 0]
    with n hnt hn
  rw [Real.norm_of_nonneg (by positivity), term_eq hn]
  exact pow_le_pow_left₀ (mul_nonneg (by unfold root; positivity) ht.le) hnt.le _

/-- Beyond R even the individual terms go to infinity. -/
theorem outside_of_limit (h : Tendsto root atTop (𝓝 L)) (hp : 0 < L)
    {t : ℝ} (ht : R < t) :
    Tendsto (fun n : ℕ ↦ (count n : ℝ) * t ^ n) atTop atTop := by
  have lt : 1 < L * t := by
    rw [R, ← one_div, div_lt_iff₀ hp, mul_comm] at ht
    exact ht
  obtain ⟨b,hb,hb'⟩ := exists_between lt
  refine tendsto_atTop_mono' atTop ?_ (tendsto_pow_atTop_atTop_of_one_lt hb)
  filter_upwards [(h.mul_const t).eventually (lt_mem_nhds hb'), eventually_ne_atTop 0]
    with n hnt hn
  rw [term_eq hn]
  exact pow_le_pow_left₀ (by linarith) hnt.le _

end
end SeriesRadius

end

/-! # The growth rate exists, and it determines the radius of convergence

Nothing in this file assumes a bound on the growth rate.
-/

public section

open Filter Topology

namespace Growth1324

/-! ## Existence of the limit -/

theorem a_eq_avCount (n : ℕ) : a n = Domino.avCount n :=
  (Nat.card_congr (Equiv.subtypeEquivRight avoids_iff)).trans Fintype.card_eq_nat_card.symm

theorem roots_eq_domino : (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (n : ℝ))) = Domino.root := by
  funext n
  rw [a_eq_avCount,Domino.root]

/-- The numbers `a n ^ (1 / n)` converge. -/
theorem exists_limit :
    ∃ L : ℝ, Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) :=
  ⟨Domino.stanleyWilf1324,roots_eq_domino ▸ Domino.tendsto_ordinary⟩

variable {L : ℝ} (lim : Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L))
include lim

/-- Every root is at most the limit, that is, `a n ^ (1 / n) ≤ L` for every `n`. -/
theorem root_le_limit (n : ℕ) : (a n : ℝ) ^ (1 / (n : ℝ)) ≤ L := by
  rw [roots_eq_domino] at lim
  rw [tendsto_nhds_unique lim Domino.tendsto_ordinary]
  exact (congrFun roots_eq_domino n).trans_le (Domino.root_le_growth n)

/-- The limit is greater than 1, because there are two permutations of two elements. -/
theorem one_lt_limit : 1 < L := by
  rw [roots_eq_domino] at lim
  rw [tendsto_nhds_unique lim Domino.tendsto_ordinary]
  exact Domino.one_lt_growth

theorem limit_pos : 0 < L := zero_lt_one.trans (one_lt_limit lim)

/-! ## The root test -/

theorem limit_eq : SeriesRadius.L = L := by
  rw [roots_eq] at lim
  exact lim.limUnder_eq

theorem roots_tendsto : Tendsto StanleyWilf.root atTop (𝓝 SeriesRadius.L) := by
  rw [limit_eq lim,← roots_eq]
  exact lim

theorem radius_eq : SeriesRadius.R = 1 / L := by
  rw [SeriesRadius.R,limit_eq lim,one_div]

/-- The series `∑ a n * t ^ n` converges for `0 < t < 1 / L`. -/
theorem summable_of_lt {t : ℝ} (pos : 0 < t) (lt : t < 1 / L) :
    Summable fun n : ℕ ↦ (a n : ℝ) * t ^ n := by
  have hp : 0 < SeriesRadius.L := (limit_eq lim).symm ▸ limit_pos lim
  simp only [a_eq_count]
  exact SeriesRadius.inside_of_limit (roots_tendsto lim) hp t pos
    ((radius_eq lim).symm ▸ lt)

/-- The series `∑ a n * t ^ n` diverges for `t > 1 / L`. Its terms tend to infinity. -/
theorem not_summable_of_gt {t : ℝ} (gt : 1 / L < t) :
    ¬ Summable fun n : ℕ ↦ (a n : ℝ) * t ^ n := by
  have hp : 0 < SeriesRadius.L := (limit_eq lim).symm ▸ limit_pos lim
  simp only [a_eq_count]
  exact fun s ↦ not_tendsto_nhds_of_tendsto_atTop
    (SeriesRadius.outside_of_limit (roots_tendsto lim) hp ((radius_eq lim).symm ▸ gt)) 0
    s.tendsto_atTop_zero

end Growth1324
