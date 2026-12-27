import Growth1324.Lower.Analytic.Branch.InteriorAnalytic
import Growth1324.Lower.Analytic.Series.Convergence

/-! # Sums over plane forests

Section 5.3 and Appendix D, sums for the convergence. A nonempty plane forest is a first tree and the remaining
forest. So a bound for a sum over the forests with fewer than n vertices gives one for n+1. This applies to the
generating function of the plane forests, and to the weights σ(U) m_s(U), where the first tree contributes at most
the factor 1+s. -/

namespace Tests.Paper.ForestSums
open Domino Domino.Motif.Eight Domino.Motif.Eight.Weights Domino.Checker.Direct.Cuts Finset
noncomputable section

/-- χ(t), the generating function of the plane forests by the number of vertices. -/
def forestGF (t : ℝ) : ℝ := ∑' F : Forest, t^nodes F

theorem layer_sum {g : Forest → ℝ} (hg : ∀ F, 0 ≤ g F) (n : ℕ) :
    ∑ F ∈ layer (n+1), g F ≤ g .nil + ∑ c ∈ layer n, ∑ F ∈ layer n, g (.node c F) := by
  refine (sum_le_sum_of_subset_of_nonneg (layer_upper n) fun F _ _ ↦ hg F).trans (le_of_eq ?_)
  have h : Forest.nil ∉ (layer n ×ˢ layer n).map pair := by simp [pair]
  rw [square,sum_insert h,sum_map,sum_product_right]
  rfl

/-- A solution of 1 + tC² ≤ C bounds the sum of t^|F|. -/
theorem count_bound {t C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C) (h : 1 + t*C^2 ≤ C) (n : ℕ) :
    ∑ F ∈ layer n, t^nodes F ≤ C := by
  induction n with
  | zero => simpa [layer] using hC
  | succ n ih =>
    have a : ∑ F ∈ layer (n+1), t^nodes F ≤
        t^nodes Forest.nil + ∑ c ∈ layer n, ∑ F ∈ layer n, t^nodes (Forest.node c F) :=
      layer_sum (fun F ↦ pow_nonneg ht (nodes F)) n
    have e : ∑ c ∈ layer n, ∑ F ∈ layer n, t^nodes (Forest.node c F) =
        t*((∑ F ∈ layer n, t^nodes F) * ∑ F ∈ layer n, t^nodes F) := by
      rw [sum_mul_sum,mul_sum]
      refine sum_congr rfl fun c _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun F _ ↦ ?_
      rw [nodes]
      ring
    rw [e,show nodes Forest.nil = 0 from rfl,pow_zero] at a
    have b := mul_le_mul_of_nonneg_left
      (mul_le_mul ih ih (sum_nonneg fun F _ ↦ pow_nonneg ht (nodes F)) hC) ht
    rw [sq] at h
    linarith

/-- The same for weights that grow at most by the factor q with each root. -/
theorem weighted_bound {t C q R : ℝ} {w : Forest → ℝ} (ht : 0 ≤ t) (hq : 0 ≤ q) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (count : ∀ n, ∑ F ∈ layer n, t^nodes F ≤ C) (nonneg : ∀ F, 0 ≤ w F) (empty : w .nil = 1)
    (step : ∀ c F, w (.node c F) ≤ q * w F) (h : 1 + t*q*(C*R) ≤ R) (n : ℕ) :
    ∑ F ∈ layer n, t^nodes F * w F ≤ R := by
  have pos (F : Forest) : 0 ≤ t^nodes F * w F := mul_nonneg (pow_nonneg ht _) (nonneg F)
  induction n with
  | zero => simpa [layer] using hR
  | succ n ih =>
    have a : ∑ F ∈ layer (n+1), t^nodes F * w F ≤ t^nodes Forest.nil * w .nil +
        ∑ c ∈ layer n, ∑ F ∈ layer n, t^nodes (Forest.node c F) * w (.node c F) := layer_sum pos n
    have e : ∑ c ∈ layer n, ∑ F ∈ layer n, t^nodes (Forest.node c F) * w (.node c F) ≤
        t*q*((∑ F ∈ layer n, t^nodes F) * ∑ F ∈ layer n, t^nodes F * w F) := by
      rw [sum_mul_sum,mul_sum]
      refine sum_le_sum fun c _ ↦ ?_
      rw [mul_sum]
      refine sum_le_sum fun F _ ↦ ?_
      rw [nodes]
      refine (mul_le_mul_of_nonneg_left (step c F) (pow_nonneg ht _)).trans_eq ?_
      ring
    rw [show nodes Forest.nil = 0 from rfl,pow_zero,empty,mul_one] at a
    have b := mul_le_mul_of_nonneg_left
      (mul_le_mul (count n) ih (sum_nonneg fun F _ ↦ pos F) hC) (mul_nonneg ht hq)
    linarith

/-- A common bound for the sums by the number of vertices gives the convergence and bounds the whole sum. -/
theorem whole_sum {g : Forest → ℝ} {R : ℝ} (hg : ∀ F, 0 ≤ g F) (h : ∀ n, ∑ F ∈ layer n, g F ≤ R) :
    Summable g ∧ ∑' F, g F ≤ R := by
  have part (u : Finset Forest) : ∑ F ∈ u, g F ≤ R := by
    have sub : u ⊆ layer (u.sup nodes + 1) :=
      fun F hF ↦ mem_layer.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := nodes) hF))
    exact (sum_le_sum_of_subset_of_nonneg sub fun F _ _ ↦ hg F).trans (h _)
  exact ⟨summable_of_sum_le hg part,Real.tsum_le_of_sum_le hg part⟩

/-- For 0 ≤ t ≤ 1/5 the series χ(t) converges, and χ(t) < 1.39. -/
theorem forestGF_bound {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (1/5)) :
    Summable (fun F : Forest ↦ t^nodes F) ∧ forestGF t < 139/100 := by
  have h := whole_sum (fun F ↦ pow_nonneg ht.1 (nodes F))
    (count_bound (C := 691/500) ht.1 (by norm_num) (by linarith [ht.2]))
  exact ⟨h.1,h.2.trans_lt (by norm_num)⟩

theorem mass_le_one (F : Forest) : mass F ≤ 1 := by
  induction F with
  | nil => exact le_rfl
  | node c F hc hF =>
    exact (mul_le_of_le_one_left (mass_pos F).le
      ((mul_le_of_le_one_left (mass_pos c).le (price_range c).2).trans hc)).trans hF

/-- The factor of m_s for one root lies between 0 and 1+s. -/
theorem factor_range {s : ℝ} (hs : 0 ≤ s) (c : Forest) :
    0 ≤ chosen.factor s c ∧ chosen.factor s c ≤ 1+s := by
  have b : chosen.basic c ≤ chosen.x := by
    unfold Weights.basic
    split_ifs <;> norm_num [chosen]
  have r : chosen.basic c / chosen.x ≤ 1 := (div_le_one x_pos).mpr b
  have u := mul_le_mul_of_nonneg_right r hs
  rw [one_mul] at u
  exact ⟨add_nonneg zero_le_one (mul_nonneg (slope c).le hs),add_le_add le_rfl u⟩

theorem weight_nonneg {s : ℝ} (hs : 0 ≤ s) (F : Forest) : 0 ≤ mass F * chosen.marker s F :=
  mul_nonneg (mass_pos F).le (zero_le_one.trans (marker_mono hs le_rfl F).1)

theorem weight_step {s : ℝ} (hs : 0 ≤ s) (c F : Forest) :
    mass (.node c F) * chosen.marker s (.node c F) ≤ (1+s) * (mass F * chosen.marker s F) := by
  have a : chosen.price c * mass c ≤ 1 :=
    (mul_le_of_le_one_left (mass_pos c).le (price_range c).2).trans (mass_le_one c)
  have b := mul_le_mul a (factor_range hs c).2 (factor_range hs c).1 zero_le_one
  have d := mul_le_mul_of_nonneg_right b (weight_nonneg hs F)
  rw [Motif.Eight.mass,marker]
  refine le_trans (le_of_eq ?_) (d.trans (le_of_eq ?_)) <;> ring

/-- For 0 ≤ s ≤ 1 the sum of t^|U| σ(U) m_s(U) converges at t = 6/25, beyond the point 1/5. -/
theorem wide_sum {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    Summable (fun F : Forest ↦ (6/25:ℝ)^nodes F * (mass F * chosen.marker s F)) := by
  have t : (0:ℝ) ≤ 6/25 := by norm_num
  have count := count_bound (C := 5/3) t (by norm_num) (by norm_num)
  have step (c F : Forest) :
      mass (.node c F) * chosen.marker s (.node c F) ≤ 2 * (mass F * chosen.marker s F) :=
    (weight_step hs c F).trans (mul_le_mul_of_nonneg_right (by linarith) (weight_nonneg hs F))
  exact (whole_sum (fun F ↦ mul_nonneg (pow_nonneg t _) (weight_nonneg hs F))
    (weighted_bound (w := fun F ↦ mass F * chosen.marker s F) (q := 2) (C := 5/3) (R := 5)
      t (by norm_num) (by norm_num) (by norm_num) count (weight_nonneg hs)
      (by simp [Motif.Eight.mass,marker]) step (by norm_num))).1

/-- As a function of t this sum is analytic for |t| < 6/25. -/
theorem analytic_sum {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : |t| < 6/25) :
    AnalyticAt ℝ (fun t ↦ ∑' F : Forest, mass F * chosen.marker s F * t^nodes F) t := by
  have h : Summable (fun F : Forest ↦ |mass F * chosen.marker s F| * (6/25:ℝ)^nodes F) := by
    refine (wide_sum hs hs').congr fun F ↦ ?_
    rw [abs_of_nonneg (weight_nonneg hs F),mul_comm]
  exact analytic_weighted_sum (F := fun (F : Forest) (y : ℝ) ↦ y^nodes F)
    (g := fun F ↦ mass F * chosen.marker s F) (r := 1)
    (fun F ↦ Power.identity.pow (nodes F)) (by norm_num) h ht

/-- info: 'Tests.Paper.ForestSums.forestGF_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms forestGF_bound

/-- info: 'Tests.Paper.ForestSums.analytic_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms analytic_sum

end
end Tests.Paper.ForestSums
