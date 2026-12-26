module

public import Growth1324.Lower.Analytic.Shuffles.Convolution
public import Growth1324.Lower.Analytic.Series.ForestSeries

/-! # Finite slices and their signed sums

Each linear map here has finite support. The passage to infinite
sums uses explicit summability of the particular observables involved.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Checker.Direct.Cuts Forest Weights Finset
noncomputable section

variable (N : Forest → Forest → ℕ) (G : Obs) (t : ℝ)

def slice (n : ℕ) : Input :=
  ∑ i ∈ range (n+1), ∑ f ∈ degree i,
    (t ^ n * mass f.mirror * G f) • row N f (n-i)

theorem slice_apply (n : ℕ) (M : Obs) :
    slice N G t n M = t ^ n * ∑ i ∈ range (n+1), table N i (n-i) G M := by
  simp only [slice, table, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    mul_sum, mul_assoc]

theorem slice_zero (M : Obs) :
    slice allCount G t 0 M = slice blueCount G t 0 M := by
  simp only [slice_apply, Nat.zero_sub, table, row_zero]

theorem slice_succ (n : ℕ) (M : Obs) :
    slice allCount G t (n+1) M = slice blueCount G t (n+1) M +
      slice allCount G t n (chosen.step t M) := by
  have e : chosen.step t M = t • chosen.step 1 M := by
    funext R
    change t * chosen.insert R M = t * (1 * chosen.insert R M)
    rw [one_mul]
  have a : table allCount (n+1) 0 G M = table blueCount (n+1) 0 G M := by
    simp only [table, row_zero]
  rw [e, map_smul, smul_eq_mul, slice_apply, slice_apply, slice_apply,
    sum_range_succ, sum_range_succ _ (n+1), Nat.sub_self, a, ← mul_assoc, ← pow_succ',
    ← mul_add, add_right_comm _ _ (∑ i ∈ range (n+1),
      table allCount i (n-i) G (chosen.step 1 M)), ← sum_add_distrib]
  congr 2
  exact sum_congr rfl fun i hi ↦ by
    rw [show n+1-i = n-i+1 by rw [mem_range] at hi; omega, table_red]

theorem marked_slice (n : ℕ) (M : Obs) :
    slice allCount G t n M =
      ∑ p ∈ pairs n, t ^ size p * reference p * G p.1 * M p.2.mirror := by
  rw [slice_apply, pairs_product]
  simp only [table, row_apply, mul_sum]
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun a ha ↦ ?_
  rw [mem_range] at hi
  rw [degree_iff] at ha
  refine sum_bij (fun R _ ↦ R.mirror) ?_ ?_ ?_ ?_
  · intro R hR
    simpa [degree_iff, nodes_mirror] using hR
  · intro R _ S _ eq
    simpa using congrArg Forest.mirror eq
  · intro R hR
    exact ⟨_, by simpa [degree_iff, nodes_mirror] using hR, Forest.mirror_mirror R⟩
  intro R hR
  rw [degree_iff] at hR
  simp only [reference, allCount_eq, mirror_mirror, size, nodes_mirror,
    show nodes a + nodes R = n by omega]
  ring

def total (M : Obs) := ∑' n, slice N G t n M

def Sums (M : Obs) := Summable (fun n ↦ slice N G t n M)

theorem slice_sum {M : Obs} {A : ℝ}
    (h : HasSum (fun p ↦ t ^ size p * reference p * G p.1 * M p.2.mirror) A) :
    HasSum (fun n ↦ slice allCount G t n M) A := by
  apply (h.tsum_fiberwise size).congr_fun
  intro n
  have e : size ⁻¹' {n} = (pairs n : Set Pair) := by
    ext p
    exact (mem_pairs n p).symm
  rw [e, marked_slice]
  exact (Finset.tsum_subtype (pairs n) _).symm

theorem sum_red {M : Obs} (h : Sums allCount G t M)
    (k : Sums allCount G t (chosen.step t M)) :
    HasSum (fun n ↦ slice blueCount G t n M)
      (total allCount G t M - total allCount G t (chosen.step t M)) := by
  rw [← hasSum_nat_add_iff' 1, sum_range_one, ← slice_zero, sub_right_comm]
  have hs := (hasSum_nat_add_iff' 1).mpr (Summable.hasSum h)
  rw [sum_range_one] at hs
  apply (hs.sub (Summable.hasSum k)).congr_fun
  intro n
  rw [slice_succ, add_sub_cancel_right]

theorem total_red {M : Obs} (h : Sums allCount G t M)
    (k : Sums allCount G t (chosen.step t M)) :
    total allCount G t M = total blueCount G t M + total allCount G t (chosen.step t M) := by
  exact (sub_eq_iff_eq_add.mp (sum_red G t h k).tsum_eq.symm)

variable {N G t}

theorem Sums.add {M L : Obs} (h : Sums N G t M) (k : Sums N G t L) :
    Sums N G t (M + L) := by
  simpa only [Sums, map_add] using (Summable.add h k)

theorem Sums.sub {M L : Obs} (h : Sums N G t M) (k : Sums N G t L) :
    Sums N G t (M - L) := by
  simpa only [Sums, map_sub] using (Summable.sub h k)

theorem Sums.smul {M : Obs} (h : Sums N G t M) (a : ℝ) :
    Sums N G t (a • M) := by
  simpa only [Sums, map_smul, smul_eq_mul] using (Summable.mul_left a h)

theorem Regular.slices {T Y : ℝ → ℝ} {x w : ℝ}
    (h : Regular T Y w) (hg : LinearWeight G) (hx : x ∈ Set.Ioo 0 w)
    {M : Obs} (hm : ∀ p, |M p| ≤ chosen.marker x p) :
    Sums allCount G (T x) M := by
  exact (slice_sum G (T x) (h.dominated hg hx hm).hasSum).summable

theorem strip_too_long {r p : Forest} (s : ℝ) (h : nodes p < nodes r) :
    chosen.strip s r p = 0 := by
  induction p with
  | nil => rfl
  | node c f _ ih =>
    have e : node c f ≠ r := fun eq ↦ h.ne (congrArg nodes eq)
    rw [nodes] at h
    simp only [strip, iso, ite_eq_right e, ih (by omega), mul_zero, add_zero]

theorem strip_bound {x : ℝ} (hx : 0 ≤ x) (r p : Forest) :
    |chosen.strip x r p| ≤ chosen.marker x p := by
  induction p with
  | nil => simp [strip, marker]
  | node c f _ ih =>
    rw [strip, iso]
    split
    · rename_i e
      have k : nodes f < nodes r := by rw [← e, nodes]; omega
      rw [strip_too_long x k, mul_zero, add_zero, abs_one]
      exact (marker_mono hx le_rfl _).1
    · have k : 0 ≤ chosen.factor x c :=
        add_nonneg zero_le_one (mul_nonneg (slope c).le hx)
      rw [zero_add, abs_mul, abs_of_nonneg k, marker]
      exact mul_le_mul_of_nonneg_left ih k

theorem small_marker {x s : ℝ} (hs : 0 ≤ s) (hx : s ≤ x) (p : Forest) :
    |chosen.marker s p| ≤ chosen.marker x p := by
  obtain ⟨l,u⟩ := marker_mono hs hx p
  rwa [abs_of_nonneg (zero_le_one.trans l)]

theorem small_strip {x s : ℝ} (hs : 0 ≤ s) (hx : s ≤ x) (r p : Forest) :
    |chosen.strip s r p| ≤ chosen.marker x p := by
  exact (strip_bound hs r p).trans (marker_mono hs hx p).2

theorem Sums.hasSum {M : Obs} (h : Sums N G t M) :
    HasSum (fun n ↦ slice N G t n M) (total N G t M) := by
  exact Summable.hasSum h

theorem small_iso {x : ℝ} (hx : 0 ≤ x) (r p : Forest) :
    |iso r p| ≤ chosen.marker x p := by
  refine le_trans ?_ (marker_mono hx le_rfl p).1
  unfold iso
  split <;> simp

theorem total_smul (a : ℝ) (M : Obs) :
    total N G t (a • M) = a * total N G t M := by
  simp only [total, map_smul, smul_eq_mul, tsum_mul_left]
/-- For a regular interior point, a blue weight of at most linear growth and a red observable dominated by the marker, the pair sum with reflected red input equals `total`. -/
theorem Regular.total_pair {T Y : ℝ → ℝ} {x w : ℝ}
    (h : Regular T Y w) (hg : LinearWeight G) (hx : x ∈ Set.Ioo 0 w)
    {M : Obs} (hm : ∀ p, |M p| ≤ chosen.marker x p) :
    HasSum (fun p ↦ T x ^ size p * reference p * G p.1 * M p.2.mirror)
      (total allCount G (T x) M) := by
  have e := (h.dominated hg hx hm).hasSum
  rw [show total allCount G (T x) M = _ from (slice_sum G (T x) e).tsum_eq]
  exact e

end
end Domino.Motif.Eight
