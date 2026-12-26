module

public import Growth1324.Lower.Analytic.Slope.Test.IntegerTest

/-! # Signed rate ratios by directed integer division -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station Set
noncomputable section

open Spatial Finset Saddle
set_option maxHeartbeats 450000

abbrev LogCell := Compact.Cell 20

def ratioGuard (a b : ℤ) := decide (0 < a ∧ 0 < b ∧ 4*|a-b| ≤ a+b)

def quotientCell (a b : ℤ) : LogCell :=
  ⟨a*10^20/b,-(-(a*10^20)/b),decide (0 < b)⟩

theorem quotientBound (a b : ℤ) (hb : 0 < b) :
    Bound (quotientCell a b) ((a:ℝ)/b) := by
  have p : (0:ℝ) < b := by exact_mod_cast hb
  refine ⟨decide_eq_true hb,?_⟩
  have l := Box.floor_le (a*10^20) b hb
  have u := Box.ceil_ge (a*10^20) b hb
  rw [Compact.Cell.Holds,div_mul_eq_mul_div,le_div_iff₀ p,div_le_iff₀ p]
  simp only [quotientCell,Compact.scale,Int.cast_mul] at l u ⊢
  exact ⟨l,u⟩

def logTerm (a b : ℤ) (i : ℕ) : LogCell :=
  quotientCell (2*(a-b)^(2*i+1)) ((2*(i:ℤ)+1)*(a+b)^(2*i+1))

def logCore (a b : ℤ) := collect (range 18) (logTerm a b)
def logTicks (a b : ℤ) : LogCell :=
  logCore a b + ⟨-1,1,ratioGuard a b⟩

def logArg (a b : ℤ) : ℝ := ((a:ℝ)-b)/(a+b)

theorem logPolynomial (a b : ℤ) (h : 0 < a+b) :
    Bound (logCore a b)
      (2 * ∑ i ∈ range 18, logArg a b^(2*i+1)/(2*(i:ℝ)+1)) := by
  rw [mul_sum]
  apply collectBound
  intro i _
  unfold logTerm
  have t := quotientBound (2*(a-b)^(2*i+1)) ((2*(i:ℤ)+1)*(a+b)^(2*i+1)) (by positivity)
  push_cast at t
  convert t using 1
  rw [logArg,div_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem logRemainder {x q : ℝ} (h : |x| ≤ 1/4) (e : q = (1+x)/(1-x)) :
    |Real.log q - 2*(∑ i ∈ range 18, x^(2*i+1)/(2*(i:ℝ)+1))| ≤ 1/10^20 := by
  have u := Real.sum_range_sub_log_div_le (show |x| < 1 by linarith) 18
  have s : x^2 ≤ (1/4:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h 2
  have d : 0 < 1-x^2 := by linarith
  have w : |x|^(2*18+1)/(1-x^2) ≤ 1/(2*10^20) := by
    rw [div_le_iff₀ d]
    exact (pow_le_pow_left₀ (abs_nonneg x) h 37).trans (by linarith only [s])
  rw [e,abs_le]
  constructor <;> linarith only [(abs_le.mp (u.trans w)).1,(abs_le.mp (u.trans w)).2]
/-- When the positive rates pass the ratio guard, `logTicks` encloses the real logarithm of their ratio. -/
theorem logSound {a b : ℤ} (ok : ratioGuard a b = true) :
    Bound (logTicks a b) (Real.log ((a:ℝ)/b)) := by
  have g := ok
  simp only [ratioGuard,decide_eq_true_eq] at g
  obtain ⟨u,v,h⟩ := g
  have p : (0:ℝ) < a := by exact_mod_cast u
  have q : (0:ℝ) < b := by exact_mod_cast v
  have d := add_pos p q
  have l : 4*|(a:ℝ)-b| ≤ a+b := by exact_mod_cast h
  have sm : |logArg a b| ≤ 1/4 := by
    rw [logArg,abs_div,abs_of_pos d,div_le_iff₀ d]
    linarith only [l]
  have e : (a:ℝ)/b = (1+logArg a b)/(1-logArg a b) := by
    have nz : 1-logArg a b ≠ 0 := by linarith only [(abs_le.mp sm).2]
    rw [eq_div_iff nz,logArg]
    field_simp
    ring
  let r : ℝ := 2 * ∑ i ∈ range 18, logArg a b^(2*i+1)/(2*(i:ℝ)+1)
  have rem : |Real.log ((a:ℝ)/b) - r| ≤ 1/10^20 := logRemainder sm e
  have tail : Bound (⟨-1,1,ratioGuard a b⟩ : LogCell) (Real.log ((a:ℝ)/b) - r) := by
    refine ⟨ok,?_⟩
    norm_num [Compact.Cell.Holds,Compact.scale]
    constructor <;> linarith only [(abs_le.mp rem).1,(abs_le.mp rem).2]
  have s : Bound (logCore a b) r := logPolynomial a b (add_pos u v)
  have z := s.add tail
  rw [add_comm r,sub_add_cancel] at z
  exact z

end
end Domino.Motif.Eight.Trajectory
