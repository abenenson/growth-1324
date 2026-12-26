import Growth1324.Upper.Rounding.Error.ProjectedProducts

/-! Convert internal integers to the real norm test, keeping the slack in 50-bit units. -/
noncomputable section
namespace Folded.Error
open Finset Signed

/-- One raw slack unit equals 2^20 internal ticks. -/
def units (s : ℤ) : ℝ := (s : ℝ) / 2^50

/-- A quarter of one raw slack unit, in the same real units as the exact residual. -/
def allowance : ℝ := (1/4) / 2^50

def decode (x : ℤ) : ℝ := (x : ℝ) / scale

variable {L : Type} [Fintype L]

/-- Raw sign before squaring, followed by the exact integer energy comparison. -/
def Test (X : L → ℤ) (s : ℤ) : Prop :=
  2^18 ≤ s * 2^20 ∧ (∑ k, X k ^ 2) ≤ (s * 2^20 - 2^18)^2

theorem ratio (s : ℤ) :
    units s = decode (s * 2^20) ∧ allowance = decode (2^18) := by
  norm_num [units, decode, scale, allowance]
  ring

theorem rescale (x : ℝ) (u : ℤ) (h : err x u ≤ 3) :
    |x - decode u| ≤ 3 / scale := by
  unfold err scale at h
  unfold decode scale
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h.1,h.2]

theorem budget (m : ℕ) (hm : m ≤ 174) :
    (m : ℝ) * (3 / scale)^2 ≤ allowance^2 := by
  have hh : (m : ℝ) ≤ 174 := by exact_mod_cast hm
  norm_num [scale, allowance]
  linarith only [hh]

theorem internal (X : L → ℤ) (s : ℤ) (h : Test X s) :
    allowance ≤ units s ∧ energy (fun k => decode (X k)) ≤ (units s - allowance)^2 := by
  rw [(ratio s).1, (ratio s).2]
  constructor
  · unfold decode
    refine div_le_div_of_nonneg_right ?_ (by norm_num [scale] : (0:ℝ) ≤ scale)
    exact_mod_cast h.1
  simp only [energy, decode, ← sub_div, div_pow]
  simp only [div_eq_mul_inv, ← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (sq_nonneg scale))
  exact_mod_cast h.2

/-- Conversion of the fieldwise tick estimate to the full Euclidean error. -/
theorem full_error (hm : Fintype.card L ≤ 174) (x : Vec L) (u : L → ℤ)
    (h : ∀ k, err (x k) (u k) ≤ 3) :
    energy (fun k => x k - decode (u k)) ≤ allowance^2 := by
  exact field_error x (fun k => decode (u k)) _ _ (fun k => rescale _ _ (h k)) (budget _ hm)

variable {I D J : Type} [Fintype D] [Fintype J] [DecidableEq J]

/-- Numerical bridge. The two scan clients derive its tick premise from local bindings. -/
theorem checked (d : Difference J) (H Z : Mat D J) (σ η : Vec J)
    (B : Kernel I) (P : Mat I J) (T : Mat J J) (V : Vec I)
    (h : Guard σ η) (hm : Fintype.card (D ⊕ J) ≤ 174)
    (X : I → D ⊕ J → ℤ) (s : I → ℤ)
    (lower : ∀ i, units (s i) ≤ slack alpha B V i)
    (test : ∀ i, Test (X i) (s i))
    (tick : ∀ i k, err (folded alpha B P T (W d H η Z) i k) (X i k) ≤ 3) :
    Lift d H σ alpha B P T V := by
  apply lift_rounded d H Z σ η alpha B P T V h (fun i k => decode (X i k))
    (fun _ => allowance) (fun i => units (s i)) (fun _ => by norm_num [allowance])
    (fun i => (internal _ _ (test i)).1) lower
  · exact fun i => full_error hm _ (X i) (tick i)
  exact fun i => (internal _ _ (test i)).2

end Folded.Error
