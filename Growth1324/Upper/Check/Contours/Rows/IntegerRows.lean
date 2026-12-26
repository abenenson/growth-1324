import Growth1324.Upper.Rounding.Order.SignedLiterals
import Growth1324.Upper.Prices.Letters.LetterRows

/-! Exact integer comparisons for the contour certificate. -/
namespace ContourBinding
open Packed

abbrev U : ℕ := 2^40
abbrev A : ℕ := 424128020
def N : ℕ := 1000 * Q^2
def D : ℕ := 11999 * A * (Q-A)
def y : ℚ := (N : ℚ) / D

theorem constants :
    0 < Folded.Error.alpha ∧ Folded.Error.alpha ≤ 1 ∧ 0 < y ∧
    (1-Folded.Error.alpha)*y < 1 ∧
    Folded.Error.alpha*(1-Folded.Error.alpha)*y = 1000/11999 := by
  norm_num [Folded.Error.alpha, y, N, D, A, Q]

def closeOK (q g gc : ℕ) : Bool := decide (Q * gc ≤ (Q-q) * g)

def plainOK (q g hs gp hp : ℕ) : Bool :=
  decide (N * Q * hp * gp ≤ D * q * hs * g)

def lapseOK (q₀ q g hs gp hp ho : ℕ) : Bool :=
  decide (N * Q * hp * gp * (ho * Q) ≤ D * q * hs * g * ((Q-q₀) * U))

theorem complement {q : ℕ} (h : q < Q) :
    1 - (q : ℚ) / Q = ((Q-q : ℕ) : ℚ) / Q := by
  rw [one_sub_div (by norm_num [Q]),Nat.cast_sub h.le]

variable {r : ℕ} (hr : 0 < r)
include hr

theorem close_iff {q : ℕ} (hq : q < Q) (g gc : ℕ) :
    closeOK q g gc = true ↔ (gc : ℚ) / r ≤ (1 - (q : ℚ) / Q) * ((g : ℚ) / r) := by
  have pr : 0 < (r : ℚ) := by exact_mod_cast hr
  have pq : 0 < (Q : ℚ) := by norm_num [Q]
  rw [closeOK, decide_eq_true_eq, ← Nat.cast_le (α := ℚ), complement hq,
    div_mul_div_comm, div_le_div_iff₀ pr (mul_pos pq pr)]
  rw [← mul_le_mul_iff_right₀ pr]
  simp only [Nat.cast_mul]
  ring_nf

theorem plain_iff (q g hs gp hp : ℕ) :
    plainOK q g hs gp hp = true ↔
      y * ((hp : ℚ) / U) * ((gp : ℚ) / r) ≤
        (q : ℚ) / Q * ((hs : ℚ) / U) * ((g : ℚ) / r) := by
  have pr : 0 < (r : ℚ) := by exact_mod_cast hr
  have pu : 0 < (U : ℚ) := by norm_num [U]
  have pq : 0 < (Q : ℚ) := by norm_num [Q]
  have pd : 0 < (D : ℚ) := by norm_num [D,A,Q]
  rw [plainOK, decide_eq_true_eq, ← Nat.cast_le (α := ℚ), y]
  simp only [div_mul_div_comm,Nat.cast_mul]
  rw [div_le_div_iff₀ (mul_pos (mul_pos pd pu) pr) (mul_pos (mul_pos pq pu) pr)]
  rw [← mul_le_mul_iff_right₀ (mul_pos pu pr)]
  ring_nf

theorem lapse_iff {q₀ : ℕ} (h₀ : q₀ < Q) (q g hs gp hp ho : ℕ) :
    lapseOK q₀ q g hs gp hp ho = true ↔
      y * ((ho : ℚ) / U) * ((hp : ℚ) / U) * ((gp : ℚ) / r) ≤
        (1 - (q₀ : ℚ) / Q) * ((q : ℚ) / Q) * ((hs : ℚ) / U) * ((g : ℚ) / r) := by
  have pr : 0 < (r : ℚ) := by exact_mod_cast hr
  have pu : 0 < (U : ℚ) := by norm_num [U]
  have pq : 0 < (Q : ℚ) := by norm_num [Q]
  have pd : 0 < (D : ℚ) := by norm_num [D,A,Q]
  rw [lapseOK, decide_eq_true_eq, ← Nat.cast_le (α := ℚ), y, complement h₀]
  simp only [div_mul_div_comm,Nat.cast_mul]
  rw [div_le_div_iff₀ (mul_pos (mul_pos (mul_pos pd pu) pu) pr)
    (mul_pos (mul_pos (mul_pos pq pq) pu) pr)]
  rw [← mul_le_mul_iff_right₀ (mul_pos pu pr)]
  ring_nf

end ContourBinding
