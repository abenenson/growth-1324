module

public import Growth1324.Lower.Analytic.Slope.Sum.Pages.OnePage
public import Growth1324.Lower.Analytic.Slope.Sum.Half.FromPages

/-! # One logarithm of a rate ratio as a natural number

For a distance `D` and a positive sum `s` of two rates with `16*D ≤ s`, `logN D s` is the
integer part of `2^66` times eight terms of the series of `log ((s+D)/(s-D))`. All eight terms have one denominator, so
there is one division and one rounding. `log_core`: the error is at most `2/2^66 = 2^-65`. -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory.SlopePage
open Forest Station Spatial Arith
open Arith.Pack (nf nf_eq)
noncomputable section

/-- The eight terms over the common denominator `45045*s*q^7`, for `p = D^2` and `q = s^2`. -/
def hornerN (p q : ℕ) : ℕ :=
  Nat.add (Nat.mul 45045 (Nat.pow q 7)) (Nat.mul p (Nat.add (Nat.mul 15015 (Nat.pow q 6)) (Nat.mul p
    (Nat.add (Nat.mul 9009 (Nat.pow q 5)) (Nat.mul p (Nat.add (Nat.mul 6435 (Nat.pow q 4)) (Nat.mul p
      (Nat.add (Nat.mul 5005 (Nat.pow q 3)) (Nat.mul p (Nat.add (Nat.mul 4095 (Nat.pow q 2)) (Nat.mul p
        (Nat.add (Nat.mul 3465 q) (Nat.mul p 3003)))))))))))))

theorem hornerN_eq (p q : ℕ) : hornerN p q = 45045*q^7+p*(15015*q^6+p*(9009*q^5+p*(6435*q^4+p*(5005*q^3+
    p*(4095*q^2+p*(3465*q+p*3003)))))) := rfl

def logN (D s : ℕ) : ℕ := nf (Nat.mul D D) fun p ↦ nf (Nat.mul s s) fun q ↦
  Nat.div (Nat.mul (Nat.mul (Nat.pow 2 67) D) (hornerN p q)) (Nat.mul 45045 (Nat.mul s (Nat.pow q 7)))

theorem logN_eq (D s : ℕ) : logN D s = 2^67*D*hornerN (D*D) (s*s)/(45045*(s*(s*s)^7)) := by
  unfold logN
  rw [nf_eq,nf_eq]
  rfl

theorem horner_real {D s : ℝ} (h : s ≠ 0) :
    2^67*D*(45045*(s*s)^7+D*D*(15015*(s*s)^6+D*D*(9009*(s*s)^5+D*D*(6435*(s*s)^4+D*D*(5005*(s*s)^3+
      D*D*(4095*(s*s)^2+D*D*(3465*(s*s)+D*D*3003)))))))/(45045*(s*(s*s)^7)) =
    2^67*∑ i ∈ Finset.range 8, (D/s)^(2*i+1)/(2*(i:ℝ)+1) := by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,div_pow]
  norm_num
  field_simp
  ring

theorem log_core {D s : ℕ} (h : 16*D ≤ s) (pos : 0 < s) :
    |Real.log (((s:ℝ)+D)/((s:ℝ)-D))*2^66-(logN D s : ℝ)| ≤ 2 := by
  have p : (0:ℝ) < s := by exact_mod_cast pos
  have h' : 16*(D:ℝ) ≤ s := by exact_mod_cast h
  have D0 : (0:ℝ) ≤ D := Nat.cast_nonneg D
  set x : ℝ := (D:ℝ)/s with hx
  have x0 : 0 ≤ x := div_nonneg D0 p.le
  have x1 : x ≤ 1/16 := by
    rw [hx,div_le_iff₀ p]
    linarith
  have ax : |x| = x := abs_of_nonneg x0
  have e : ((s:ℝ)+D)/((s:ℝ)-D) = (1+x)/(1-x) := by
    have a : (s:ℝ)-D ≠ 0 := by linarith
    have b : 1-x ≠ 0 := by linarith
    rw [div_eq_div_iff a b,hx]
    field_simp
  have u := Real.sum_range_sub_log_div_le (show |x| < 1 by rw [ax]; linarith) 8
  have w : |x|^(2*8+1)/(1-x^2) ≤ 1/2^67 := by
    have s2 : x^2 ≤ (1/16:ℝ)^2 := pow_le_pow_left₀ x0 x1 2
    have d : 0 < 1-x^2 := by linarith
    rw [div_le_iff₀ d,ax]
    exact (pow_le_pow_left₀ x0 x1 17).trans (by linarith only [s2])
  have tail := abs_le.mp (u.trans w)
  rw [e]
  have M : 0 < 45045*(s*(s*s)^7) := by positivity
  have k := logN_eq D s
  set N : ℕ := 2^67*D*hornerN (D*D) (s*s) with hN
  have lo : ((logN D s : ℕ) : ℝ) ≤ (N:ℝ)/((45045*(s*(s*s)^7) : ℕ) : ℝ) := by
    rw [k]
    exact Nat.cast_div_le
  have hi : (N:ℝ)/((45045*(s*(s*s)^7) : ℕ) : ℝ) < (logN D s : ℝ)+1 := by
    rw [div_lt_iff₀ (by exact_mod_cast M),k]
    have q := Nat.lt_div_mul_add (a := N) M
    have r : N < (N/(45045*(s*(s*s)^7))+1)*(45045*(s*(s*s)^7)) := by
      rw [add_mul,one_mul]
      exact q
    exact_mod_cast r
  have same : (N:ℝ)/((45045*(s*(s*s)^7) : ℕ) : ℝ) =
      2^67*∑ i ∈ Finset.range 8, x^(2*i+1)/(2*(i:ℝ)+1) := by
    rw [← horner_real p.ne',hN,hornerN_eq]
    push_cast
    ring
  rw [same] at lo hi
  rw [abs_le]
  constructor <;> linarith only [tail.1,tail.2,lo,hi]

/-- The ratio of two rates, the larger one on top. -/
theorem log_near {a b : ℕ} (hb : 0 < b) (le : b ≤ a) (g : 16*(a-b) ≤ a+b) :
    |Real.log ((a:ℝ)/b)*2^66-(logN (a-b) (a+b) : ℝ)| ≤ 2 := by
  have t := log_core g (by omega)
  have pb : (0:ℝ) < b := by exact_mod_cast hb
  have e : (((a+b : ℕ) : ℝ)+((a-b : ℕ) : ℝ))/(((a+b : ℕ) : ℝ)-((a-b : ℕ) : ℝ)) = (a:ℝ)/b := by
    rw [Nat.cast_sub le,Nat.cast_add]
    rw [show (a:ℝ)+b+(a-b) = 2*a by ring,show (a:ℝ)+b-(a-b) = 2*b by ring]
    exact mul_div_mul_left _ _ two_ne_zero
  rw [e] at t
  exact t

/-- The other order: minus the logarithm. -/
theorem log_near' {a b : ℕ} (ha : 0 < a) (le : a ≤ b) (g : 16*(b-a) ≤ a+b) :
    |-Real.log ((a:ℝ)/b)*2^66-(logN (b-a) (a+b) : ℝ)| ≤ 2 := by
  have t := log_near ha le (by omega)
  rw [Nat.add_comm b a] at t
  have e : -Real.log ((a:ℝ)/b) = Real.log ((b:ℝ)/a) := by rw [← Real.log_inv,inv_div]
  rw [e]
  exact t

end
end Domino.Motif.Eight.Trajectory.SlopePage
