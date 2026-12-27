import Tests.Paper.Statistic

/-! # Section 5.1, the inequality (41), (eq:ratio)

It compares the reference weight tⁿ ω(T,U) with the weight zⁿ B(T,U) ρ(T*) ρ(U) of the pair (T,U) in
the sum M_{a,b} of (22), (eq:mass). -/
namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct.Cuts
noncomputable section

private theorem β_positive : 0 < β := law.positive

/-- (40), (eq:statistic), without logarithms. -/
private theorem one_side (c : ℝ) (F : Forest) :
    σ F * Real.exp (μ c F) ≤ Real.exp (c - Real.log β) ^ nodes F * ρ F := by
  have h := Real.exp_le_exp.mpr (eq_statistic c F)
  rw [Real.exp_add,Real.exp_log (div_pos (ρ_pos F) (σ_pos F)),mul_comm (c - Real.log β),
    Real.exp_nat_mul] at h
  refine (mul_le_mul_of_nonneg_left h (σ_pos F).le).trans_eq ?_
  rw [mul_left_comm,mul_div_cancel₀ _ (σ_pos F).ne']

/-- (41), (eq:ratio), for a number c ≤ log(zβ/t) - 2δ, with n = |T| + |U| and μ(T,U) = μ(T*) +
μ(U). -/
theorem eq_ratio {t z c δ : ℝ} (ht : 0 < t) (hz : 0 < z)
    (hc : c ≤ Real.log (z * β / t) - 2 * δ) (T U : Forest) :
    t^(nodes T + nodes U) * ω T U *
        Real.exp (μ c T.mirror + μ c U + 2 * δ * (nodes T + nodes U : ℕ)) ≤
      z^(nodes T + nodes U) * B₂ T U * ρ T.mirror * ρ U := by
  have base : t * Real.exp (2 * δ) * Real.exp (c - Real.log β) ≤ z := by
    rw [Real.log_div (mul_pos hz β_positive).ne' ht.ne',
      Real.log_mul hz.ne' β_positive.ne'] at hc
    calc
      _ = Real.exp (Real.log t + 2 * δ + (c - Real.log β)) := by
        rw [Real.exp_add,Real.exp_add,Real.exp_log ht]
      _ ≤ Real.exp (Real.log z) := Real.exp_le_exp.mpr (by linarith)
      _ = z := Real.exp_log hz
  have a := one_side c T.mirror
  rw [nodes_mirror] at a
  have b := one_side c U
  have count : 0 ≤ B₂ T U := Nat.cast_nonneg _
  have e : 0 ≤ t * Real.exp (2 * δ) := mul_nonneg ht.le (Real.exp_pos _).le
  have left : 0 ≤ Real.exp (c - Real.log β) ^ nodes T * ρ T.mirror :=
    mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (ρ_pos _).le
  have right : 0 ≤ B₂ T U * ρ T.mirror * ρ U :=
    mul_nonneg (mul_nonneg count (ρ_pos _).le) (ρ_pos _).le
  calc
    _ = (t * Real.exp (2 * δ))^(nodes T + nodes U) * B₂ T U *
        ((σ T.mirror * Real.exp (μ c T.mirror)) * (σ U * Real.exp (μ c U))) := by
      rw [ω,Real.exp_add,Real.exp_add,mul_comm (2 * δ) ((nodes T + nodes U : ℕ) : ℝ),
        Real.exp_nat_mul,mul_pow]
      ring
    _ ≤ (t * Real.exp (2 * δ))^(nodes T + nodes U) * B₂ T U *
        ((Real.exp (c - Real.log β) ^ nodes T * ρ T.mirror) *
          (Real.exp (c - Real.log β) ^ nodes U * ρ U)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul a b (mul_nonneg (σ_pos U).le (Real.exp_pos _).le) left)
        (mul_nonneg (pow_nonneg e _) count)
    _ = (t * Real.exp (2 * δ) * Real.exp (c - Real.log β))^(nodes T + nodes U) *
        (B₂ T U * ρ T.mirror * ρ U) := by
      rw [mul_pow (t * Real.exp (2 * δ)),pow_add (Real.exp (c - Real.log β))]
      ring
    _ ≤ z^(nodes T + nodes U) * (B₂ T U * ρ T.mirror * ρ U) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg e (Real.exp_pos _).le) base _) right
    _ = _ := by ring

/-- info: 'PaperLower.eq_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_ratio

end
end PaperLower
