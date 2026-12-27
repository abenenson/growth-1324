import Tests.Paper.ChargeFunction

/-! # The mean charge and the score on the grid

Appendix C, the proof of Lemma 19, (47). -/

namespace PaperLower
open Domino.Transport (Coin)
open Finset
noncomputable section

/-- (47), (eq:square): 2𝔼φ(Y) ≤ 2γ'(B - h̄) - γ'²/γ ≤ γ(B - h̄)² with B = 𝔼QX and h̄ = 𝔼h(Q).

The random element (p,s) takes the value (v i, s i) with the probability `p i`, X = 𝐞·p and Y = X - s. Given i, the
score Q is one of two neighbours in the grid and has the mean ψ(Y). A `Coin (Y i)` is such a choice. It has the values
`(Q i).U b` for the two values of `b`, with the probabilities `(Q i).weight b`. Of the two conditions (33) only
the second one, 𝔼sψ(Y) = 0, is needed here. -/
theorem eq_square {ι : Type} [Fintype ι] (p : ι → ℝ) (nn : ∀ i, 0 ≤ p i) (tot : ∑ i, p i = 1)
    (v : ι → ℝ × ℝ) (s Y : ι → ℝ) (hY : ∀ i, Y i = along (v i) - s i)
    (centre : ∑ i, p i * (s i * ψ (Y i)) = 0) (Q : ∀ i, Coin (Y i)) :
    let B := ∑ i, p i * ∑ b, (Q i).weight b * ((Q i).U b * along (v i))
    let h := ∑ i, p i * ∑ b, (Q i).weight b * hScore ((Q i).U b)
    2 * ∑ i, p i * φ (Y i) ≤ 2*γ'*(B-h) - γ'^2/γ ∧
      2*γ'*(B-h) - γ'^2/γ ≤ γ*(B-h)^2 := by
  intro B h
  let S := fun i ↦ ∑ b, (Q i).weight b * hScore ((Q i).U b)
  have mean (i : ι) : ∑ b, (Q i).weight b * ((Q i).U b * along (v i)) = ψ (Y i) * along (v i) := by
    simp only [← mul_assoc,← sum_mul]
    exact congrArg (· * along (v i)) (Q i).mean
  have hB : B = ∑ i, p i * (Y i * ψ (Y i)) := by
    calc
      B = ∑ i, (p i * (Y i * ψ (Y i)) + p i * (s i * ψ (Y i))) := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [mean i,show along (v i) = Y i + s i by rw [hY i,sub_add_cancel]]
        ring
      _ = _ := by rw [sum_add_distrib,centre,add_zero]
  have point (i : ι) : 2 * φ (Y i) ≤ 2*γ'*(Y i * ψ (Y i) - S i) - γ'^2/γ := by
    have e : S i ≤ hScore (ψ (Y i)) + ε := by
      simp only [S,hScore_eq,ε_eq]
      exact (Q i).loss_bound
    rw [φ,← (ψ_spec (Y i)).2.1,show γ = 118/100 by norm_num [γ],show γ' = 21/100 by norm_num [γ']]
    linarith only [e]
  constructor
  · have le := sum_le_sum fun i (_ : i ∈ univ) ↦ mul_le_mul_of_nonneg_left (point i) (nn i)
    have left : ∑ i, p i * (2 * φ (Y i)) = 2 * ∑ i, p i * φ (Y i) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring
    have right : ∑ i, p i * (2*γ'*(Y i * ψ (Y i) - S i) - γ'^2/γ) = 2*γ'*(B-h) - γ'^2/γ := by
      rw [hB]
      calc
        _ = ∑ i, (2*γ'*(p i * (Y i * ψ (Y i))) - 2*γ'*(p i * S i) - p i * (γ'^2/γ)) :=
          sum_congr rfl fun _ _ ↦ by ring
        _ = 2*γ' * ∑ i, p i * (Y i * ψ (Y i)) - 2*γ' * ∑ i, p i * S i - γ'^2/γ := by
          rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← sum_mul,tot,one_mul]
        _ = _ := by
          change _ = 2*γ' * (∑ i, p i * (Y i * ψ (Y i)) - ∑ i, p i * S i) - γ'^2/γ
          ring
    rw [left,right] at le
    exact le
  · rw [γ_eq,γ'_eq]
    exact Domino.Transport.price_bound _

/-- info: 'PaperLower.eq_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_square

end
end PaperLower
