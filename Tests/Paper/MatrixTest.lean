import Growth1324.Upper.Rounding.Dual.ReserveValues

/-! # From the matrix test to the norm

Section 3.6 and Appendix B, (21) implies (19) for the norm (20). The page has the records 0 ≤ r ≤ 7, here n records
are allowed. -/

namespace PaperUpper
open Finset
noncomputable section

variable {I D K : Type} {n : ℕ}

/-- a_{r-1,k}, with a_{-1,k} = 0. -/
def previous (a : Fin n × K → ℝ) (r : Fin n) (k : K) : ℝ :=
  if h : r.val = 0 then 0 else a (⟨r.val-1,by omega⟩,k)

variable [Fintype D] [Fintype K]

/-- (20), (eq:norm), ‖a‖² = ‖Ma‖₂² + ∑ (μ_{r,k}(a_{r,k} - a_{r-1,k}))². -/
def matrixNorm (M : D → Fin n × K → ℝ) (μ : Fin n → K → ℝ) (a : Fin n × K → ℝ) : ℝ :=
  √(∑ d, (∑ j, M d j * a j)^2 + ∑ r, ∑ k, (μ r k * (a (r,k) - previous a r k))^2)

/-- The vector ρ - MᵀZρ, which has a tilde on the page. -/
def remaining (M Z : D → Fin n × K → ℝ) (ρ : Fin n × K → ℝ) (j : Fin n × K) : ℝ :=
  ρ j - ∑ d, M d j * ∑ i, Z d i * ρ i

omit [Fintype K] in
private theorem before_eq (a : Fin n × K → ℝ) (r : Fin n) (k : K) :
    Folded.before a k r.val = previous a r k := by
  rcases r with ⟨r,hr⟩
  cases r with
  | zero => rfl
  | succ r => simp [previous,Folded.before,show r < n by omega]

/-- (21), (eq:energy) implies (19). Let μ_{r,k} > 0, ν_{r,k} ≥ 1/μ_{r,k} and σ ≥ 0, and let Z be any matrix of the same
size as M. If the matrix test holds for every z, then ρ_z·a ≤ ‖a‖ σ(z) for all z and all vectors a. -/
theorem dual_of_energy (M Z : D → Fin n × K → ℝ) (μ ν : Fin n → K → ℝ) (hμ : ∀ r k, 0 < μ r k)
    (hν : ∀ r k, 1 / μ r k ≤ ν r k) (ρ : I → Fin n × K → ℝ) (σ : I → ℝ) (hσ : ∀ z, 0 ≤ σ z)
    (test : ∀ z, ∑ d, (∑ j, Z d j * ρ z j)^2 +
      ∑ r, ∑ k, (ν r k * ∑ r' with r ≤ r', remaining M Z (ρ z) (r',k))^2 ≤ σ z ^ 2) :
    ∀ (z : I) (a : Fin n × K → ℝ), ∑ j, ρ z j * a j ≤ matrixNorm M μ a * σ z := by
  classical
  intro z a
  let d := Folded.reserve n K
  let m := fun j : Fin n × K ↦ μ j.1 j.2
  let v := fun j : Fin n × K ↦ ν j.1 j.2
  have guard : Folded.Guard m v :=
    ⟨fun j ↦ hμ _ _,fun j ↦ (one_div_pos.mpr (hμ _ _)).trans_le (hν _ _),
      fun j ↦ (div_le_iff₀' (hμ _ _)).mp (hν _ _)⟩
  have h := Folded.weighted d M m v guard (ρ z) a (Folded.mv Z (ρ z))
  have norm : Folded.gauge d M m a = matrixNorm M μ a := by
    have steps : ∑ j : Fin n × K, (m j * d.delta a j)^2 =
        ∑ r, ∑ k, (μ r k * (a (r,k) - previous a r k))^2 := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun r _ ↦ sum_congr rfl fun k _ ↦ ?_
      rw [← before_eq]
      rfl
    change √(∑ i, (∑ j, M i j * a j)^2 + ∑ j : Fin n × K, (m j * d.delta a j)^2) = _
    rw [steps,matrixNorm]
  have len : Folded.length (Folded.dual d M v (ρ z) (Folded.mv Z (ρ z))) ≤ σ z := by
    refine Real.sqrt_le_iff.mpr ⟨hσ z,?_⟩
    have tail (r : Fin n) (k : K) : Folded.mv Folded.tails (remaining M Z (ρ z)) (r,k) =
        ∑ r' with r ≤ r', remaining M Z (ρ z) (r',k) :=
      (Folded.tail_formula _ r k).trans (sum_filter _ _).symm
    have sums : ∑ j : Fin n × K, (v j * Folded.mv Folded.tails (remaining M Z (ρ z)) j)^2 =
        ∑ r, ∑ k, (ν r k * ∑ r' with r ≤ r', remaining M Z (ρ z) (r',k))^2 := by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun r _ ↦ sum_congr rfl fun k _ ↦ by rw [tail r k]
    have both : Folded.energy (Folded.dual d M v (ρ z) (Folded.mv Z (ρ z))) =
        ∑ i, (∑ j, Z i j * ρ z j)^2 +
          ∑ j : Fin n × K, (v j * Folded.mv Folded.tails (remaining M Z (ρ z)) j)^2 :=
      Fintype.sum_sum_type _
    rw [both,sums]
    exact test z
  rw [norm] at h
  exact h.trans (mul_le_mul_of_nonneg_left len (Real.sqrt_nonneg _))

/-- info: 'PaperUpper.dual_of_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dual_of_energy

end
end PaperUpper
