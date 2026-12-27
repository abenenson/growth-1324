import Growth1324.Upper.Rounding.Dual.Residual
import Tests.Paper.GapMaximum
import Tests.Paper.MatrixTest

/-! # One matrix test for all equations

Section 3.6, Lemma 12. A pair z = (r,i) consists of a record r and a site i, and a vector a has the components a_{r,k}.
The functions φ_k on the sites, their number κ, the matrices T and M and the numbers μ_{r,k} are arbitrary. -/

namespace PaperUpper
open Finset
noncomputable section

variable {κ : ℕ}

/-- (Φa)(r,i) = ∑ a_{r,k} φ_k(i), where the sum is over k. -/
def siteSum (φ : Fin κ → Fin pkt.n → ℝ) (a : Fin 8 × Fin κ → ℝ) : Reward :=
  fun z ↦ ∑ k, a (z.1,k) * φ k z.2

/-- The vector Ta. -/
def matrixTimes (T : Fin 8 × Fin κ → Fin 8 × Fin κ → ℝ) (a : Fin 8 × Fin κ → ℝ) : Fin 8 × Fin κ → ℝ :=
  fun i ↦ ∑ j, T i j * a j

/-- The vector with the component 1 at j and 0 elsewhere. -/
def unitVector (j : Fin 8 × Fin κ) : Fin 8 × Fin κ → ℝ := fun i ↦ if i = j then 1 else 0

/-- The row ρ_z of the matrix αΦ + (1-α)KΦT - ΦT. Column j of Φ is Φ applied to the unit vector at j, and column j of
ΦT is Φ applied to column j of T. -/
def rowDefect (φ : Fin κ → Fin pkt.n → ℝ) (T : Fin 8 × Fin κ → Fin 8 × Fin κ → ℝ) (z : Signed.Reserve pkt.n)
    (j : Fin 8 × Fin κ) : ℝ :=
  (α : ℝ) * siteSum φ (unitVector j) z + (1 - (α : ℝ)) * K (siteSum φ fun i ↦ T i j) z -
    siteSum φ (fun i ↦ T i j) z

/-- σ = W - (1-α)KW. -/
def sourceGap (W : Reward) (z : Signed.Reserve pkt.n) : ℝ := W z - (1 - (α : ℝ)) * K W z

private theorem K_sum {J : Type} [Fintype J] (G : J → Reward) (t : J → ℝ) (z : Signed.Reserve pkt.n) :
    K (fun z ↦ ∑ j, t j * G j z) z = ∑ j, t j * K (G j) z := by
  have swap : (fun z ↦ ∑ j, t j * G j z) = fun z ↦ ∑ j, G j z * t j :=
    funext fun z ↦ sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [swap]
  exact (Folded.token_linear (Scan.B pkt.e b) (fun z j ↦ G j z) t z).trans
    (sum_congr rfl fun j _ ↦ mul_comm _ _)

private theorem columns (φ : Fin κ → Fin pkt.n → ℝ) (T : Fin 8 × Fin κ → Fin 8 × Fin κ → ℝ)
    (a : Fin 8 × Fin κ → ℝ) (z : Signed.Reserve pkt.n) :
    siteSum φ (matrixTimes T a) z = ∑ j, a j * siteSum φ (fun i ↦ T i j) z := by
  simp only [siteSum,matrixTimes,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring

private theorem units (φ : Fin κ → Fin pkt.n → ℝ) (a : Fin 8 × Fin κ → ℝ) (z : Signed.Reserve pkt.n) :
    siteSum φ a z = ∑ j, a j * siteSum φ (unitVector j) z := by
  have e : matrixTimes (fun i j ↦ unitVector j i) a = a := funext fun i ↦ by
    simp only [matrixTimes,unitVector,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  have h := columns φ (fun i j ↦ unitVector j i) a z
  rw [e] at h
  exact h

private theorem row_sum (φ : Fin κ → Fin pkt.n → ℝ) (T : Fin 8 × Fin κ → Fin 8 × Fin κ → ℝ)
    (a : Fin 8 × Fin κ → ℝ) (z : Signed.Reserve pkt.n) :
    ∑ j, rowDefect φ T z j * a j = (α : ℝ) * siteSum φ a z +
      (1 - (α : ℝ)) * K (siteSum φ (matrixTimes T a)) z - siteSum φ (matrixTimes T a) z := by
  have k : K (siteSum φ (matrixTimes T a)) z = ∑ j, a j * K (siteSum φ fun i ↦ T i j) z := by
    rw [show siteSum φ (matrixTimes T a) = fun z ↦ ∑ j, a j * siteSum φ (fun i ↦ T i j) z from
      funext (columns φ T a)]
    exact K_sum (fun j ↦ siteSum φ fun i ↦ T i j) a z
  rw [k,units φ a z,columns φ T a z,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  unfold rowDefect
  ring

/-- Lemma 12. Suppose that σ ≥ 0 and that (19), (eq:dual), holds for the norm (20). Let U_ℓ, Y_ℓ be finitely many pairs
with αU_ℓ + (1-α)KY_ℓ ≤ Y_ℓ. Then for all a, all t_ℓ ≥ 0 and all γ ≥ ‖a‖ the functions U = Φa + ∑ t_ℓU_ℓ and
Y = ΦTa + γW + ∑ t_ℓY_ℓ satisfy αU + (1-α)KY ≤ Y. -/
theorem lemma12 {R L : Type} [Fintype R] [Fintype L] (φ : Fin κ → Fin pkt.n → ℝ)
    (T : Fin 8 × Fin κ → Fin 8 × Fin κ → ℝ) (W : Reward) (M : R → Fin 8 × Fin κ → ℝ) (μ : Fin 8 → Fin κ → ℝ)
    (hσ : ∀ z, 0 ≤ sourceGap W z)
    (dual : ∀ z a, ∑ j, rowDefect φ T z j * a j ≤ matrixNorm M μ a * sourceGap W z)
    (Us Ys : L → Reward) (pairs : ∀ l z, (α : ℝ) * Us l z + (1 - (α : ℝ)) * K (Ys l) z ≤ Ys l z)
    (a : Fin 8 × Fin κ → ℝ) (t : L → ℝ) (ht : ∀ l, 0 ≤ t l) (γ : ℝ) (hγ : matrixNorm M μ a ≤ γ) :
    let U : Reward := fun z ↦ siteSum φ a z + ∑ l, t l * Us l z
    let Y : Reward := fun z ↦ siteSum φ (matrixTimes T a) z + γ * W z + ∑ l, t l * Ys l z
    ∀ z, (α : ℝ) * U z + (1 - (α : ℝ)) * K Y z ≤ Y z := by
  intro U Y z
  have core := (dual z a).trans (mul_le_mul_of_nonneg_right hγ (hσ z))
  rw [row_sum,sourceGap] at core
  have extra : (α : ℝ) * ∑ l, t l * Us l z + (1 - (α : ℝ)) * ∑ l, t l * K (Ys l) z ≤ ∑ l, t l * Ys l z := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun l _ ↦ ?_
    have h := mul_le_mul_of_nonneg_left (pairs l z) (ht l)
    linarith only [h]
  have whole : K Y z = K (siteSum φ (matrixTimes T a)) z + γ * K W z + ∑ l, t l * K (Ys l) z := by
    have h := Folded.row_add_mul (Scan.B pkt.e b z) (fun z ↦ siteSum φ (matrixTimes T a) z + γ * W z)
      (fun z ↦ ∑ l, t l * Ys l z) 1
    rw [Folded.row_add_mul (Scan.B pkt.e b z) (siteSum φ (matrixTimes T a)) W γ] at h
    simp only [one_mul] at h
    exact h.trans (congrArg (K (siteSum φ (matrixTimes T a)) z + γ * K W z + ·) (K_sum Ys t z))
  rw [whole]
  change (α : ℝ) * (siteSum φ a z + ∑ l, t l * Us l z) + _ ≤
    siteSum φ (matrixTimes T a) z + γ * W z + ∑ l, t l * Ys l z
  linarith only [core,extra]

/-- info: 'PaperUpper.lemma12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lemma12

end
end PaperUpper
