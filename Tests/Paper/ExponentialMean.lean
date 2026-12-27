import Tests.Paper.PairBound

/-! # The exponential mean for independent sides

Section 4.6, "The exponential mean" and equation (38). -/

namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct Domino.Checker.Direct.Cuts
open Finset
noncomputable section

variable {a b m : ℕ} {s : Forest → ℕ → ℝ}

/-- 𝒲 = m log Λ + ℓ(𝔵) - ℓ(𝔶) - Φ(ξ) - Φ(ξ') + N₋ log(tδ₀) + 𝒮 + log(Ψ(𝔶)/Ψ(𝔵)), where σ = tδ₀, k is the length of the
window, i and j are the numbers of blanks, and H stands for Ψ. -/
def exponentW (s : Forest → ℕ → ℝ) (σ : ℝ) (k : ℕ) (H : Bundle a b m → ℝ) (x y : Bundle a b m)
    (Ξ Ξ' : List (List Mark)) (i j : ℕ) : ℝ :=
  m * Real.log (Λ a b) + bundleCredit x - bundleCredit y -
    listΦ s (forward x) Ξ - listΦ s (backward y) Ξ' +
    lossBound (a+b) k (listMarks Ξ) (listMarks Ξ') * Real.log σ +
    windowSum (a+b) k i j (listMarks Ξ) (listMarks Ξ') + Real.log (H y / H x)

/-- The mean over two independent bundles with independent units of the law P, and over the words of marks and the
blanks. -/
def pairMean (s : Forest → ℕ → ℝ) (a b m : ℕ)
    (f : Bundle a b m → Bundle a b m → List (List Mark) → List (List Mark) → ℕ → ℕ → ℝ) : ℝ :=
  ∑ x, ∑ y, bundleLaw x * bundleLaw y * condMean s x y (f x y)

private theorem condMean_mul (x y : Bundle a b m) (c : ℝ)
    (f : List (List Mark) → List (List Mark) → ℕ → ℕ → ℝ) :
    condMean s x y (fun Ξ Ξ' i j ↦ c * f Ξ Ξ' i j) = c * condMean s x y f := by
  rw [condMean,condMean,mul_sum]
  refine sum_congr rfl fun Ξ _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun Ξ' _ ↦ ?_
  have e : ∑ i ∈ range (a+b), ∑ j ∈ range (a+b),
      blankLaw s a b i * blankLaw s a b j * (c * f Ξ Ξ' i j) =
        c * ∑ i ∈ range (a+b), ∑ j ∈ range (a+b),
          blankLaw s a b i * blankLaw s a b j * f Ξ Ξ' i j := by
    simp only [mul_sum]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ mul_left_comm _ _ _
  rw [e]
  exact mul_left_comm _ _ _

private theorem exp_W (σ : ℝ) (k : ℕ) {H : Bundle a b m → ℝ} (pos : ∀ x, 0 < H x) (x y : Bundle a b m)
    (Ξ Ξ' : List (List Mark)) (i j : ℕ) : Real.exp (exponentW s σ k H x y Ξ Ξ' i j) =
      Real.exp (bundleCredit x) * Real.exp (m * Real.log (Λ a b) - bundleCredit y) * (H y / H x) *
        Real.exp (pairExponent s σ k x y Ξ Ξ' i j) := by
  have e : exponentW s σ k H x y Ξ Ξ' i j =
      bundleCredit x + (m * Real.log (Λ a b) - bundleCredit y) + Real.log (H y / H x) +
        pairExponent s σ k x y Ξ Ξ' i j := by
    rw [exponentW,pairExponent]
    ring
  rw [e,Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_log (div_pos (pos y) (pos x))]

/-- Multiply the lower bound for K(𝔵,𝔶) by q(𝔶)Ψ(𝔶) and use (36). -/
private theorem one_pair (hs : Sites s) (ne : (a,b) ≠ (0,0)) {σ : ℝ} (hσ : 0 < σ) (small : σ ≤ 1)
    (k : ℕ) {H : Bundle a b m → ℝ} (pos : ∀ x, 0 < H x) (x y : Bundle a b m) :
    bundleLaw y * condMean s x y (fun Ξ Ξ' i j ↦ Real.exp (exponentW s σ k H x y Ξ Ξ' i j)) ≤
      bundleK σ x y * bundleWeight y * H y / H x := by
  have bound := pair_bound hs ne hσ small k x y
  have credits : bundleWeight y * Real.exp (backCredit y) =
      bundleLaw y * Real.exp (m * Real.log (Λ a b) - bundleCredit y) := (eq_credits y).2
  have weight : 0 ≤ bundleWeight y * (H y / H x) :=
    mul_nonneg (bundleWeight_pos y).le (div_pos (pos y) (pos x)).le
  have h := mul_le_mul_of_nonneg_left bound weight
  simp only [exp_W σ k pos x y]
  rw [condMean_mul]
  refine le_trans (le_of_eq ?_) (h.trans_eq (by ring))
  rw [Real.exp_add]
  linear_combination -(Real.exp (bundleCredit x) * (H y / H x) *
    condMean s x y (fun Ξ Ξ' i j ↦ Real.exp (pairExponent s σ k x y Ξ Ξ' i j))) * credits

/-- **Equation (38)**: E e^𝒲 ≤ 2C. The numbers s_j are any numbers as in the lemma on s_j, and δ₀ is any number as in
Lemma 18. Both exist. For every t > 0 with tδ₀ ≤ 1 and every m there is an N such that Ψ is positive and the bound holds
for every length k of the window, in particular for the number k of the page, `windowSize s a b m`. -/
theorem eq_indep (h₁ : L1) (h₂ : L2) (h₃ : L3) (low : stanleyWilf1324 < g) (ne : (a,b) ≠ (0,0)) :
    (∃ s, Sites s) ∧ (∃ δ₀, IsDrop δ₀) ∧ ∀ s, Sites s → ∀ δ₀, IsDrop δ₀ →
      ∀ t : ℝ, 0 < t → t*δ₀ ≤ 1 → ∀ m : ℕ, ∃ N : ℕ,
        (∀ x : Bundle a b m, 0 < Ψ (t*δ₀) (chainC t a b m) N x) ∧ ∀ k : ℕ,
          pairMean s a b m (fun x y Ξ Ξ' i j ↦ Real.exp
            (exponentW s (t*δ₀) k (Ψ (t*δ₀) (chainC t a b m) N) x y Ξ Ξ' i j)) ≤
              2 * chainC t a b m := by
  refine ⟨exists_sites h₁ h₂ h₃,drop h₂,fun s hs δ₀ drops t ht small m ↦ ?_⟩
  obtain ⟨N,hN⟩ := eq_column low drops ht a b m
  have pos (x : Bundle a b m) := (hN x).2.2
  refine ⟨N,pos,fun k ↦ ?_⟩
  have hσ : 0 < t*δ₀ := mul_pos ht drops.1
  have each (x : Bundle a b m) : ∑ y, bundleLaw x * bundleLaw y * condMean s x y
      (fun Ξ Ξ' i j ↦ Real.exp
        (exponentW s (t*δ₀) k (Ψ (t*δ₀) (chainC t a b m) N) x y Ξ Ξ' i j)) ≤
          bundleLaw x * (2 * chainC t a b m) := by
    simp only [mul_assoc (bundleLaw x)]
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (bundleLaw_pos x).le
    refine (sum_le_sum fun y _ ↦ one_pair hs ne hσ small k pos x y).trans ?_
    rw [← sum_div,div_le_iff₀ (pos x)]
    exact (hN x).1.trans_le (hN x).2.1
  refine (sum_le_sum fun x _ ↦ each x).trans_eq ?_
  rw [← sum_mul,bundleLaw_sum,one_mul]

/-- info: 'PaperLower.eq_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_indep

end
end PaperLower
