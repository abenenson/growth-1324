module

public import Growth1324.Lower.MarkedPairs.OneSidedSeries
public import Growth1324.Lower.MarkedPairs.CommonCutoff

/-! # Forest trials for the marked certificate

The size cutoff disappears from the connector estimates. The only
dependence of the boundary constant on the cutoff conversion is a
factor of two. This leaves the original quantifier order intact.
-/
@[expose] public section
namespace Domino.Motif
open Checker.Direct Checker.Direct.Cuts
noncomputable section

structure ForestTrial {ι : Type} (g : ℕ) (n : ι → ℕ) (μ : ι → ℝ) where
  d : ℕ
  K : ℕ
  tag : ι → Fin d → ℕ
  cap : ∀ i j, tag i j < K * max 1 (n i)
  groups : ∀ m a (u : Finset ι), (∀ i ∈ u, n i = m ∧ tag i = a) →
    ∃ (k : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ t : ℕ, 0 < t →
      ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 0 < r →
        Nonempty (ForestBlock g (∑ i ∈ u, μ i) B C k r t)

def ForestTrial.toTrial {ι : Type} {g : ℕ} {n : ι → ℕ} {μ : ι → ℝ}
    {target : ℝ} (h : ForestTrial g n μ) (hg : 4*unit < g)
    (he : target⁻¹ = rate g) : Trial target n μ where
  d := h.d
  K := h.K
  tag := h.tag
  cap := h.cap
  groups := by
    intro m a u hu
    obtain ⟨k,B,hB,build⟩ := h.groups m a u hu
    refine ⟨k,B,hB,fun t ht ↦ ?_⟩
    obtain ⟨C,hC,hc⟩ := build t ht
    refine ⟨C*2,by positivity,fun r hr ↦ ?_⟩
    obtain ⟨b⟩ := hc r hr
    rw [he]
    exact b.realize (small_ok hg) hC.le

end
end Domino.Motif
