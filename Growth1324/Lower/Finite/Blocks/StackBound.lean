module

public import Growth1324.Lower.Staircase.ColumnWeights
public import Growth1324.Lower.JoiningCell.TransferBound

/-! # Upper bound on a stack with full joint forest series

A common finite set of middle forests gives a lower approximation to
every connector in a stack. The uniform transfer bound therefore applies
after taking the limit in all the connectors at once.
-/
@[expose] public section
namespace Domino.Transfer
open Checker Checker.Direct Checker.Direct.Cuts Forest Filter Topology Finset
open scoped Classical
noncomputable section
attribute [local instance] fintypePerm

variable {z : ℝ} {m n g : ℕ} {r : ℝ}

def span (z : ℝ) (m n : ℕ) (H : Cell m false → Cell m false → ℝ) :=
  ∑ v : Fin (n+1) → Tile m, (∏ i, tile z (v i)) *
    ∏ i : Fin n, H (v i.castSucc).2 (v i.succ).1

def full (z : ℝ) (m n : ℕ) :=
  span z m n (fun p q ↦ joint z (profile p) (profile (Domino.mirror q)))

def partialSum (z : ℝ) (p q : Cell m false) (u : Finset Forest) :=
  ∑ f ∈ u, summand p q z f

theorem partial_le (hz : 0 ≤ z) (m n : ℕ) (u : Finset Forest) :
    span z m n (fun p q ↦ partialSum z p q u) ≤
      physical z (insert m (u.image nodes)) m n := by
  refine sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_
    (prod_nonneg fun _ _ ↦ by unfold tile; positivity)
  refine prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ by unfold summand; positivity) ?_
  exact fun i _ ↦ finite_le _ _ hz fun f hf ↦ mem_insert_of_mem (mem_image_of_mem nodes hf)

theorem span_limit (hr : SmallRoot g r) (m n : ℕ) :
    Tendsto (fun u ↦ span (Cuts.rate g) m n (fun p q ↦ partialSum (Cuts.rate g) p q u))
      atTop (𝓝 (full (Cuts.rate g) m n)) := by
  have h (p q : Cell m false) :
      HasSum (summand p q (Cuts.rate g))
        (joint (Cuts.rate g) (profile p) (profile (Domino.mirror q))) := by
    have e := joint_sum hr (profile_whole p).1 (profile_whole (Domino.mirror q))
    exact e.summable.hasSum
  unfold full span
  refine tendsto_finsetSum _ fun v _ ↦ tendsto_const_nhds.mul ?_
  exact tendsto_finsetProd _ fun i _ ↦ h (v i.castSucc).2 (v i.succ).1

theorem full_le (hr : SmallRoot g r) (hl : stanleyWilf1324*Cuts.rate g < 1) (m n : ℕ) :
    full (Cuts.rate g) m n ≤ ((1-stanleyWilf1324*Cuts.rate g)⁻¹)^(3*n+2) := by
  have hz : 0 ≤ Cuts.rate g := div_nonneg unit_pos.le (Nat.cast_nonneg _)
  refine le_of_tendsto (span_limit hr m n) (Eventually.of_forall fun u ↦ ?_)
  exact (partial_le hz m n u).trans (physical_le hz hl (mem_insert_self ..) n)

/-- Contribution of a fixed shape vector before recording any decorations. -/
def fixed (z : ℝ) (v : Fin (n+1) → Tile m) :=
  (∏ i, tile z (v i)) * ∏ i : Fin n, joint z (profile (v i.castSucc).2)
    (profile (Domino.mirror (v i.succ).1))

/-- Group labelled records by the vector of physical tiles. The per-vector
inequality may charge a common factor for discarded labels or end words. -/
theorem fiber_le (hr : SmallRoot g r) (hl : stanleyWilf1324*Cuts.rate g < 1)
    {α : Type} (u : Finset α) (read : α → Fin (n+1) → Tile m)
    (W : α → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ v, (∑ a ∈ u with read a = v, W a) ≤ C * fixed (Cuts.rate g) v) :
    ∑ a ∈ u, W a ≤ C * ((1-stanleyWilf1324*Cuts.rate g)⁻¹)^(3*n+2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (full_le hr hl m n) hc)
  rw [← sum_fiberwise_of_maps_to (fun a _ ↦ mem_univ (read a)),full,span,mul_sum]
  exact sum_le_sum fun v _ ↦ bound v

end
end Domino.Transfer
