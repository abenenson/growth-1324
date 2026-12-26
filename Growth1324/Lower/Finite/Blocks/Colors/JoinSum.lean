module

public import Growth1324.Lower.Finite.Blocks.Colors.PaddedWindow

/-! # Interface sum in terms of the two one-sided reference laws

Sum over the two sides independently. The score is evaluated after
the two surviving color words have been selected, with the first reversed.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Finset Motif.Column
noncomputable section

variable {ι : Type} [Fintype ι] (M : Code → ι → ℝ) (z d : ℝ)
variable {g : ℕ} {r : ℝ} {B : Prices ι}

theorem tally_all {κ : Type} [Fintype κ] (k : List Forest) (c : κ → ℝ)
    (F : κ → List ι → ℝ) :
    tally M z d k (fun w ↦ ∑ i, c i * F i w) = ∑ i, c i * tally M z d k (F i) := by
  simp only [tally,paint_all,parts_all]

theorem tally_scale (k : List Forest) (c : ℝ) (F : List ι → ℝ) :
    tally M z d k (fun w ↦ c * F w) = c * tally M z d k F := by
  simpa using tally_all M z d k (fun _ : Unit ↦ c) (fun _ ↦ F)

theorem tally_add (k : List Forest) (c : ℝ) (F G : List ι → ℝ) :
    tally M z d k (fun w ↦ c * F w + G w) =
      c * tally M z d k F + tally M z d k G := by
  simpa [Fintype.sum_bool] using tally_all M z d k (fun b : Bool ↦ if b then c else 1)
    (fun b ↦ if b then F else G)

theorem offered_tally (k : List Forest) (σ : ℝ) (u : List ι) (F : List ι → List ι → ℝ) :
    offered σ u (fun w ↦ tally M z d k (F w)) =
    tally M z d k (fun v ↦ offered σ u (fun w ↦ F w v)) := by
  induction u generalizing F with
  | nil => rfl
  | cons i u ih =>
    simp only [offered]
    rw [← ih (fun w v ↦ σ * F w v + F (i::w) v)]
    simp only [tally_add]

theorem labels_eq (B : Prices ι) (σ : ℝ) (l k : List Forest) :
    tally M z d l (fun u ↦ tally M z d k (markValue B σ u)) = priced B M z d σ l k := by
  rw [← tally_match]
  refine congrArg (tally _ _ _ _) (funext fun u ↦ ?_)
  exact (offered_tally M z d k σ u (fun w v ↦ offered σ v (duel B w))).symm
/-- At a small root with valid price rows, the tally of a nonnegative test is nonnegative. -/
theorem tally_nn (hr : SmallRoot g r) (hm : ∀ p, B.Row (rate g) (den g r) p (M p))
    (k : List Forest) {F : List ι → ℝ} (h : ∀ w, 0 ≤ F w) :
    0 ≤ tally M (rate g) (den g r) k F := by
  have e : tally M (rate g) (den g r) k (fun _ ↦ 0) = 0 := by
    simpa using tally_scale M (rate g) (den g r) k 0 (fun _ ↦ 1)
  exact e.symm.trans_le (tally_mono hr hm k h)

end
end Domino.Checker.Direct.Cuts.Jump
