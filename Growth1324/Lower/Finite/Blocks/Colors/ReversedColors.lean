module

public import Growth1324.Lower.Finite.Blocks.Colors.ColorExpansion
public import Growth1324.Lower.Finite.Blocks.Columns.PricedStack

/-! # Reversed scores on the surviving representative colors

The interface sum is over genuine reference words, including coins,
stops, endpoints and demotions. Only the surviving colors enter the
matched score.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Finset Real Motif.Column
noncomputable section

variable {ι : Type} (B : Prices ι)

def sync : List ι → List ι → ℝ
  | [], [] => 1
  | i::u, j::v => exp (B.score i j) * sync u v
  | _, _ => 0

def duel (u : List ι) := sync B u.reverse

variable [Fintype ι] (M : Code → ι → ℝ)

omit [Fintype ι] in
theorem sync_nn (u v : List ι) : 0 ≤ sync B u v := by
  induction u generalizing v with
  | nil => cases v <;> simp [sync]
  | cons i u ih =>
    cases v with
    | nil => exact le_rfl
    | cons j v => exact mul_nonneg (exp_pos _).le (ih v)

theorem paint_zero (xs : List Code) : paint M xs (fun _ ↦ 0) = 0 := by
  simpa using paint_scale M xs 0 (fun _ ↦ 1)

theorem paint_all {κ : Type} [Fintype κ] (xs : List Code) (c : κ → ℝ)
    (F : κ → List ι → ℝ) :
    paint M xs (fun u ↦ ∑ i, c i * F i u) = ∑ i, c i * paint M xs (F i) := by
  induction xs generalizing F with
  | nil => rfl
  | cons p xs ih =>
    simp only [paint,mul_sum]
    rw [sum_comm (s := univ) (f := fun (i : κ) j ↦ c i *
      (M p j * paint M xs (fun w ↦ F i (j::w))))]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [ih (fun a w ↦ F a (i::w)),mul_sum]
    exact sum_congr rfl fun _ _ ↦ mul_left_comm ..

theorem paint_last (xs : List Code) (p : Code) (F : List ι → ℝ) :
    paint M (xs ++ [p]) F = ∑ i, M p i * paint M xs (fun w ↦ F (w ++ [i])) := by
  rw [paint_append]
  simp only [paint,paint_all]

theorem paint_match (xs ys : List Code) :
    paint M xs (fun u ↦ paint M ys (duel B u)) =
    zipped (fun a c ↦ B.charge (M a) (M c)) 1 xs ys := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons c ys => simp [paint,duel,sync,paint_zero,zipped,along]
  | append_singleton xs a ih =>
    rw [paint_last]
    cases ys with
    | nil => simp [paint,duel,sync,paint_zero,zipped,along]
    | cons c ys =>
      simp only [paint,duel,List.reverse_append,List.reverse_singleton,List.singleton_append,
        sync,paint_scale,paint_all,zipped,along,Prices.charge,sum_mul]
      have k := ih ys
      unfold duel at k
      simp only [k,zipped,Prices.charge]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      ring

theorem tally_match (σ z d : ℝ) (l k : List Forest) :
    tally M z d l (fun u ↦ offered σ u (fun w ↦
      tally M z d k (fun v ↦ offered σ v (duel B w)))) =
    priced B M z d σ l k := by
  rw [offer_both]
  simp only [paint_match,priced]

variable {g : ℕ} {r : ℝ} {B M}

theorem reference_match (hr : SmallRoot g r) (hm : ∀ p, B.Row (rate g) (den g r) p (M p))
    (Z : Forest → ℕ → ℝ) (hz : ∀ a n, 0 < Z a n)
    (X : ι → ℝ) (hx : ∀ i, X i ∈ Transport.scores)
    (σ : ℝ) (l k : List Forest) :
    ribbon (samplePiece hr hm Z hz X hx) l (fun u ↦ offered σ u (fun w ↦
      ribbon (samplePiece hr hm Z hz X hx) k (fun v ↦ offered σ v (duel B w)))) =
    priced B M (rate g) (den g r) σ l k := by
  simp only [ribbon_eq,tally_match]

end
end Domino.Checker.Direct.Cuts.Jump
