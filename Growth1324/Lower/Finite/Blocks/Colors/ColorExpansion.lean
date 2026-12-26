module

public import Growth1324.Lower.Finite.Blocks.Colors.ReferenceSums

/-! # Subsequence sums commute with color expansion

An omitted color contributes a fixed scalar. Summing it out gives
the full row mass multiplied by that scalar. This argument preserves multiplicity even when
several equal colors yield identical surviving words.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Finset
noncomputable section

variable {ι : Type}

def offered (σ : ℝ) : List ι → (List ι → ℝ) → ℝ
  | [], F => F []
  | i::u, F => offered σ u (fun v ↦ σ * F v + F (i::v))

variable [Fintype ι] (M : Code → ι → ℝ) (σ : ℝ)

theorem paint_linear (xs : List Code) (a : ℝ) (F G : List ι → ℝ) :
    paint M xs (fun w ↦ a * F w + G w) = a * paint M xs F + paint M xs G := by
  induction xs generalizing F G with
  | nil => rfl
  | cons c xs ih =>
    simp only [paint,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [ih (fun w ↦ F (i::w)) (fun w ↦ G (i::w))]
    ring

theorem paint_scale (xs : List Code) (a : ℝ) (F : List ι → ℝ) :
    paint M xs (fun w ↦ a * F w) = a * paint M xs F := by
  induction xs generalizing F with
  | nil => rfl
  | cons c xs ih =>
    simp only [paint,mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [ih (fun w ↦ F (i::w)),mul_left_comm]

theorem erase_all {κ : Type} [Fintype κ] (μ : Code → ℝ) (ys : List Code)
    (c : κ → ℝ) (F : κ → Test) :
    eraseMarks μ ys (fun y ↦ ∑ i, c i * F i y) = ∑ i, c i * eraseMarks μ ys (F i) := by
  induction ys generalizing F with
  | nil => rfl
  | cons a ys ih =>
    simp only [eraseMarks,mul_sum,← sum_add_distrib,mul_left_comm (μ a)]
    rw [← ih (fun i y ↦ μ a * F i y + F i (a::y))]
    simp only [mul_add]

theorem paint_offer (xs : List Code) (F : List ι → ℝ) :
    paint M xs (fun u ↦ offered σ u F) =
    eraseMarks (fun p ↦ σ * Prices.mass M p) xs (fun ys ↦ paint M ys F) := by
  induction xs generalizing F with
  | nil => rfl
  | cons p xs ih =>
    simp only [paint,offered,eraseMarks]
    simp_rw [show ∀ i, paint M xs (fun u ↦ offered σ u (fun v ↦ σ * F v + F (i::v))) =
        eraseMarks (fun q ↦ σ * Prices.mass M q) xs
          (fun ys ↦ paint M ys (fun v ↦ σ * F v + F (i::v))) from
        fun i ↦ ih (fun v ↦ σ * F v + F (i::v))]
    rw [← erase_all]
    congr 1
    funext ys
    simp only [paint_linear,mul_add,sum_add_distrib,← sum_mul,Prices.mass]
    ring

theorem thin_all {κ : Type} [Fintype κ] (z d : ℝ) (μ : Code → ℝ) (l : List Forest)
    (c : κ → ℝ) (F : κ → Test) :
    thin z d μ l (fun y ↦ ∑ i, c i * F i y) = ∑ i, c i * thin z d μ l (F i) := by
  simp only [thin,erase_all,parts_all]

theorem paint_thin (z d : ℝ) (μ : Code → ℝ) (xs : List Code)
    (k : List Forest) (F : List ι → Test) :
    paint M xs (fun u ↦ thin z d μ k (F u)) =
      thin z d μ k (fun ys ↦ paint M xs (fun u ↦ F u ys)) := by
  induction xs generalizing F with
  | nil => rfl
  | cons p xs ih =>
    simp only [paint]
    rw [thin_all]
    exact sum_congr rfl fun i _ ↦ congrArg (_ * ·) (ih (fun u ↦ F (i::u)))

theorem tally_offer (z d : ℝ) (l : List Forest) (F : List ι → ℝ) :
    tally M z d l (fun u ↦ offered σ u F) =
    thin z d (fun p ↦ σ * Prices.mass M p) l (fun ys ↦ paint M ys F) := by
  simp only [tally,thin,paint_offer]

theorem offer_both (z d : ℝ) (l k : List Forest) (F : List ι → List ι → ℝ) :
    tally M z d l (fun u ↦ offered σ u (fun w ↦
      tally M z d k (fun v ↦ offered σ v (F w)))) =
    thin z d (fun p ↦ σ * Prices.mass M p) l (fun xs ↦
      thin z d (fun p ↦ σ * Prices.mass M p) k (fun ys ↦
        paint M xs (fun u ↦ paint M ys (F u)))) := by
  simp only [tally_offer]
  exact congrArg (thin _ _ _ _) (funext fun xs ↦
    paint_thin M z d _ xs k (fun u ys ↦ paint M ys (F u)))

end
end Domino.Checker.Direct.Cuts.Jump
