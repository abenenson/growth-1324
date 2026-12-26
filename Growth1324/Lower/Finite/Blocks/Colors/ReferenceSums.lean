module

public import Growth1324.Lower.Finite.Blocks.Colors.SampledColors

/-! # Reference sums over all pieces in a side

The colors are concatenated in generation order. Every piece starts
at its own final gap and contributes its own ordinary run at the stop.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Finset Motif.Context Transport.Gibbs
noncomputable section

variable {ι : Type} [Fintype ι] (M : Code → ι → ℝ)
variable {g : ℕ} {r : ℝ} (z d : ℝ)

def tally (l : List Forest) (F : List ι → ℝ) :=
  parts z d l (fun xs ↦ paint M xs F)

def ribbon (one : Forest → (List ι → ℝ) → ℝ) : List Forest → (List ι → ℝ) → ℝ
  | [], F => F []
  | a :: l, F => one a (fun u ↦ ribbon one l (fun v ↦ F (u ++ v)))

theorem parts_all {κ : Type} [Fintype κ] (l : List Forest) (c : κ → ℝ) (F : κ → Test) :
    parts z d l (fun w ↦ ∑ i, c i * F i w) = ∑ i, c i * parts z d l (F i) := by
  induction l generalizing F with
  | nil => rfl
  | cons a l ih =>
    simp only [parts]
    simp_rw [show ∀ xs, parts z d l (fun ys ↦ ∑ i, c i * F i (xs ++ ys)) =
      ∑ i, c i * parts z d l (fun ys ↦ F i (xs ++ ys)) from
        fun xs ↦ ih (fun i ys ↦ F i (xs ++ ys))]
    rw [partition_all]

theorem paint_append (xs ys : List Code) (F : List ι → ℝ) :
    paint M (xs ++ ys) F = paint M xs (fun u ↦ paint M ys (fun v ↦ F (u ++ v))) := by
  induction xs generalizing F with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.cons_append,paint]
    exact sum_congr rfl fun i _ ↦ congrArg (_ * ·) (ih (fun v ↦ F (i::v)))

theorem paint_parts (xs : List Code) (l : List Forest) (F : List ι → Test) :
    paint M xs (fun u ↦ parts z d l (F u)) =
      parts z d l (fun ys ↦ paint M xs (fun u ↦ F u ys)) := by
  induction xs generalizing F with
  | nil => rfl
  | cons p xs ih =>
    simp only [paint]
    rw [parts_all]
    exact sum_congr rfl fun i _ ↦ congrArg (_ * ·) (ih (fun u ↦ F (i::u)))

theorem tally_eq (one : Forest → (List ι → ℝ) → ℝ)
    (h : ∀ a F, one a F = partition z d (nodes a) (code a) (fun xs ↦ paint M xs F))
    (l : List Forest) (F : List ι → ℝ) : ribbon one l F = tally M z d l F := by
  induction l generalizing F with
  | nil => rfl
  | cons a l ih =>
    rw [ribbon,h,tally,parts]
    apply congrArg (partition _ _ _ _)
    funext xs
    simp only [ih,tally,paint_append]
    exact paint_parts M z d xs l (fun u ys ↦ paint M ys (fun v ↦ F (u ++ v)))

variable {M} {B : Prices ι}

def samplePiece (hr : SmallRoot g r) (hm : ∀ p, B.Row (rate g) (den g r) p (M p))
    (Z : Forest → ℕ → ℝ) (hz : ∀ a n, 0 < Z a n)
    (X : ι → ℝ) (hx : ∀ i, X i ∈ Transport.scores)
    (a : Forest) (F : List ι → ℝ) :=
  let p := code a
  let d := sampler hr hm p (Z a) (hz a) X hx
  ∑ w : Network.Path p.length ι, d.reference (Fin.last _) w.val *
      F (w.val.map fun t ↦ t.1.2)
/-- With valid price rows and sampler inputs, concatenating the individual reference samples gives the tally of the whole list. -/
theorem ribbon_eq (hr : SmallRoot g r) (hm : ∀ p, B.Row (rate g) (den g r) p (M p))
    (Z : Forest → ℕ → ℝ) (hz : ∀ a n, 0 < Z a n)
    (X : ι → ℝ) (hx : ∀ i, X i ∈ Transport.scores)
    (l : List Forest) (F : List ι → ℝ) :
    ribbon (samplePiece hr hm Z hz X hx) l F = tally M (rate g) (den g r) l F := by
  refine tally_eq _ _ _ _ (fun a G ↦ ?_) l F
  have e := reference_partition hr hm (code a) (Z a) (hz a) X hx G
  exact e.trans (by rw [code_length])

theorem paint_mono (hn : ∀ p i, 0 ≤ M p i) (xs : List Code) {F G : List ι → ℝ}
    (h : ∀ w, F w ≤ G w) : paint M xs F ≤ paint M xs G := by
  induction xs generalizing F G with
  | nil => exact h _
  | cons p xs ih =>
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ih fun _ ↦ h _) (hn p i)

theorem tally_mono (hr : SmallRoot g r) (hm : ∀ p, B.Row (rate g) (den g r) p (M p))
    (l : List Forest) {F G : List ι → ℝ} (h : ∀ w, F w ≤ G w) :
    tally M (rate g) (den g r) l F ≤ tally M (rate g) (den g r) l G :=
  parts_mono hr l fun xs ↦ paint_mono (fun p ↦ (hm p).nn hr) xs h

end
end Domino.Checker.Direct.Cuts.Jump
