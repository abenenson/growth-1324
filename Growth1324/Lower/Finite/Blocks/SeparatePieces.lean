module

public import Growth1324.Lower.Finite.Blocks.Demotion

/-! # Demoting marks across separate pieces in both columns

Transfer the deletion weights through the finite sums at each block.
The retained words remain subject to exact reverse matching.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Finset Motif.Context
noncomputable section

def thin (z d : ℝ) (μ : Code → ℝ) (l : List Forest) (F : Test) :=
  parts z d l (fun xs ↦ eraseMarks μ xs F)

variable {g : ℕ} {r t : ℝ}

theorem dec_swap_erase (hr : SmallRoot g r) (μ : Code → ℝ) (xs ys : List Code)
    (F : List Code → Test) :
    decorate (rate g) (den g r) xs (fun w ↦ eraseMarks μ ys (F w)) =
      eraseMarks μ ys (fun y ↦ decorate (rate g) (den g r) xs (fun w ↦ F w y)) := by
  induction ys generalizing F with
  | nil => rfl
  | cons a ys ih =>
    simp only [eraseMarks]
    rw [ih (fun w v ↦ μ a * F w v + F w (a :: v))]
    simp only [dec_add hr,dec_mul hr]

theorem erase_act (hr : SmallRoot g r) (μ : Code → ℝ) (ys : List Code) (a : Code)
    (F : Code → Test) :
    act (rate g) (den g r) a (fun c ↦ eraseMarks μ ys (F c)) =
      eraseMarks μ ys (fun y ↦ act (rate g) (den g r) a (fun c ↦ F c y)) :=
  dec_swap_erase hr μ [a] ys (fun w ↦ F (w.headD []))

theorem act_drop (hr : SmallRoot g r) (a : Code) (t : ℝ) (F : Test) (w : List Code) :
    act (rate g) (den g r) a (fun c ↦ penalty (rate g) (den g r) t c * F w + F (c::w)) =
      removal (rate g) (den g r) t a * F w +
        act (rate g) (den g r) a (fun c ↦ F (c :: w)) := by
  simp only [removal,action_eq hr,mul_add,sum_add_distrib,sum_mul,mul_assoc]

theorem dec_erase (hr : SmallRoot g r) (t : ℝ) (xs : List Code) (F : Test) :
    decorate (rate g) (den g r) xs (fun w ↦ eraseMarks (penalty (rate g) (den g r) t) w F) =
    eraseMarks (removal (rate g) (den g r) t) xs
      (fun y ↦ decorate (rate g) (den g r) y F) := by
  induction xs generalizing F with
  | nil => rfl
  | cons a xs ih =>
    simp only [decorate,eraseMarks]
    simp_rw [erase_act hr _ _ a (fun c v ↦ penalty (rate g) (den g r) t c * F v + F (c::v))]
    rw [ih]
    simp only [act_drop hr,dec_add hr,dec_mul hr]

theorem dec_thin (hr : SmallRoot g r) (μ : Code → ℝ) (l : List Forest) (xs : List Code)
    (F : List Code → Test) :
    decorate (rate g) (den g r) xs (fun w ↦ thin (rate g) (den g r) μ l (F w)) =
      thin (rate g) (den g r) μ l
        (fun y ↦ decorate (rate g) (den g r) xs (fun w ↦ F w y)) := by
  unfold thin
  rw [dec_parts hr l xs (fun w ys ↦ eraseMarks μ ys (F w))]
  simp only [dec_swap_erase hr]

def erased (z d t : ℝ) (l : List Forest) (F : Test) :=
  visits z d l (fun w ↦ eraseMarks (penalty z d t) w F)

theorem erased_eq (hr : SmallRoot g r) (t : ℝ) (l : List Forest) (F : Test) :
    erased (rate g) (den g r) t l F =
    thin (rate g) (den g r) (removal (rate g) (den g r) t) l
      (fun y ↦ decorate (rate g) (den g r) y F) := by
  rw [erased,visits_parts hr,thin]
  simp only [dec_erase hr]

theorem both_eq (hr : SmallRoot g r) (t : ℝ) (l k : List Forest) :
    erased (rate g) (den g r) t l (fun w ↦ erased (rate g) (den g r) t k
      (align (rate g) (den g r) w)) =
    thin (rate g) (den g r) (removal (rate g) (den g r) t) l (fun xs ↦
      thin (rate g) (den g r) (removal (rate g) (den g r) t) k
        (zipped (paired (rate g) (den g r)) ((rate g)⁻¹ / den g r) xs)) := by
  simp only [erased_eq hr]
  apply congrArg (thin _ _ _ _)
  funext xs
  rw [dec_thin hr _ k xs (fun u ys ↦ decorate (rate g) (den g r) ys
    (align (rate g) (den g r) u))]
  exact congrArg (thin _ _ _ _) (funext (reduce_marks hr xs))

theorem both_le (hr : SmallRoot g r) (ht : 0 ≤ t) (l k : List Forest) :
    thin (rate g) (den g r) (removal (rate g) (den g r) t) l (fun xs ↦
      thin (rate g) (den g r) (removal (rate g) (den g r) t) k
        (zipped (paired (rate g) (den g r)) ((rate g)⁻¹ / den g r) xs)) ≤
    (1+t)^(nodes (combine l)+nodes (combine k)) *
      joint (rate g) (code (combine l)) (code (combine k)) := by
  have nn (xs ys : List Code) : 0 ≤ align (rate g) (den g r) xs ys :=
    along_nn (Wider.interaction_nn hr)
      (div_nonneg (inv_nonneg.mpr (positive hr).1.le) (positive hr).2.le) _ _
  rw [← both_eq hr,← match_joint hr (code_whole _) (code_whole _).1,matched,
    pow_add,mul_assoc,← read_mul]
  refine le_trans (visits_demote hr ht l (fun w ↦
    visits_pos hr k (fun v ↦ erase_pos (penalty_nn hr ht) v (nn w)))) ?_
  exact mul_le_mul_of_nonneg_left
    (read_mono hr _ fun w ↦ visits_demote hr ht k (nn w)) (by positivity)

end
end Domino.Checker.Direct.Cuts.Jump
