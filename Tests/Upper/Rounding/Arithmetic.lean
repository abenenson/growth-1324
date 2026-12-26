import Growth1324.Upper.Rounding.Dual.RowBound

/-! Tiny symbolic regressions. Each rejection is a proved proposition. -/
noncomputable section
namespace Folded
open Signed (Kernel)
open Signed.Gap.RealGap

def left : Vec (Fin 2 × Unit) := fun j => if j.1 = 0 then 1 else 0
def right : Vec (Fin 2 × Unit) := fun j => if j.1 = 0 then 0 else 1

theorem wrong_tail :
    dot (mv (tr tails) right) (diff left) ≠ dot right left := by
  norm_num [dot, mv, Fintype.sum_prod_type, Fin.sum_univ_two, tails, tr,
    left, right, diff, before]

theorem bad_reciprocal :
    ¬ Guard (fun _ : Unit => (1:ℝ)) (fun _ => 1/2) := by
  intro h
  have ht := h.reciprocal ()
  norm_num at ht

theorem one_short :
    ¬ Guard (fun _ : Unit => (1:ℝ) / 2^40) (fun _ => (2^80 - 1) / 2^40) := by
  intro h
  have ht := h.reciprocal ()
  norm_num at ht

theorem guard_needed :
    let H : Mat Empty Unit := fun _ _ => 0
    let v : Vec Unit := fun _ => 1
    dot v v > gauge free H v v * length (mv (W free H (fun _ => 1/2) H) v) := by
  dsimp only
  rw [W_apply]
  norm_num [dot, gauge, gaugeSq, energy, length, mv, free, dual, pair,
    Fintype.sum_sum_type, eye, Real.sqrt_div]
  rw [(Real.sqrt_eq_iff_eq_sq (by norm_num : (0:ℝ) ≤ 4) (by norm_num : (0:ℝ) ≤ 2)).mpr (by norm_num)]
  norm_num

theorem negative_weights :
    ¬ Guard (fun _ : Unit => (-1:ℝ)) (fun _ => -1) := by
  intro h
  have ht := h.positive ()
  norm_num at ht

theorem negative_slack :
    energy (fun _ : Unit => (1:ℝ)) ≤ (-1:ℝ)^2 ∧
    ¬ (length (fun _ : Unit => (1:ℝ)) ≤ -1) := by
  norm_num [energy, length]

theorem signed_residual :
    let P : Mat Unit Unit := fun _ _ => 1
    let T : Mat Unit Unit := fun _ _ => 2
    let B : Kernel Unit := fun _ => []
    let ρ := residual (1/2) B P T ()
    ρ () = -3/2 ∧ dot ρ (fun _ => -1) = 3/2 ∧
      dot (fun j => |ρ j|) (fun _ => -1) ≠ dot ρ (fun _ => -1) := by
  norm_num [residual, token, row, dot, mm, tr]

def upper : Mat (Fin 2) (Fin 2) := fun i j => if i = 0 ∧ j = 1 then 1 else 0

theorem wrong_transpose :
    projected upper upper 0 0 = 1 ∧ mm upper upper 0 0 = 0 := by
  norm_num [projected, mm, dot, tr, upper, Fin.sum_univ_two]

theorem wrong_adjoint :
    mv (tr upper) (fun _ => 1) 0 ≠ mv upper (fun _ => 1) 0 := by
  norm_num [mv, dot, tr, upper, Fin.sum_univ_two]

theorem duplicates (v : ℝ) :
    token (fun _ => [((),1/4),((),1/2)]) (fun _ => v) () = 3/4 * v := by
  norm_num [token, row]
  ring

theorem dropping_duplicate :
    token (fun _ => [((),1/4),((),1/2)]) (fun _ => 1) () ≠
      token (fun _ => [((),1/4)]) (fun _ => 1) () := by
  norm_num [token, row]

theorem close_routes :
    takeClose (fun r => (r.val : ℤ) + 1) 0 = 0 ∧
    takeClose (fun r => (r.val : ℤ) + 1) 6 = 6 ∧
    takeClose (fun r => (r.val : ℤ) + 1) 7 = 8 ∧
    Floor.inc 7 = 7 ∧ closeSource 6 ≠ 6 := by
  decide

theorem wrong_last_block :
    Packed.fall 1 (fun t => (t : ℤ) + 1) 7 ≠
      takeClose (fun r => (r.val : ℤ) + 1) 7 := by
  decide

theorem overflow_after_offset :
    Packed.Fits 3 1 (fun _ => 5) ∧
    ¬ Packed.Fits 3 1 (Packed.adjusted 2 0 (fun _ => .up) (fun _ => 5)) := by
  constructor
  · intro i _
    change (0:ℤ) ≤ 5 ∧ (5:ℤ) < Packed.base 3
    decide
  · intro h
    exact (by decide : ¬ (0 ≤ Packed.adjusted 2 0 (fun _ => .up) (fun _ => 5) 0 ∧
      Packed.adjusted 2 0 (fun _ => .up) (fun _ => 5) 0 < Packed.base 3)) (h 0 (by decide))

theorem zero_rule (x : ℤ) (m : Packed.Mode) :
    Packed.rd 0 m x = x ∧ Packed.delta 0 .nearest = 0 ∧
      Packed.delta 0 .nearest ≠ Packed.base (0-1) := by
  exact ⟨Packed.zero_shift m x, by decide, by decide⟩


theorem transposed_fold :
    let P : Mat Unit (Fin 2) := fun _ j => if j = 0 then 1 else 0
    let B : Kernel Unit := fun _ => []
    mv upper (residual (1/2) B P upper ()) 0 ≠
      folded (1/2) B P (tr upper) upper () 0 := by
  norm_num [mv, residual, folded, field, projected, token, row, mm, tr, dot, upper,
    Fin.sum_univ_two]

theorem exact_reciprocal :
    Guard (fun _ : Unit => (2:ℝ)) (fun _ => 1/2) := by
  constructor <;> intro j <;> norm_num

end Folded
