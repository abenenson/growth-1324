import Growth1324.Upper.Rounding.Dyadic.SharedWord

/-! Exact small controls for coefficient orientation, rounding and carry guards. -/
namespace Folded.Order.Arithmetic
open Packed

def skew : Table (Fin 2) (Fin 2) := fun i j => if i = 0 ∧ j = 1 then 1 else 0
/-- Transposing either factor changes the first entry of `cross` from 1 to 0. -/
theorem reject_transpose :
    cross skew skew 0 0 = 1 ∧
    cross skew (fun i j => skew j i) 0 0 = 0 ∧
    cross (fun i j => skew j i) skew 0 0 = 0 := by
  norm_num [cross, skew, Fin.sum_univ_two]
/-- Exchanging the reserves 6 and 7 changes the entry of `back8` from 1 to 0. -/
theorem reject_reserve_swap :
    back8 (6, (0 : Fin 1)) (7,0) = 1 ∧ back8 (7, (0 : Fin 1)) (6,0) = 0 := by
  decide
/-- With the bias the number rounds to -1, and without it to another value. -/
theorem reject_omitted_bias :
    rd 60 .nearest (biased (fun _ : Unit => 2^42 - 1) (fun _ => 2^60)) = -1 ∧
    rd 60 .nearest (((2^42 - 1) : ℤ) * 2^60) ≠ -1 := by
  rw [corrected, Fintype.sum_unique]
  decide
/-- A shift that is off by one changes the rounded value, in three examples. -/
theorem reject_wrong_shift :
    rd 60 .nearest (2^59) = 1 ∧ rd 61 .nearest (2^59) = 0 ∧
    rd 59 .nearest (2^60) = 2 ∧ rd 60 .nearest (2^60) = 1 ∧
    rd 30 .nearest (scaledToken 2) = 1 ∧ rd 29 .nearest (scaledToken 2) = 2 := by
  decide

theorem nearest_ties :
    rd 60 .nearest (-(2^59)) = 0 ∧ rd 60 .nearest (-(3*2^59)) = -1 ∧
    rd 60 .nearest (3*2^59) = 2 ∧ rd 30 .nearest (-(2^29)) = 0 := by
  decide
/-- Rounding before the subtraction gives -1 where the direct coefficient is 0. -/
theorem reject_early_round :
    directCoeff (fun _ _ : Unit => 2^10 * 424128020 + 1) (fun _ _ : Unit => 1) 1 () () = 0 ∧
    rd 1 .nearest (2^10 * 424128020) - rd 1 .nearest (2^10 * 424128020 + 1) = -1 := by
  unfold directCoeff directNum cross
  rw [Fintype.sum_unique]
  decide

def singleLane (s t : ℕ) (b x : ℤ) : Slice :=
  ⟨s,1,0,(fun _ => x),(fun _ => .nearest),b,x,b,(delta t .nearest).toNat,low s 1 t⟩

theorem reject_post_offset :
    fitsAll 4 1 (fun _ => 14) = true ∧
    readOK (singleLane 4 2 0 14) 2 14 = false ∧
    readOK (singleLane 4 2 0 13) 2 13 = true := by
  decide

theorem zero_signed :
    readOK (singleLane 3 0 3 (-3)) 0 (-3) = true ∧
    result (singleLane 3 0 3 (-3)) 0 = -3 ∧ delta 0 .nearest = 0 := by
  decide

theorem reject_mask_shift :
    readOK (singleLane 64 59 2 (2^59)) 60 (2^59) = false ∧
    readOK (singleLane 64 60 2 (2^59)) 60 (2^59) = true := by
  decide

def negativeBoundary : Boundary :=
  ⟨singleLane 64 60 2 (-(2^60)),singleLane 33 30 1 (scaledToken (-1)),singleLane 3 0 2 (-2)⟩

theorem signed_addition :
    boundaryOK negativeBoundary (-(2^60)) (-1) (-2) = true ∧
    boundaryOK negativeBoundary (-(2^60)) (-1) 0 = false ∧
    boundaryOK negativeBoundary (-(2^60)) 1 (-2) = false := by
  decide

theorem reject_guard :
    positiveOK (fun _ : Fin 1 => 2^40) (fun _ => 2^40-1) = false ∧
    positiveOK (fun _ : Fin 1 => -(2^40)) (fun _ => -(2^40)) = false ∧
    positiveOK (fun _ : Fin 1 => 2^40) (fun _ => 2^40) = true := by
  decide

end Folded.Order.Arithmetic
