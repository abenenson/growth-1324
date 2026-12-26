import Growth1324.Upper.Rounding.Dyadic.DyadicLift

/-! Repacking identities for a shared word of signed dots and for the final sum. -/
namespace Folded.Order.Arithmetic
open Finset Packed

variable {K : Type} [Fintype K]

/-- Multiply the biased literals by whole coefficient words and subtract one correction. -/
theorem packed_dot (s n : ℕ) (v : K → ℕ) (c : K → Packed.Vec) :
    biased v (fun j => pack s n (c j)) =
      pack s n (fun i => biased v (fun j => c j i)) := by
  simp only [corrected]
  induction n generalizing c with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, ← ih (fun j i => c j (i+1))]
    simp only [pack, mul_add, sum_add_distrib, mul_sum]
    exact congrArg (_ + ·) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem packed_token (s n : ℕ) (u : Packed.Vec) :
    scaledToken (pack s n u) = pack s n (fun i => scaledToken (u i)) := by
  exact (pack_mul s n _ u).symm

theorem packed_sum (s n : ℕ) (u p : Packed.Vec) :
    pack s n (fun i => rd 30 .nearest (scaledToken (u i))) +
      pack s n (fun i => rd 60 .nearest (p i)) =
      pack s n (fun i => Error.combine (u i) (rd 60 .nearest (p i))) := by
  exact (pack_add s n (fun i => rd 30 .nearest (scaledToken (u i)))
    (fun i => rd 60 .nearest (p i))).symm

/-- Construct a readback lane with the real input formed by packed arithmetic. -/
def dotSlice (s n l t : ℕ) (b : ℤ) (v : K → ℕ) (c : K → Packed.Vec) : Slice :=
  ⟨s,n,l,(fun i => biased v (fun j => c j i)),(fun _ => .nearest),b,
    biased v (fun j => pack s n (c j)), pack s n (fun _ => b),
    (pack s n (fun _ => delta t .nearest)).toNat,low s n t⟩

/-- Signed pre-offset lower bound and strict post-offset upper bound suffice. -/
theorem dotSlice_ok (s n l t : ℕ) (b : ℤ) (v : K → ℕ) (c : K → Packed.Vec)
    (ht : t < s) (hl : l < n)
    (lo : ∀ i, i < n → 0 ≤ biased v (fun j => c j i) + base t * b)
    (hi : ∀ i, i < n → biased v (fun j => c j i) + delta t .nearest + base t * b < base s) :
    readOK (dotSlice s n l t b v c) t (biased v (fun j => c j l)) = true := by
  have off := (offset_lt t .nearest).1
  have hp (m : ℕ) : 0 ≤ pack s m (fun _ => delta t .nearest) := by
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact add_nonneg off (mul_nonneg (base_pos s).le ih)
  unfold readOK
  apply decide_eq_true
  refine ⟨ht,hl,rfl,rfl,packed_dot s n v c,rfl,Int.toNat_of_nonneg (hp n),rfl,?_,?_⟩
  · unfold fitsAll
    apply decide_eq_true
    intro i
    refine ⟨lo i.val i.isLt,?_⟩
    exact lt_of_le_of_lt (add_le_add (le_add_of_nonneg_right off) le_rfl) (hi i.val i.isLt)
  unfold fitsAll
  apply decide_eq_true
  intro i
  refine ⟨?_,hi i.val i.isLt⟩
  exact (lo i.val i.isLt).trans (add_le_add (le_add_of_nonneg_right off) le_rfl)

end Folded.Order.Arithmetic
