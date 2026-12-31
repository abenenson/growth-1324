module

public import Growth1324.Upper.Order.Forests

/-! # Survival by partial sums over the cuts

`partialSum R t F` is the survival value of F without the cuts that have more than t trees on the right. One gap after
it gives the survival value of `root t F`, and with t = 0 it is the value at a new opening. So one descending sum over
the cuts of F serves every forest that comes from F by a new first root. -/

@[expose] public section
noncomputable section
open Domino Finset
open scoped Classical

namespace Growth1324.Upper

variable (R : Reader)

/-- The survival value of F without the cuts F = I.join J for which J has more than t trees. -/
def partialSum (R : Reader) (t : ℕ) (F : Domino.Forest) : Mask → ℝ :=
  free R F - (((cuts F).filter fun p => t < trees p.2).map fun p => drop R p.1 (free R p.2)).sum

/-- The same sum by the number of trees on the right. -/
theorem partialSum_eq (t : ℕ) (F : Domino.Forest) :
    partialSum R t F = free R F - ∑ j ∈ Ioc t (trees F), drop R (front j F) (free R (rear j F)) := by
  have index : Ioc t (trees F) = (range (trees F + 1)).filter fun j => t < j := by
    ext j
    simp only [mem_Ioc, mem_filter, mem_range]
    omega
  rw [partialSum, sum_filter_map, sum_cuts, index, sum_filter]
  refine congrArg (free R F - ·) (sum_congr rfl fun j hj => ?_)
  have hj : trees (rear j F) = j := by
    have := mem_range.1 hj
    rw [trees_rear]
    omega
  simp only [hj]

/-- Without trees to take away, the partial sum is the survival value. -/
theorem partialSum_of_trees_le {t : ℕ} {F : Domino.Forest} (h : trees F ≤ t) : partialSum R t F = free R F := by
  rw [partialSum_eq, Ioc_eq_empty_of_le h, sum_empty, sub_zero]

/-- One more cut. -/
theorem partialSum_succ {t : ℕ} {F : Domino.Forest} (h : t < trees F) :
    partialSum R t F = partialSum R (t + 1) F - drop R (front (t + 1) F) (free R (rear (t + 1) F)) := by
  have index : Ioc t (trees F) = insert (t + 1) (Ioc (t + 1) (trees F)) := by
    ext j
    simp only [mem_Ioc, mem_insert]
    omega
  rw [partialSum_eq, partialSum_eq, index, sum_insert (by simp), sub_sub, add_comm]

/-- The cut with everything on the right has the empty forest on the left. The other cuts have two nonempty parts. -/
theorem partialSum_split (t : ℕ) (F : Domino.Forest) : partialSum R t F =
    free R F - (if t < trees F then drop R .nil (free R F) else 0) -
      ∑ j ∈ Ioo t (trees F), drop R (front j F) (free R (rear j F)) := by
  by_cases h : t < trees F
  · have index : Ioc t (trees F) = insert (trees F) (Ioo t (trees F)) := by
      ext j
      simp only [mem_Ioc, mem_Ioo, mem_insert]
      omega
    rw [partialSum_eq, index, sum_insert (by simp), front_of_trees_le le_rfl, rear_of_trees_le le_rfl, ite_eq_left h,
      sub_sub]
  · rw [partialSum_of_trees_le R (not_lt.1 h), ite_eq_right h, Ioo_eq_empty_of_le (not_lt.1 h), sum_empty, sub_zero,
      sub_zero]

/-- The survival value of a forest from the forest without its first root. -/
theorem free_node_partialSum (A B : Domino.Forest) :
    free R (.node A B) = gap R (partialSum R (trees B) (A.join B)) := by
  have cut (J : Domino.Forest) : J ≠ .nil ↔ 0 < trees J := by
    rw [Nat.pos_iff_ne_zero, ne_eq, ne_eq, trees_eq_zero]
  have left : (((cuts A).filter fun p => p.2 ≠ .nil).map fun p => drop R p.1 (free R (p.2.join B))).sum =
      ∑ k ∈ Ioc 0 (trees A), drop R (front k A) (free R ((rear k A).join B)) := by
    have index : Ioc 0 (trees A) = (range (trees A + 1)).filter fun k => 0 < k := by
      ext k
      simp only [mem_Ioc, mem_filter, mem_range]
      omega
    rw [sum_filter_map, sum_cuts, index, sum_filter]
    refine sum_congr rfl fun k hk => ?_
    have hk : trees (rear k A) = k := by
      have := mem_range.1 hk
      rw [trees_rear]
      omega
    have cut : rear k A ≠ .nil ↔ 0 < k := by rw [cut, hk]
    simp only [cut]
  have shift : Ioc (trees B) (trees (A.join B)) = (Ioc 0 (trees A)).map (addRightEmbedding (trees B)) := by
    rw [map_add_right_Ioc, zero_add, trees_join]
  rw [free_node, left, partialSum_eq, shift, sum_map]
  simp only [addRightEmbedding_apply, front_add, rear_add]

/-- Z(F) = Γ G(t, F'), where F' is F without its first root and F has t + 1 trees. -/
theorem free_root (t : ℕ) (F : Domino.Forest) : free R (root t F) = gap R (partialSum R t F) := by
  rw [root, free_node_partialSum, join_front_rear, trees_rear]
  obtain h | h := le_total t (trees F)
  · rw [min_eq_left h]
  · rw [min_eq_right h, partialSum_of_trees_le R le_rfl, partialSum_of_trees_le R h]

/-- The same for a given forest F. -/
theorem free_eq_gap {F : Domino.Forest} (h : F ≠ .nil) :
    free R F = gap R (partialSum R (trees F - 1) (unroot F)) := by
  rw [← free_root, root_unroot h]

/-- U(F) = G(0, F). -/
theorem child_eq_partialSum (F : Domino.Forest) : child R F = partialSum R 0 F := by
  rw [child_eq, partialSum, sum_filter_map, sum_filter_map]
  simp only [Nat.pos_iff_ne_zero, ne_eq, trees_eq_zero]

end Growth1324.Upper
