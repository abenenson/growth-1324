module

public import Growth1324.Lower.TreeCoefficients.Graft

@[expose] public section

namespace Growth1324.Lower.TreeCoefficients
open TreeGaps RoundedParents Growth1324.Forest.Trace
open Growth1324.Forest.Cuts (rank)
noncomputable section
variable {F G : Forest} {i : ℕ} {b c : Bits}

theorem graft_left (G : Forest) (hi : i < size F) :
    parentRank (graft F G) i = parentRank F i := by
  induction F using spine generalizing i with
  | zero => exact (Nat.not_lt_zero i hi).elim
  | one A ih =>
    rw [graft_node]
    cases i with
    | zero => rfl
    | succ j =>
      rw [size_node, show size [] = 0 by rfl] at hi
      have hj : j < size A := by omega
      rw [parent_child [] (show j < size (graft A G) by rw [size_graft]; omega),
        parent_child [] hj, ih hj]
  | more a A h ih =>
    rw [graft_cons a h]
    change parentRank ([a] ++ graft A G) i = parentRank ([a] ++ A) i
    change i < size ([a] ++ A) at hi
    rw [size_append] at hi
    by_cases lt : i < size [a]
    · rw [parent_left _ lt, parent_left _ lt]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
    have hj : j < size A := by omega
    rw [parent_right [a] (show j < size (graft A G) by rw [size_graft]; omega),
      parent_right [a] hj, ih hj]

theorem graft_right (F : Forest) (hi : i < size G) :
    parentRank (graft F G) (size F + i) = size F + parentRank G i := by
  induction F using spine with
  | zero => simp [graft_nil, show size [] = 0 by rfl]
  | one A ih =>
    rw [graft_node, size_node, show size [] = 0 by rfl, Nat.add_zero,
      show size A + 1 + i = size A + i + 1 by omega,
      parent_child [] (show size A + i < size (graft A G) by rw [size_graft]; omega), ih]
    omega
  | more a A h ih =>
    have pos : size A ≠ 0 := fun e => h (empty_of_size e)
    rw [graft_cons a h]
    change parentRank ([a] ++ graft A G) (size ([a] ++ A) + i) = size ([a] ++ A) + _
    rw [size_append, Nat.add_assoc, parent_right [a]
      (show size A + i < size (graft A G) by rw [size_graft]; omega), ih,
      shift, ite_eq_right (by omega)]
    omega

/-- Omitting a top root transfers all its projected child roots to the
last retained open on the left. Its mask need not retain any root. -/
theorem drop_after (hb : b.length = size F) (hc : c.length = size G) :
    projectX (F ++ [node G]) (b ++ false :: c) = graft (projectX F b) (projectX G c) := by
  have len : (b ++ false :: c).length = size (F ++ [node G]) := by
    rw [List.length_append, List.length_cons, hb, hc, size_append, size_node]; rfl
  symm
  apply forest_ext (by rw [size_graft, size_X hb, size_X hc, size_X len, List.count_append]; simp)
  intro i hi
  rw [size_graft] at hi
  by_cases e : i < size (projectX F b)
  · obtain ⟨n,h⟩ := occ_exists (e.trans_eq (size_X hb))
    have hn := (occ_bounds h).2
    have hp := (parent_le F n).trans hn.le
    have u : Occ (b ++ false :: c) true i n := by
      simpa using Growth1324.Forest.Cuts.occ_shift [] (false :: c) h
    rw [graft_left _ e, parent_X hb h, parent_X len u, parent_left _ (hn.trans_eq hb)]
    exact (congrArg (List.count true) (List.take_append_of_le_length hp)).symm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
  have hj : j < size (projectX G c) := by omega
  obtain ⟨n,h⟩ := occ_exists (hj.trans_eq (size_X hc))
  have hn := (occ_bounds h).2.trans_eq hc
  have h' : Occ (false :: c) true j (n+1) := by simpa [occ_iff] using h
  have u : Occ (b ++ false :: c) true (b.count true + j) (b.length + (n+1)) := by
    simpa only [List.append_nil] using Growth1324.Forest.Cuts.occ_shift b [] h'
  have lt : n+1 < size [node G] := by rw [size_node]; omega
  rw [graft_right _ hj, parent_X hc h, size_X hb, parent_X len u, hb, parent_right _ lt,
    parent_child [] hn, shift, ite_eq_right (Nat.succ_ne_zero _), ← hb, rank,
    rank, List.take_length_add_append, List.count_append]
  simp

end
end Growth1324.Lower.TreeCoefficients
