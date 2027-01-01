module

public import Growth1324.Lower.RoundedParents.Closes

@[expose] public section

/-! A retained root separates adjacent projections. -/
namespace Growth1324.Lower.RoundedParents
open Growth1324.Forest.Trace TreeGaps
open Growth1324.Forest.Cuts (rank)

variable {F G : Forest} {b c : Bits}

theorem rank_shift (b c : Bits) (n : Nat) :
    rank (b ++ true :: c) true (shift b.length n) =
      shift (b.count true) (rank (true :: c) true n) := by
  cases n with
  | zero => simp [shift, rank]
  | succ n =>
    rw [shift, ite_eq_right (Nat.succ_ne_zero _), rank, List.take_length_add_append,
      List.count_append]
    simp [shift, rank]

/-- A new list can be appended independently when it starts with a retained open. -/
theorem projectX_append (hb : b.length = size F) (hc : (true :: c).length = size G) :
    projectX (F ++ G) (b ++ true :: c) = projectX F b ++ projectX G (true :: c) := by
  have len : (b ++ true :: c).length = size (F ++ G) := by
    rw [List.length_append, hb, hc, size_append]
  symm
  apply forest_ext (by rw [size_append, size_X hb, size_X hc, size_X len, List.count_append])
  intro i hi
  rw [size_append] at hi
  by_cases e : i < size (projectX F b)
  · obtain ⟨n, h⟩ := occ_exists (e.trans_eq (size_X hb))
    have hn := (occ_bounds h).2
    have hp := (parent_le F n).trans hn.le
    have u : Occ (b ++ true :: c) true i n := by
      simpa using Growth1324.Forest.Cuts.occ_shift [] (true :: c) h
    rw [parent_left _ e, parent_X hb h, parent_X len u, parent_left _ (hn.trans_eq hb)]
    exact (congrArg (List.count true) (List.take_append_of_le_length hp)).symm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
  have hj : j < size (projectX G (true :: c)) := by omega
  obtain ⟨n, h⟩ := occ_exists (hj.trans_eq (size_X hc))
  have hn := (occ_bounds h).2.trans_eq hc
  have u : Occ (b ++ true :: c) true (b.count true + j) (b.length + n) := by
    simpa only [List.append_nil] using Growth1324.Forest.Cuts.occ_shift b [] h
  rw [parent_right _ hj, parent_X hc h, size_X hb, parent_X len u, hb, parent_right _ hn,
    ← hb, rank_shift]

/-- Dually, the left list ends with a retained close. -/
theorem projectY_append (hb : (b ++ [true]).length = size F) (hc : c.length = size G) :
    projectY (F ++ G) (b ++ [true] ++ c) = projectY F (b ++ [true]) ++ projectY G c := by
  have h := reverse_length hb
  rw [List.reverse_append] at h
  change (true :: b.reverse).length = size (reflect F) at h
  unfold projectY
  rw [reflect_append, List.reverse_append, List.reverse_append,
    show [true].reverse ++ b.reverse = true :: b.reverse by rfl,
    projectX_append (reverse_length hc) h, reflect_append]

/-- Root-first masks on a list of trees. Every child mask is unconstrained
apart from its length. -/
inductive Roots : Forest → Bits → Prop
  | nil : Roots [] []
  | cons {A F : Forest} {b c : Bits} (hb : b.length = size A) (hc : Roots F c) :
      Roots (node A :: F) ((true :: b) ++ c)

theorem Roots.len (h : Roots F b) : b.length = size F := by
  induction h with
  | nil => rfl
  | cons hb _ ih => rw [List.length_append, List.length_cons, hb, ih, size_node]

theorem Roots.append_X (h : Roots G c) (hb : b.length = size F) :
    projectX (F ++ G) (b ++ c) = projectX F b ++ projectX G c := by
  cases h with
  | nil => simp [projectX_empty (F := []) (b := []) rfl rfl]
  | cons hd he =>
    rw [List.cons_append]
    apply projectX_append hb
    rw [List.length_cons, List.length_append, hd, he.len, size_node]
    omega

theorem Roots.cons_X {A : Forest} (h : Roots F c) (hb : b.length = size A) :
    projectX (node A :: F) ((true :: b) ++ c) = node (projectX A b) :: projectX F c := by
  have len : (true :: b).length = size [node A] := by
    rw [List.length_cons, hb, size_node]; rfl
  rw [show node A :: F = [node A] ++ F by rfl, h.append_X len, projectX_node hb]
  rfl

theorem Roots.length_X (h : Roots F b) : (projectX F b).length = F.length := by
  induction h with
  | nil => rw [projectX_empty (F := []) (b := []) rfl rfl]
  | cons hb hc ih => rw [hc.cons_X hb, List.length_cons, ih, List.length_cons]

theorem Roots.compose (h : Roots F b) (g : Roots (projectX F b) c) :
    Roots F (liftMask b c) := by
  induction h generalizing c with
  | nil =>
    rw [projectX_empty (F := []) (b := []) rfl rfl] at g
    cases g
    exact .nil
  | @cons A F b d hb hd ih =>
    rw [hd.cons_X hb] at g
    generalize ht : node (projectX A b) = t at g
    cases g with
    | @cons C _ e f he hf =>
      have eq := congrArg half ht
      rw [half_node, half_node, size_X hb] at eq
      have he' : e.length = b.count true := by omega
      rw [lift_append (by simp [he'] : (true :: e).length = (true :: b).count true), liftMask]
      exact .cons ((lift_length b e).trans hb) (ih hf)

end Growth1324.Lower.RoundedParents
