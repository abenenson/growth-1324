module

public import Growth1324.Lower.TreeGaps

@[expose] public section

/-! Children and promotion on the original primitive contours. -/
namespace Growth1324.Lower.MaskedJoins
open Growth1324.Forest.Trace TreeGaps

theorem outer_pair (a : Tree) : ∃ j, Pair a.val 0 j ∧ j+1 = a.val.length := by
  have len := a.property.2.1
  have bal := (balanced_iff _).mp a.property.1
  have z : height a.val 0 = 0 := by simp [height, balance]
  have first : a.val[0]? = some true := by
    rcases height_step a.val len with h | h
    · exact h.1
    have e := bal.2 (0+1) len
    rw [h.2, z] at e
    omega
  obtain ⟨j, p⟩ := a.property.1.paired.1 _ first
  refine ⟨j, p, le_antisymm p.bound (le_of_not_gt fun lt => ?_)⟩
  apply a.property.2.2 _ (Nat.succ_pos j) lt
  refine ⟨?_, fun k hk => ?_⟩
  · have e := p.back.trans z
    unfold height balance at e
    change (a.val.take (j+1)).count true = (a.val.take (j+1)).count false
    omega
  · rw [List.length_take, Nat.min_eq_left lt.le] at hk
    rw [List.take_take, Nat.min_eq_left hk]
    exact a.property.1.2 _ (hk.trans lt.le)

theorem children_exist (a : Tree) :
    ∃ F : Forest, a.val = true :: (row F ++ [false]) := by
  obtain ⟨j, p, len⟩ := outer_pair a
  obtain ⟨F, e, _⟩ := parse (pair_iff.mp p).2.2.2
  refine ⟨F, ?_⟩
  have one : a.val.take (0+1) = [true] := by
    rw [← List.take_concat_get' _ _ a.property.2.1, (List.getElem?_eq_some_iff.mp p.ends.1).choose_spec]
    rfl
  have t := Growth1324.Forest.Cuts.rank_interval p
  rw [one, ← e] at t
  have h := List.take_concat_get' a.val j p.bound
  rw [len, List.take_length, ← t, (List.getElem?_eq_some_iff.mp p.ends.2.1).choose_spec] at h
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h.symm

noncomputable def children (a : Tree) : Forest := (children_exist a).choose

theorem children_row (a : Tree) : a.val = true :: (row (children a) ++ [false]) :=
  (children_exist a).choose_spec

theorem wrap_pair (u : Bits) (h : Balanced u) :
    Pair (true :: (u ++ [false])) 0 (u.length+1) := by
  apply pair_iff.mpr
  exact ⟨by omega, rfl, by simp, by simpa [interior] using h⟩

theorem wrap_primitive (u : Bits) (h : Balanced u) :
    Primitive (true :: (u ++ [false])) := by
  let w := true :: (u ++ [false])
  have p : Pair w 0 (u.length+1) := wrap_pair u h
  have len : w.length = u.length+1+1 := by simp [w]
  have z : height w 0 = 0 := by simp [height, balance]
  have back : height w w.length = 0 := len.symm ▸ p.back.trans z
  change Primitive w
  refine ⟨(balanced_iff w).mpr ⟨back, ?_⟩, by omega, ?_⟩
  · intro k hk
    by_cases e : k = 0
    · rw [e, z]
    by_cases f : k = w.length
    · rw [f, back]
    exact z ▸ (p.above k (by omega) (by omega)).le
  · intro k hk kl b
    have t := p.above k hk (by omega)
    rw [z] at t
    change Balanced (w.take k) at b
    simp [height, balance, b.1] at t

def node (F : Forest) : Tree :=
  ⟨_, wrap_primitive (row F) (row_balanced F)⟩

theorem node_children (a : Tree) : node (children a) = a :=
  Subtype.ext (children_row a).symm

theorem children_node (F : Forest) : children (node F) = F := by
  have h := children_row (node F)
  exact row_injective (List.append_cancel_right (List.cons.inj h).2.symm)

theorem half_node (F : Forest) : half (node F) = size F + 1 := by
  rw [← (tree_counts _).1]
  change (true :: (row F ++ [false])).count true = _
  simp [row_count]

noncomputable def promote : Forest → Forest
  | [] => []
  | a :: F => children a ++ F

theorem promote_node (A H : Forest) : promote (node A :: H) = A ++ H := by
  simp [promote, children_node]

theorem promote_size (a : Tree) (H : Forest) :
    size (promote (a :: H)) + 1 = size (a :: H) := by
  rw [← node_children a, promote_node, size_append, size_cons, half_node]
  omega

end Growth1324.Lower.MaskedJoins
