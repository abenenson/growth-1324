module

public import Growth1324.Lower.RoundedParents

@[expose] public section

namespace Growth1324.Lower.TreeCoefficients
open TreeGaps RoundedParents
noncomputable section

variable {F G H : Forest}

/-- Replace the last preorder leaf of F by a node with children G.
With no predecessor the forest G stays at top level. -/
def graft (F G : Forest) : Forest :=
  match F with
  | [] => G
  | [a] => [node (graft (MaskedJoins.children a) G)]
  | a :: b :: B => a :: graft (b :: B) G
termination_by size F
decreasing_by
  · obtain ⟨A,rfl⟩ := children a
    rw [node_eq, MaskedJoins.children_node, size_cons, MaskedJoins.half_node]
    omega
  · obtain ⟨A,rfl⟩ := children a
    rw [size_node]
    omega

theorem graft_nil (G : Forest) : graft [] G = G := by rw [graft]

theorem graft_node (F G : Forest) : graft [node F] G = [node (graft F G)] := by
  rw [graft, node_eq, MaskedJoins.children_node]

theorem graft_append (h : G ≠ []) (F H : Forest) :
    graft (F ++ G) H = F ++ graft G H := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    rw [List.cons_append, List.cons_append, ← ih]
    have ne : F ++ G ≠ [] := by simp [h]
    generalize F ++ G = K at *
    cases K with
    | nil => contradiction
    | cons => rw [graft]

theorem spine {P : Forest → Prop} (zero : P []) (one : ∀ F, P F → P [node F])
    (more : ∀ a F, F ≠ [] → P F → P (a :: F)) (F : Forest) : P F := by
  match F with
  | [] => exact zero
  | [a] =>
    obtain ⟨A,rfl⟩ := children a
    exact one A (spine zero one more A)
  | a :: b :: B => exact more a _ (by simp) (spine zero one more (b :: B))
termination_by size F
decreasing_by
  · subst a
    rw [size_node]; omega
  · obtain ⟨A,rfl⟩ := children a
    rw [size_node]; omega

theorem graft_cons (a : Tree) (h : F ≠ []) (G : Forest) :
    graft (a :: F) G = a :: graft F G := graft_append h [a] G

theorem size_graft (F G : Forest) : size (graft F G) = size F + size G := by
  induction F using spine with
  | zero => simp [graft_nil, show size [] = 0 by rfl]
  | one A ih => rw [graft_node, size_node, size_node, ih]; omega
  | more a A h ih => rw [graft_cons a h, size_cons, size_cons, ih, Nat.add_assoc]

theorem length_graft (h : F ≠ []) (G : Forest) : (graft F G).length = F.length := by
  induction F using spine with
  | zero => contradiction
  | one => rw [graft_node]; rfl
  | more a A ha ih => rw [graft_cons a ha, List.length_cons, List.length_cons, ih ha]

theorem graft_empty (F : Forest) : graft F [] = F := by
  induction F using spine with
  | zero => exact graft_nil _
  | one A ih => rw [graft_node, ih]
  | more a A h ih => rw [graft_cons a h, ih]

theorem graft_assoc (F G H : Forest) :
    graft (graft F G) H = graft F (graft G H) := by
  induction F using spine with
  | zero => rw [graft_nil, graft_nil]
  | one A ih => rw [graft_node, graft_node, graft_node, ih]
  | more a A h ih =>
    have ne : graft A G ≠ [] := by
      intro e
      have l := length_graft h G
      simp [e] at l
      exact h (List.length_eq_zero_iff.mp l.symm)
    rw [graft_cons a h, graft_cons a ne, graft_cons a h, ih]

end
end Growth1324.Lower.TreeCoefficients
