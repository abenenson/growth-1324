module

public import Growth1324.Lower.RoundedParents.Boundary

@[expose] public section

/-! Root-preserving selections on both readings of the same list of trees. -/
namespace Growth1324.Lower.RoundedParents
open Growth1324.Forest.Trace TreeGaps

variable {A F G : Forest} {b c : Bits}

theorem Roots.append (u : Roots F b) (v : Roots G c) : Roots (F ++ G) (b ++ c) := by
  induction u with
  | nil => exact v
  | cons hb _ ih =>
    rw [List.cons_append, List.append_assoc]
    exact .cons hb ih

/-- Masks retaining the roots at the ends of their postorder blocks. -/
def EndRoots (F : Forest) (b : Bits) : Prop := Roots (reflect F) b.reverse

theorem EndRoots.nil : EndRoots [] [] := by
  rw [EndRoots, reflect_nil]
  exact .nil

theorem EndRoots.len (h : EndRoots F b) : b.length = size F := by
  simpa [size_reflect] using Roots.len h

theorem EndRoots.cons (hb : b.length = size A) (hc : EndRoots F c) :
    EndRoots (node A :: F) (b ++ [true] ++ c) := by
  rw [EndRoots, show node A :: F = [node A] ++ F by rfl, reflect_append, reflect_node,
    List.reverse_append, List.reverse_append]
  apply Roots.append hc
  simpa using Roots.cons (reverse_length hb) Roots.nil

theorem EndRoots.cons_Y (hb : b.length = size A) (hc : EndRoots F c) :
    projectY (node A :: F) (b ++ [true] ++ c) = node (projectY A b) :: projectY F c := by
  have len : (b ++ [true]).length = size [node A] := by
    rw [List.length_append, hb, size_node]; rfl
  rw [show node A :: F = [node A] ++ F by rfl, projectY_append len hc.len, projectY_node hb]
  rfl

theorem EndRoots.length_Y (h : EndRoots F b) : (projectY F b).length = F.length := by
  rw [projectY, length_reflect, Roots.length_X h, length_reflect]

theorem EndRoots.compose (h : EndRoots F b) (g : EndRoots (projectY F b) c) :
    EndRoots F (liftMask b c) := by
  have len := g.len.trans (size_Y h.len)
  rw [EndRoots, reflect_Y] at g
  rw [EndRoots, ← lift_reverse len]
  exact Roots.compose h g

theorem roots_all (F : Forest) : Roots F (List.replicate (size F) true) := by
  induction F with
  | nil => exact .nil
  | cons t F ih =>
    obtain ⟨A, rfl⟩ := children t
    rw [size_node, List.replicate_add, List.replicate_succ]
    exact .cons (by simp) ih

theorem endRoots_all (F : Forest) : EndRoots F (List.replicate (size F) true) := by
  rw [EndRoots, List.reverse_replicate, ← size_reflect F]
  exact roots_all _

/-- The unique primitive obtained by wrapping the empty forest. -/
def leaf := node []

theorem leaf_row : row [leaf] = [true, false] := rfl

theorem leaf_X : projectX [leaf] [true] = [leaf] ∧ projectX [leaf] [false] = [] :=
  ⟨projectX_all [leaf], projectX_none [leaf]⟩

theorem leaf_Y : projectY [leaf] [true] = [leaf] ∧ projectY [leaf] [false] = [] :=
  ⟨projectY_all [leaf], projectY_none [leaf]⟩

/-- The root-only mask is recorded in the original order, one bit per vertex. -/
def rootsOnly (F : Forest) : Bits :=
  F.flatMap fun t => true :: List.replicate (half t - 1) false

def endsOnly (F : Forest) : Bits :=
  F.flatMap fun t => List.replicate (half t - 1) false ++ [true]

theorem roots_only (F : Forest) : Roots F (rootsOnly F) ∧
    projectX F (rootsOnly F) = List.replicate F.length leaf := by
  induction F with
  | nil => exact ⟨.nil, projectX_empty (F := []) (b := []) rfl rfl⟩
  | cons t F ih =>
    obtain ⟨A, rfl⟩ := children t
    have len : (List.replicate (size A) false).length = size A := by simp
    have e : rootsOnly (node A :: F) =
        (true :: List.replicate (size A) false) ++ rootsOnly F := by
      simp [rootsOnly, half_node]
    rw [e, ih.1.cons_X len, projectX_none, ih.2, List.length_cons, List.replicate_succ]
    exact ⟨.cons len ih.1, rfl⟩

theorem ends_only (F : Forest) : EndRoots F (endsOnly F) ∧
    projectY F (endsOnly F) = List.replicate F.length leaf := by
  induction F with
  | nil => exact ⟨.nil, projectY_empty (F := []) (b := []) rfl rfl⟩
  | cons t F ih =>
    obtain ⟨A, rfl⟩ := children t
    have len : (List.replicate (size A) false).length = size A := by simp
    have e : endsOnly (node A :: F) =
        List.replicate (size A) false ++ [true] ++ endsOnly F := by
      simp [endsOnly, half_node]
    rw [e, EndRoots.cons_Y len ih.1, projectY_none, ih.2, List.length_cons, List.replicate_succ]
    exact ⟨.cons len ih.1, rfl⟩

end Growth1324.Lower.RoundedParents
