module

public import Growth1324.Lower.TreeCoefficients.Boundary

@[expose] public section

namespace Growth1324.Lower.TreeCoefficients
open TreeGaps RoundedParents Growth1324.Forest.Trace
noncomputable section

abbrev Parts := Forest × Forest

def attach (F : Forest) (P : Parts) : Forest := graft F P.1 ++ P.2

def nextX (x : Bool) (A : Forest) (P : Parts) : Parts :=
  if x then ([], attach [node A] P) else (graft A P.1, P.2)

def nextY (y : Bool) (D R : Forest) : Forest :=
  if y then node D :: R else reflect (graft (reflect R) (reflect D))

/-- The first component carries the roots transferred to any predecessor. -/
def splitX : Forest → Bits → Parts
  | [], _ => ([], [])
  | _ :: _, [] => ([], [])
  | a :: H, x :: b =>
    let J := MaskedJoins.children a
    nextX x (projectX J (b.take (size J))) (splitX H (b.drop (size J)))

variable {J H F : Forest} {b c d : Bits}

theorem split_cons (x : Bool) (hb : b.length = size J) (H : Forest) (c : Bits) :
    splitX (node J :: H) ((x :: b) ++ c) =
      nextX x (projectX J b) (splitX H c) := by
  rw [List.cons_append, splitX, node_eq, MaskedJoins.children_node, ← hb,
    List.take_left, List.drop_left]

theorem attach_next (x : Bool) (F A : Forest) (P : Parts) :
    attach F (nextX x A P) =
      attach (if x then F ++ [node A] else graft F A) P := by
  cases x
  · simp [attach, nextX, graft_assoc]
  · simp [attach, nextX, graft_empty, graft_append (show [node A] ≠ [] by simp)]

theorem split_context (hc : c.length = size H) (hd : d.length = size F) :
    projectX (F ++ H) (d ++ c) = attach (projectX F d) (splitX H c) := by
  induction H generalizing c F d with
  | nil =>
    have : c = [] := List.length_eq_zero_iff.mp hc
    simp [this, splitX, attach, graft_empty]
  | cons a H ih =>
    obtain ⟨J,rfl⟩ := children a
    rw [size_node] at hc
    cases c with
    | nil => rw [List.length_nil] at hc; omega
    | cons x w =>
      rw [List.length_cons] at hc
      have hb : (w.take (size J)).length = size J := by rw [List.length_take]; omega
      have hr : (w.drop (size J)).length = size H := by rw [List.length_drop]; omega
      have hlen : (x :: w.take (size J)).length = size [node J] := by
        rw [List.length_cons, hb, size_node]; rfl
      have hp : (d ++ x :: w.take (size J)).length = size (F ++ [node J]) := by
        rw [List.length_append, hd, hlen, size_append]
      have hw : x :: w = (x :: w.take (size J)) ++ w.drop (size J) := by simp
      rw [hw, split_cons _ hb, attach_next, ← List.append_assoc,
        show F ++ node J :: H = (F ++ [node J]) ++ H by simp, ih hr hp]
      cases x
      · rw [drop_after hd hb]; rfl
      · rw [projectX_append hd hlen, projectX_node hb]; rfl

theorem split_project (hc : c.length = size H) :
    projectX H c = (splitX H c).1 ++ (splitX H c).2 := by
  simpa [attach, projectX_empty (F := []) (b := []) rfl rfl, graft_nil] using
    split_context hc (F := []) (d := []) rfl

theorem projectY_cons (y : Bool) (hb : b.length = size J) (hc : c.length = size H) :
    projectY (node J :: H) (b ++ [y] ++ c) = nextY y (projectY J b) (projectY H c) := by
  change projectY ([node J] ++ H) _ = _
  cases y
  · unfold projectY
    rw [reflect_append, reflect_node, List.reverse_append, List.reverse_append,
      show [false].reverse ++ b.reverse = false :: b.reverse by rfl,
      drop_after (reverse_length hc) (reverse_length hb)]
    simp [nextY, reflect_twice]
  · have hl : (b ++ [true]).length = size [node J] := by
      rw [List.length_append, hb, size_node]; rfl
    rw [projectY_append hl hc, projectY_node hb]; rfl

end
end Growth1324.Lower.TreeCoefficients
