module

public import Growth1324.Lower.RoundedParents.Reflect

@[expose] public section

/-! Postorder masks are supplied in original close order. -/
namespace Growth1324.Lower.RoundedParents
open Growth1324.Forest.Trace TreeGaps
open Growth1324.Forest.Cuts (rank)
noncomputable section

variable {F : Forest} {b c : Bits} {l n : Nat}

def projectY (F : Forest) (b : Bits) := reflect (projectX (reflect F) b.reverse)

/-- The argument is a left-to-right close offset. The result is its parent's
one-based close rank from the right, with zero for a root. -/
def closeParent (F : Forest) (n : Nat) :=
  parentRank (reflect F) (size F - (n+1))

theorem reverse_length (hb : b.length = size F) :
    b.reverse.length = size (reflect F) := by rw [List.length_reverse, hb, size_reflect]

theorem reflect_Y (F : Forest) (b : Bits) :
    reflect (projectY F b) = projectX (reflect F) b.reverse := reflect_twice _

theorem size_Y (hb : b.length = size F) : size (projectY F b) = b.count true := by
  rw [projectY, size_reflect, size_X (reverse_length hb), List.count_reverse]

theorem parent_Y (hb : b.length = size F) (h : Occ b true l n) :
    closeParent (projectY F b) l = rank b.reverse true (closeParent F n) := by
  rw [closeParent, reflect_Y, size_Y hb, parent_X (reverse_length hb) (occ_reverse h), hb]
  rfl

theorem close_twice (hb : b.length = size F) (hc : c.length = b.count true)
    (h : Occ b true l n) :
    rank c.reverse true (closeParent (projectY F b) l) =
      rank (liftMask b c).reverse true (closeParent F n) := by
  have len : c.reverse.length = b.reverse.count true := by simpa using hc
  rw [parent_Y hb h, ← lift_reverse hc, lift_rank len]

theorem compose_Y (hb : b.length = size F) (hc : c.length = b.count true) :
    projectY (projectY F b) c = projectY F (liftMask b c) := by
  have len : c.reverse.length = b.reverse.count true := by simpa using hc
  rw [projectY, reflect_Y, compose_X (reverse_length hb) len, lift_reverse hc]
  rfl

theorem projectY_empty (hb : b.length = size F) (hz : b.count true = 0) :
    projectY F b = [] := empty_of_size ((size_Y hb).trans hz)

theorem projectY_none (F : Forest) : projectY F (List.replicate (size F) false) = [] := by
  rw [projectY, List.reverse_replicate, ← size_reflect F, projectX_none, reflect_nil]

theorem projectY_all (F : Forest) : projectY F (List.replicate (size F) true) = F := by
  rw [projectY, List.reverse_replicate, ← size_reflect F, projectX_all, reflect_twice]

theorem projectY_drop_root (hb : b.length = size F) :
    projectY [node F] (b ++ [false]) = projectY F b := by
  rw [projectY, reflect_node, List.reverse_append]
  exact congrArg reflect (projectX_drop_root (reverse_length hb))

theorem projectY_node (hb : b.length = size F) :
    projectY [node F] (b ++ [true]) = [node (projectY F b)] := by
  rw [projectY, reflect_node, List.reverse_append,
    show [true].reverse ++ b.reverse = true :: b.reverse by rfl,
    projectX_node (reverse_length hb), reflect_node]
  rfl

end
end Growth1324.Lower.RoundedParents
