module

public import Growth1324.Lower.BlockRenewal.Board

@[expose] public section

/-! A restricted test can use all projected tree data. Its application
obligation concerns only the forbidden nesting in the physical contour. -/
namespace Growth1324.Lower.BlockRenewal
open Growth1324.Forest.Trace TreeGaps DecoratedStacks
noncomputable section
variable {D : Library}

abbrev Test (D : Library) := Index D → List (Index D) → Bits → Prop

structure IsPrimitive (Q : Test D) (I : Index D) (J : List (Index D)) (s : Bits) : Prop where
  left : s.count true = vertices D I.val
  right : s.count false = vertices D (shapes J)
  marked : Marked (treeEnds D I.val (shapes J)) s
  simple : Simple (blockEnds I J) s
  restricted : Q I J s

abbrev Prim (Q : Test D) (I : Index D) :=
  {a : List (Index D) × Bits // IsPrimitive Q I a.1 a.2}

def Excludes (Q : Test D) : Prop :=
  ∀ (x : Reading D true) (y : List (Reading D false)) (d : Runs),
    side true d = runsOf x.marks → side false d = runsOf (lower y) →
    IsPrimitive Q x.index (view y) (bits d) →
    ¬ Growth1324.Forest.Bundle.Crossing (contour x.block.val (glue (dest y)) (expand d))

abbrev Realization (Q : Test D) :=
  Σ x : Reading D true, Σ a : Prim Q x.index, Fiber view a.val.1

namespace Realization
variable {Q : Test D} (z : Realization Q)
def X := z.1
def Y := z.2.2.val
def word := z.2.1.val.2

theorem ok : IsPrimitive Q z.X.index (view z.Y) z.word := by
  rw [Y, z.2.2.property]
  exact z.2.1.property

theorem exists_runs : ∃ d, bits d = z.word ∧ side true d = runsOf z.X.marks ∧
    side false d = runsOf (lower z.Y) := by
  apply interleave
  · rw [runs_length _ D true, z.X.stats, z.ok.left]
  · rw [runs_length _ D false, lower_stats, z.ok.right]

def runs := z.exists_runs.choose
theorem letters : bits z.runs = z.word := z.exists_runs.choose_spec.1
theorem left : side true z.runs = runsOf z.X.marks := z.exists_runs.choose_spec.2.1
theorem right : side false z.runs = runsOf (lower z.Y) := z.exists_runs.choose_spec.2.2
def board : Board D := ⟨z.X.block.val, dest z.Y, expand z.runs⟩

theorem joined : z.board.joined := by
  have h := lift_join z.left z.right
  rw [z.X.trees, lower_trees] at h
  exact h

theorem legal (h : Excludes Q) : z.board.legal :=
  ⟨join_iff.mp z.joined, h z.X z.Y z.runs z.left z.right (by rw [z.letters]; exact z.ok)⟩

theorem atomic : z.board.atomic := by
  refine ⟨z.joined, ?_, (block_track z.left z.right).simple ?_⟩
  · intro e
    have a := z.joined.1
    rw [e, List.count_nil] at a
    exact z.X.block.property.1 (size_zero a.symm)
  · rw [z.letters]
    exact z.ok.simple

theorem weight {p : ℝ} (hp : p < 1) :
    projectedV D p z.X.index.val (shapes (view z.Y)) z.word =
      V p z.board.x (glue z.board.y) z.board.s := by
  have h := lift_weight z.left z.right D hp
  rw [z.letters, z.X.stats, lower_stats, z.X.trees, lower_trees] at h
  exact h

theorem freeTrack : Track z.runs (treeEnds D z.X.index.val (shapes (view z.Y)))
    (physical z.board.x (glue z.board.y)) := by
  have h := tree_track z.left z.right D
  rw [z.X.stats, lower_stats, z.X.trees, lower_trees] at h
  exact h

theorem contacts : Marked (treeEnds D z.X.index.val (shapes (view z.Y))) (bits z.runs) := by
  rw [z.letters]
  exact z.ok.marked

theorem ext {a b : Realization Q} (x : a.X = b.X) (y : a.Y = b.Y) (s : a.word = b.word) :
    a = b := by
  obtain ⟨i,⟨⟨j,u⟩,h⟩,⟨l,e⟩⟩ := a
  obtain ⟨i',⟨⟨j',u'⟩,h'⟩,⟨l',e'⟩⟩ := b
  change i = i' at x
  change l = l' at y
  change u = u' at s
  change view l = j at e
  change view l' = j' at e'
  subst i' l' u' j j'
  rfl

theorem injective : Function.Injective (board (Q := Q)) := by
  intro a b e
  have x := congrArg Board.x e
  have y := congrArg Board.y e
  have h := b.freeTrack
  rw [← x, ← y] at h
  have eq := recover a.freeTrack h a.contacts b.contacts (congrArg Board.s e)
  apply ext
  · exact Reading.unique_runs (Subtype.ext x) (by rw [← a.left, ← b.left, eq])
  · apply lower_unique y
    exact marks_unique (by rw [lower_trees, lower_trees]; exact congrArg glue y)
      (by rw [← a.right, ← b.right, eq])
  · rw [← a.letters, ← b.letters, eq]

end Realization
end
end Growth1324.Lower.BlockRenewal
