module

public import Growth1324.Upper.Table.Survival

@[expose] public section

/-! # The seven gaps

The numbers of this module are defined in `Survival`. The theorems say that the values of each
gap follow from those of the gap before, that every function plus `1/2` lies between 0 and 1, and
that the function after the last gap is at most 0 at every site and for every nonempty forest with
at most nine vertices. The forests are treated in six parts of 1153 fields. -/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Growth1324.Upper.Table

/-- The rows for the empty forest are the first fields of the columns. -/
theorem rows_ok : allBelow 256 (fun n =>
    sameList (weightRow endColumn zeroColumn (2 * n)) (rows.get n)) = true := by decide +kernel

/-- Each of the trees follows from the one before. -/
def boundsOK (rows : Tree (List Nat)) : List (Tree Nat) → Tree Nat → Bool
  | [], _ => true
  | k :: r, v => and ((Tree.zip Nat.beq k (descendUp rows v)).all id) (boundsOK rows r k)

/-- The upper values for the probabilities of one to nine descents. -/
theorem descent_bounds : boundsOK rows descentBounds (rows.map fun _ => one60) = true := by
  decide +kernel

/-- One of the six parts of the forests. -/
noncomputable def part (p : Nat) : Range where
  mask := partMask
  ones := partOnes
  guard := partGuard
  shift := Nat.mul 147584 p

/-- From the gap `g` to the gap `g + 1` for the part `p` of the forests. -/
noncomputable def gapBatch (g p : Nat) : Bool := stepOK (part p) givenS givenAlpha givenQ.get rows
  descentBounds (gapValue g) (gapValue (Nat.succ g))

/-- After the last gap, for the part `p` of the forests. Field 0 is the empty forest. -/
noncomputable def lastBatch (p : Nat) : Bool := lastOK (part p)
  (cond (Nat.beq p 0) partNonempty partMask) rows descentBounds (gapValue 7)

theorem gap_1_0 : gapBatch 1 0 = true := by decide +kernel
theorem gap_1_1 : gapBatch 1 1 = true := by decide +kernel
theorem gap_1_2 : gapBatch 1 2 = true := by decide +kernel
theorem gap_1_3 : gapBatch 1 3 = true := by decide +kernel
theorem gap_1_4 : gapBatch 1 4 = true := by decide +kernel
theorem gap_1_5 : gapBatch 1 5 = true := by decide +kernel
theorem gap_2_0 : gapBatch 2 0 = true := by decide +kernel
theorem gap_2_1 : gapBatch 2 1 = true := by decide +kernel
theorem gap_2_2 : gapBatch 2 2 = true := by decide +kernel
theorem gap_2_3 : gapBatch 2 3 = true := by decide +kernel
theorem gap_2_4 : gapBatch 2 4 = true := by decide +kernel
theorem gap_2_5 : gapBatch 2 5 = true := by decide +kernel
theorem gap_3_0 : gapBatch 3 0 = true := by decide +kernel
theorem gap_3_1 : gapBatch 3 1 = true := by decide +kernel
theorem gap_3_2 : gapBatch 3 2 = true := by decide +kernel
theorem gap_3_3 : gapBatch 3 3 = true := by decide +kernel
theorem gap_3_4 : gapBatch 3 4 = true := by decide +kernel
theorem gap_3_5 : gapBatch 3 5 = true := by decide +kernel
theorem gap_4_0 : gapBatch 4 0 = true := by decide +kernel
theorem gap_4_1 : gapBatch 4 1 = true := by decide +kernel
theorem gap_4_2 : gapBatch 4 2 = true := by decide +kernel
theorem gap_4_3 : gapBatch 4 3 = true := by decide +kernel
theorem gap_4_4 : gapBatch 4 4 = true := by decide +kernel
theorem gap_4_5 : gapBatch 4 5 = true := by decide +kernel
theorem gap_5_0 : gapBatch 5 0 = true := by decide +kernel
theorem gap_5_1 : gapBatch 5 1 = true := by decide +kernel
theorem gap_5_2 : gapBatch 5 2 = true := by decide +kernel
theorem gap_5_3 : gapBatch 5 3 = true := by decide +kernel
theorem gap_5_4 : gapBatch 5 4 = true := by decide +kernel
theorem gap_5_5 : gapBatch 5 5 = true := by decide +kernel
theorem gap_6_0 : gapBatch 6 0 = true := by decide +kernel
theorem gap_6_1 : gapBatch 6 1 = true := by decide +kernel
theorem gap_6_2 : gapBatch 6 2 = true := by decide +kernel
theorem gap_6_3 : gapBatch 6 3 = true := by decide +kernel
theorem gap_6_4 : gapBatch 6 4 = true := by decide +kernel
theorem gap_6_5 : gapBatch 6 5 = true := by decide +kernel
theorem last_0 : lastBatch 0 = true := by decide +kernel
theorem last_1 : lastBatch 1 = true := by decide +kernel
theorem last_2 : lastBatch 2 = true := by decide +kernel
theorem last_3 : lastBatch 3 = true := by decide +kernel
theorem last_4 : lastBatch 4 = true := by decide +kernel
theorem last_5 : lastBatch 5 = true := by decide +kernel

end Growth1324.Upper.Table
