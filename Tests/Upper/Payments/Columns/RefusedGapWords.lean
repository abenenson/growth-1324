import Growth1324.Upper.Check.Payments.Columns.Gap.SizesReached

/-! Changed and missing inputs of the block check. -/
open Lean Elab Command in
run_cmd do
  if autoImplicit.get (← getOptions) then throwError "autoImplicit is on"

namespace GapColumns
open PayPack GapReal
open P9Leaf (field)
noncomputable section

/-- The words with the lowest bit of entry `i` of column `j` changed. -/
def bent (j i : ℕ) : List ℕ :=
  gapWords.set j (Nat.xor (gapWords.getD j 0) (Nat.pow 2 (Nat.mul 480 i)))

/-- The words without the stored row of site `i`: its 26 fields are zero. -/
def erased (i : ℕ) : List ℕ := gapWords.map fun w =>
  Nat.sub w (Nat.mul (field 480 w i) (Nat.pow 2 (Nat.mul 480 i)))

/-- The feature rows without the one of site `s`. -/
def without (s : ℕ) (i : Fin 16796) : List ℕ := if i.val = s then [] else row i

/-- The default of a missing walk in `PayTab.walkAt`. -/
def stay (i : Fin 16796) : PayWalk.Walk 16796 := ⟨i,Vector.replicate 11 (i,0)⟩

/-- One walk replaced. -/
def detour (s : ℕ) (a : PayWalk.Walk 16796) (i : Fin 16796) : PayWalk.Walk 16796 :=
  if i.val = s then a else path i

/-- A size of a column replaced. -/
def resized (j s : ℕ) : List ℕ := gapSizes.set j s

-- The unchanged blocks of the controls.
theorem plain_first : real 0 6 = true := by decide +kernel
theorem plain_last : real 262 28 = true := by decide +kernel

-- Change columns 0 and 25 at the first site, and column 25 at the last site.
theorem bent_first : block row path gapSizes (bent 0 0) 64 0 1 = false := by decide +kernel
theorem bent_corner : block row path gapSizes (bent 25 0) 64 0 1 = false := by decide +kernel
theorem bent_last : block row path gapSizes (bent 25 16795) 64 262 28 = false := by
  decide +kernel

-- A missing stored row, a missing column, and a site past the last one.
theorem erased_row : block row path gapSizes (erased 5) 64 0 6 = false := by decide +kernel
theorem no_column : block row path gapSizes gapWords.dropLast 64 0 1 = false := by
  decide +kernel
theorem past_end : real 262 29 = false := by decide +kernel

-- A missing feature row, of the site itself or of a cell of its walk, and a missing walk.
theorem no_row : block (without 0) path gapSizes gapWords 64 0 1 = false := by decide +kernel
theorem no_cell : block (without (path 0).cells[5].1.val) path gapSizes gapWords 64 0 1 =
    false := by decide +kernel
theorem no_walk : block row (detour 1 (stay 1)) gapSizes gapWords 64 0 2 = false := by
  decide +kernel
theorem next_walk : block row (detour 1 (path 2)) gapSizes gapWords 64 0 2 = false := by
  decide +kernel

-- A size one too small is refused at the site of the peak, and one too large has no peak there.
theorem small_size : block row path (resized 0 (Nat.pred (gapSizes.getD 0 0))) gapWords 64 0 1 =
    false := by decide +kernel
theorem large_size : hits bias (fun _ => ((PayOrig.columns.psi 0).1,
    (PayOrig.columns.psi 0).2+1)) 0 0 = false := by decide +kernel

-- A changed field of the feature bank: the last entry of site 63.
theorem bent_feature : rowsSame row
    (Nat.xor features (Nat.pow 2 (Nat.mul 44 1663))) 0 1 = false := by decide +kernel

end
end GapColumns
