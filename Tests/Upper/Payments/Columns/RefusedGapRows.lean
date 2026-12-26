import Growth1324.Upper.Data.Payments.Columns.Gap
import Growth1324.Upper.Check.Payments.Columns.Gap.GapBlocks

/-! Changed inputs of the row check at site 9690. The state tests change cells 0, 3 and 10.
Two theorems say `true` on purpose: `psiFrom` reads neither
the last weight nor the origin. `rowOK` still checks every weight is in range. -/
set_option Elab.async false
namespace GapReal
open GapRow PayWalk

/-- Replace entry `j` of a stored row by `f` of it. -/
def change (g : List ℕ) (j : ℕ) (f : ℕ → ℕ) : List ℕ := g.set j (f (g.getD j 0))

/-- Replace one cell of a walk. -/
def cell {n : ℕ} (a : Walk n) (t : Fin 11) (c : Fin n × ℤ) : Walk n :=
  ⟨a.origin,a.cells.set t.val c⟩

/-- Move cell `t` to another state and keep its weight. -/
def move {n : ℕ} (a : Walk n) (t : Fin 11) (i : Fin n) : Walk n := cell a t (i,a.cells[t.val].2)

/-- Replace the weight of cell `t`. -/
def weigh {n : ℕ} (a : Walk n) (t : Fin 11) (z : ℤ) : Walk n := cell a t (a.cells[t.val].1,z)

-- The stored row: first entry, last entry, and a row that is one entry short.
theorem first_high : rowOK row 9690 (path 9690) (change (gapAt 9) 0 (· + 1)) = false := by
  decide +kernel
theorem last_high : rowOK row 9690 (path 9690) (change (gapAt 9) 25 (· + 1)) = false := by
  decide +kernel
theorem last_low : rowOK row 9690 (path 9690) (change (gapAt 9) 25 (· - 1)) = false := by
  decide +kernel
theorem short_row : rowOK row 9690 (path 9690) (gapAt 9).dropLast = false := by
  decide +kernel

-- The walk: a wrong state in the first, a middle and the last cell.
theorem state_first : rowOK row 9690 (move (path 9690) 0 0) (gapAt 9) = false := by
  decide +kernel
theorem state_middle : rowOK row 9690 (move (path 9690) 3 0) (gapAt 9) = false := by
  decide +kernel
theorem state_last : rowOK row 9690 (move (path 9690) 10 0) (gapAt 9) = false := by
  decide +kernel

-- The walk: wrong weights, two cells exchanged, and the walk of the next site.
theorem weight_first : rowOK row 9690
    (weigh (path 9690) 0 ((path 9690).cells[0].2 + 1)) (gapAt 9) = false := by decide +kernel
theorem weight_ninth : rowOK row 9690
    (weigh (path 9690) 9 ((path 9690).cells[9].2 + 1)) (gapAt 9) = false := by decide +kernel
theorem weight_negative : rowOK row 9690 (weigh (path 9690) 0 (-1)) (gapAt 9) = false := by
  decide +kernel
theorem weight_large : rowOK row 9690 (weigh (path 9690) 0 1073741825) (gapAt 9) = false := by
  decide +kernel
theorem cells_exchanged : rowOK row 9690
    (cell (cell (path 9690) 0 (path 9690).cells[1]) 1 (path 9690).cells[0]) (gapAt 9) =
      false := by decide +kernel
theorem next_walk : rowOK row 9690 (path 9691) (gapAt 9) = false := by decide +kernel

-- The feature row of the next site.
theorem next_row : rowOK row 9691 (path 9690) (gapAt 9) = false := by decide +kernel

-- Not read by `psiFrom`, so accepted here.
theorem last_weight_unseen : rowOK row 9690
    (weigh (path 9690) 10 ((path 9690).cells[10].2 + 1)) (gapAt 9) = true := by decide +kernel
theorem origin_unseen : rowOK row 9690 ⟨0,(path 9690).cells⟩ (gapAt 9) = true := by
  decide +kernel

end GapReal
