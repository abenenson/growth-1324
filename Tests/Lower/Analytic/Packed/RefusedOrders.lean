module

public import Growth1324.Lower.Analytic.Slope.Packed.Strict.LastOrder

/-! # Controls of the strict check

Requires `autoImplicit = false`. The check of one order must refuse a wrong integer, a missing integer and a wrong
earlier coefficient. The small order 2 is used, so that each control costs little, and order 18 for the last place. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Strict
open Det Forest
set_option Elab.async false
set_option maxRecDepth 100000

/-- The list with the entry at `i` moved: the lower end by `x`, the upper end by `y`. -/
noncomputable def moved (L : List (ℤ × ℤ)) (i : ℕ) (x y : ℤ) : List (ℤ × ℤ) := L.modify i fun p ↦ (p.1+x,p.2+y)

theorem holds_two : orderS scaleData.flat.cell 1 Pack.jetL = true := by decide +kernel
theorem refuses_low : orderS scaleData.flat.cell 1 (moved Pack.jetL 2 1 0) = false := by decide +kernel
theorem refuses_high : orderS scaleData.flat.cell 1 (moved Pack.jetL 2 0 (-1)) = false := by decide +kernel
/-- A wider cell is refused as well. The check is an equality and not an enclosure. -/
theorem refuses_wide : orderS scaleData.flat.cell 1 (moved Pack.jetL 2 (-1) 1) = false := by decide +kernel
theorem refuses_short : orderS scaleData.flat.cell 1 (Pack.jetL.take 2) = false := by decide +kernel
theorem refuses_empty : orderS scaleData.flat.cell 1 [] = false := by decide +kernel
theorem refuses_early : orderS scaleData.flat.cell 1 (moved Pack.jetL 1 0 1000000000000000000000) = false := by
  decide +kernel
theorem refuses_last : orderS scaleData.flat.cell 17 (moved Pack.jetL 18 1 0) = false := by decide +kernel
theorem refuses_beyond : orderS scaleData.flat.cell 18 Pack.jetL = false := by decide +kernel

end Domino.Motif.Eight.Arith.Strict
