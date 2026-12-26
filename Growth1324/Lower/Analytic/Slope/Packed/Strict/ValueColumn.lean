module

public import Growth1324.Lower.Analytic.Slope.Packed.Strict.BlockColumns
public import Growth1324.Lower.Data.Slope.MarkerIntegers
public import Growth1324.Lower.Analytic.Slope.Rows.SiteConstants

/-! # The value column and the inverse of `D/(y-s)` at a zero `s` of the undepthed divisor `D`

One kernel evaluation of a closed Boolean. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Strict
set_option Elab.async false
set_option maxRecDepth 100000

theorem flat_val : atL Pack.jetL valueS Pack.flatNone = true := by decide +kernel

end Domino.Motif.Eight.Arith.Strict
