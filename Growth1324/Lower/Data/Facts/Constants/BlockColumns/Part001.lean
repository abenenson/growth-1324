module

public import Growth1324.Lower.Analytic.Slope.Packed.Strict.BlockColumns
public import Growth1324.Lower.Data.Slope.MarkerIntegers
public import Growth1324.Lower.Analytic.Slope.Rows.SiteConstants

/-! # Column 1 of the promoted block at the zero of the undepthed divisor

One kernel evaluation of a closed Boolean. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Strict
set_option Elab.async false
set_option maxRecDepth 100000

theorem flat_col1 : atL Pack.jetL colS1 Pack.flatNone = true := by decide +kernel

end Domino.Motif.Eight.Arith.Strict
