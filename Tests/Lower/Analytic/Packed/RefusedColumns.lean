module

public import Growth1324.Lower.Analytic.Slope.Packed.Strict.BlockColumns
public import Growth1324.Lower.Data.Slope.MarkerIntegers
public import Growth1324.Lower.Analytic.Slope.Rows.SiteConstants

/-! # Controls of the strict columns

Requires `autoImplicit = false`. Column 4 refuses the tested substitutions. The value column refuses a value
series without its last coefficient, an empty one, and an inverse that belongs to another function.

The columns 0 to 5 solve with the value zero, so they do not read the value series. They hold for the empty list too
(`unread0` to `unread5`). The equality with the interval columns still needs the whole series (`flat_columns`). -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Strict
set_option Elab.async false
set_option maxRecDepth 100000

theorem refuses_top : atL Pack.jetL colS4 {Pack.flatNone with top := {Pack.flatNone.top with tree := Pack.flatNone.top.ll}} =
    false := by decide +kernel
theorem refuses_entry : atL Pack.jetL colS4 {Pack.flatNone with a44 := Pack.flatNone.a22} = false := by decide +kernel
/-- The missing coefficient would read as zero. -/
theorem refuses_missing : atL (Pack.jetL.take 18) valueS Pack.flatNone = false := by decide +kernel
theorem refuses_none : atL [] valueS Pack.flatNone = false := by decide +kernel
theorem refuses_inverse : atL Pack.jetL valueS {Pack.flatNone with inv := Pack.flatNone.v2} = false := by decide +kernel

theorem unread0 : atL [] colS0 Pack.flatNone = true := by decide +kernel
theorem unread1 : atL [] colS1 Pack.flatNone = true := by decide +kernel
theorem unread2 : atL [] colS2 Pack.flatNone = true := by decide +kernel
theorem unread3 : atL [] colS3 Pack.flatNone = true := by decide +kernel
theorem unread4 : atL [] colS4 Pack.flatNone = true := by decide +kernel
theorem unread5 : atL [] colS5 Pack.flatNone = true := by decide +kernel

end Domino.Motif.Eight.Arith.Strict
