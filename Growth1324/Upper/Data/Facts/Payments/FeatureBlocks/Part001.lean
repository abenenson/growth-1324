import Growth1324.Upper.Check.Payments.Columns.Features.FirstBlock

/-! Blocks 5 to 16 of all 52 feature columns, states 5,120 to 16,795. -/
namespace FeatureColumns

theorem block05 : block 5120 1024 5 = true := by decide +kernel
theorem block06 : block 6144 1024 6 = true := by decide +kernel
theorem block07 : block 7168 1024 7 = true := by decide +kernel
theorem block08 : block 8192 1024 8 = true := by decide +kernel
theorem block09 : block 9216 1024 9 = true := by decide +kernel
theorem block10 : block 10240 1024 10 = true := by decide +kernel
theorem block11 : block 11264 1024 11 = true := by decide +kernel
theorem block12 : block 12288 1024 12 = true := by decide +kernel
theorem block13 : block 13312 1024 13 = true := by decide +kernel
theorem block14 : block 14336 1024 14 = true := by decide +kernel
theorem block15 : block 15360 1024 15 = true := by decide +kernel
/-- The last block has 412 states. -/
theorem block16 : block 16384 412 16 = true := by decide +kernel

end FeatureColumns
