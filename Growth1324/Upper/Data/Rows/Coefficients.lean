module

meta import Growth1324.Shared.RawNat

/-! The coefficient tables of the row test as numerals, for the fine tier and the coarse one. They are the only
numbers of the row tests that are not a chunk of the record files. `Upper.Check.Rows.Windows.CoefficientTables`
compares every entry that a row reads with the coefficient file, so nothing about these numbers is assumed. -/

@[expose] public section
namespace Growth1324.Upper.Data.TierWords

/-- The coefficients of slot 0 in the fine tier, 20 rows of 160 biased fields of 64 bits. -/
noncomputable def fineA0 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/FineA0.bin" 3200

/-- The coefficients of slot 1 in the fine tier, 20 rows of 160 biased fields of 64 bits. -/
noncomputable def fineA1 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/FineA1.bin" 3200

/-- The coefficients of slot 2 in the fine tier, 20 rows of 160 biased fields of 64 bits. -/
noncomputable def fineA2 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/FineA2.bin" 3200

/-- The coefficients of slot 3 in the fine tier, 20 rows of 160 biased fields of 64 bits. -/
noncomputable def fineA3 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/FineA3.bin" 3200

/-- The coefficients of slot 4 in the fine tier, 20 rows of 160 biased fields of 64 bits. -/
noncomputable def fineA4 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/FineA4.bin" 3200

/-- The coefficients of slot 5 in the fine tier, 20 rows of 160 biased fields of 64 bits. -/
noncomputable def fineA5 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/FineA5.bin" 3200

/-- The coefficients of slot 6 in the fine tier, 20 rows of 160 biased fields of 64 bits. -/
noncomputable def fineA6 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/FineA6.bin" 3200

/-- The coefficients of slot 7 in the fine tier, 20 rows of 160 biased fields of 64 bits. -/
noncomputable def fineA7 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/FineA7.bin" 3200

/-- Columns 0 to 19 of the mirrored square table in the fine tier, 20 fields of 8832 bits. -/
noncomputable def fineH0 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/FineH0.bin" 2760

/-- Columns 20 to 39 of the mirrored square table in the fine tier, 20 fields of 8832 bits. -/
noncomputable def fineH1 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/FineH1.bin" 2760

/-- Columns 40 to 59 of the mirrored square table in the fine tier, 20 fields of 8832 bits. -/
noncomputable def fineH2 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/FineH2.bin" 2760

/-- Columns 60 to 79 of the mirrored square table in the fine tier, 20 fields of 8832 bits. -/
noncomputable def fineH3 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/FineH3.bin" 2760

/-- Columns 80 to 99 of the mirrored square table in the fine tier, 20 fields of 8832 bits. -/
noncomputable def fineH4 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/FineH4.bin" 2760

/-- Columns 100 to 119 of the mirrored square table in the fine tier, 20 fields of 8832 bits. -/
noncomputable def fineH5 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/FineH5.bin" 2760

/-- Columns 120 to 139 of the mirrored square table in the fine tier, 20 fields of 8832 bits. -/
noncomputable def fineH6 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/FineH6.bin" 2760

/-- Columns 140 to 159 of the mirrored square table in the fine tier, 20 fields of 8832 bits. -/
noncomputable def fineH7 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/FineH7.bin" 2760

/-- The constant vectors of the eight slots in the fine tier, 1664 bits each. -/
noncomputable def fineC : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/FineC.bin" 208

/-- The scales of the 160 columns in the fine tier, biased fields of 64 bits. -/
noncomputable def fineS : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/FineS.bin" 160

/-- The coefficients of slot 0 in the coarse tier, 10 rows of 80 biased fields of 64 bits. -/
noncomputable def coarseA0 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/CoarseA0.bin" 800

/-- The coefficients of slot 1 in the coarse tier, 10 rows of 80 biased fields of 64 bits. -/
noncomputable def coarseA1 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/CoarseA1.bin" 800

/-- The coefficients of slot 2 in the coarse tier, 10 rows of 80 biased fields of 64 bits. -/
noncomputable def coarseA2 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/CoarseA2.bin" 800

/-- The coefficients of slot 3 in the coarse tier, 10 rows of 80 biased fields of 64 bits. -/
noncomputable def coarseA3 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/CoarseA3.bin" 800

/-- The coefficients of slot 4 in the coarse tier, 10 rows of 80 biased fields of 64 bits. -/
noncomputable def coarseA4 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/CoarseA4.bin" 800

/-- The coefficients of slot 5 in the coarse tier, 10 rows of 80 biased fields of 64 bits. -/
noncomputable def coarseA5 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/CoarseA5.bin" 800

/-- The coefficients of slot 6 in the coarse tier, 10 rows of 80 biased fields of 64 bits. -/
noncomputable def coarseA6 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/CoarseA6.bin" 800

/-- The coefficients of slot 7 in the coarse tier, 10 rows of 80 biased fields of 64 bits. -/
noncomputable def coarseA7 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/CoarseA7.bin" 800

/-- Columns 0 to 9 of the mirrored square table in the coarse tier, 10 fields of 7552 bits. -/
noncomputable def coarseH0 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/CoarseH0.bin" 1180

/-- Columns 10 to 19 of the mirrored square table in the coarse tier, 10 fields of 7552 bits. -/
noncomputable def coarseH1 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/CoarseH1.bin" 1180

/-- Columns 20 to 29 of the mirrored square table in the coarse tier, 10 fields of 7552 bits. -/
noncomputable def coarseH2 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/CoarseH2.bin" 1180

/-- Columns 30 to 39 of the mirrored square table in the coarse tier, 10 fields of 7552 bits. -/
noncomputable def coarseH3 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/CoarseH3.bin" 1180

/-- Columns 40 to 49 of the mirrored square table in the coarse tier, 10 fields of 7552 bits. -/
noncomputable def coarseH4 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/CoarseH4.bin" 1180

/-- Columns 50 to 59 of the mirrored square table in the coarse tier, 10 fields of 7552 bits. -/
noncomputable def coarseH5 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/CoarseH5.bin" 1180

/-- Columns 60 to 69 of the mirrored square table in the coarse tier, 10 fields of 7552 bits. -/
noncomputable def coarseH6 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/CoarseH6.bin" 1180

/-- Columns 70 to 79 of the mirrored square table in the coarse tier, 10 fields of 7552 bits. -/
noncomputable def coarseH7 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/CoarseH7.bin" 1180

/-- The constant vectors of the eight slots in the coarse tier, 1664 bits each. -/
noncomputable def coarseC : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/CoarseC.bin" 208

/-- The scales of the 80 columns in the coarse tier, biased fields of 64 bits. -/
noncomputable def coarseS : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/CoarseS.bin" 80

/-- The extra coefficients of slot 0, 48 fields of 1856 bits, the same in both tiers. -/
noncomputable def extraR0 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/ExtraR0.bin" 1392

/-- The extra coefficients of slot 1, 48 fields of 1856 bits, the same in both tiers. -/
noncomputable def extraR1 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/ExtraR1.bin" 1392

/-- The extra coefficients of slot 2, 48 fields of 1856 bits, the same in both tiers. -/
noncomputable def extraR2 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/ExtraR2.bin" 1392

/-- The extra coefficients of slot 3, 48 fields of 1856 bits, the same in both tiers. -/
noncomputable def extraR3 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/ExtraR3.bin" 1392

/-- The extra coefficients of slot 4, 48 fields of 1856 bits, the same in both tiers. -/
noncomputable def extraR4 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/ExtraR4.bin" 1392

/-- The extra coefficients of slot 5, 48 fields of 1856 bits, the same in both tiers. -/
noncomputable def extraR5 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/ExtraR5.bin" 1392

/-- The extra coefficients of slot 6, 48 fields of 1856 bits, the same in both tiers. -/
noncomputable def extraR6 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/ExtraR6.bin" 1392

/-- The extra coefficients of slot 7, 48 fields of 1856 bits, the same in both tiers. -/
noncomputable def extraR7 : Nat := rawNat% "raw/Growth1324/Upper/Data/RowWindows/ExtraR7.bin" 1392

end Growth1324.Upper.Data.TierWords
