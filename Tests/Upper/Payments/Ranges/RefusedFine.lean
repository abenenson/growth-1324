import Growth1324.Upper.Check.Payments.Ranges.StoredSpans
import Tests.Upper.Payments.Ranges.AlteredRecords

/-! Altered inputs of the fine price tests, on the record of site 0 cut out of the stored bank.

The slot test and the row test refuse the alterations that break their rule. The real record
passes. Several alterations also pass individual tests, including two boundary values. No proof imports this
module. -/
open Lean Elab Command in
run_cmd do
  if autoImplicit.get (← getOptions) then throwError "autoImplicit is on"

namespace RealTables
open PriceSlots
open CloseRule (cut)

noncomputable def fineFirst : ℕ :=
  record (piece FoldTables.fineFold 174 1) (8*(2*174+1)) 1 0

/-! ## Slots -/

noncomputable def fineTest (Z : ℕ) : Bool :=
  site _root_.Tables.fineHalf0 _root_.Tables.fineHalf1 _root_.Tables.fineOnes 20 174 Z firstX

theorem fine_first : fineTest fineFirst = true := by decide +kernel

/-- One output is one too high. -/
theorem fine_output : fineTest (bump fineFirst 175) = false := by decide +kernel

/-- One token is one higher, at a slot whose rounded token moves with it. -/
theorem fine_token : fineTest (bump fineFirst 1) = false := by decide +kernel

/-- One token is one higher, at a slot whose rounded token stays the same. The rule still holds
there, so the test passes. -/
theorem fine_token_same : fineTest (bump fineFirst 0) = true := by decide +kernel

/-- Two neighbouring outputs are exchanged. -/
theorem fine_neighbours : fineTest (exchanged 128 175 176 fineFirst) = false := by decide +kernel

/-- Two outputs of the same parity are exchanged. -/
theorem fine_parity : fineTest (exchanged 128 175 177 fineFirst) = false := by decide +kernel

/-- Reserve 0 carries the record of reserve 1. -/
theorem fine_reserve : fineTest (replaced (128*(2*174+1)) 0 (cut fineFirst (128*(2*174+1)) 1)
    fineFirst) = false := by decide +kernel

/-- One output is exactly `2^90`. -/
theorem fine_limit : fineTest (replaced 128 175 (2^127+2^90) fineFirst) = false := by
  decide +kernel

/-- The part of the outputs is missing, so every read of it gives zero. -/
theorem fine_missing : siteAt _root_.Tables.fineHalf0 _root_.Tables.fineHalf1
    _root_.Tables.fineOnes 20 174 1 (fun _ => 0) _root_.Tables.phiPart0 0 = false := by
  decide +kernel

/-- The direct matrix of the other tier. -/
theorem fine_other : site _root_.Tables.coarseHalf0 _root_.Tables.coarseHalf1
    _root_.Tables.fineOnes 10 174 fineFirst firstX = false := by decide +kernel

/-! ## Rows

The boundary and reserve edits target row 0. `rowsAt` tests all eight rows. -/

noncomputable def fineRows (Z : ℕ) : Bool :=
  rowsAt fineTurns _root_.Tables.fineUp _root_.Tables.fineOnes 174 8 Z firstX

/-- The features of the second site. -/
noncomputable def fineSecondX (q : ℕ) : ℕ := (_root_.Tables.phiPart0 >>> (44*(26+q))) % 2^44

theorem fine_row_first : fineRows fineFirst = true := by decide +kernel

/-- Output field 178 passes at 37541018908020471. The next integer fails. -/
theorem fine_row_energy_last : fineRows (replaced 128 178 (2^127+37541018908020471)
    fineFirst) = true := by decide +kernel

/-- One more is refused. -/
theorem fine_row_energy : fineRows (replaced 128 178 (2^127+37541018908020472)
    fineFirst) = false := by decide +kernel

/-- Budget field 174 passes at 517718266815. The next integer fails. -/
theorem fine_row_budget_last : fineRows (replaced 128 174 (2^127+517718266815)
    fineFirst) = true := by decide +kernel

/-- One more is refused. -/
theorem fine_row_budget : fineRows (replaced 128 174 (2^127+517718266816)
    fineFirst) = false := by decide +kernel

/-- Reserve 0 carries the record of reserve 1. -/
theorem fine_row_reserve : fineRows (replaced (128*349) 0 (cut fineFirst (128*349) 1)
    fineFirst) = false := by decide +kernel

/-- The upward matrix of the other tier. The rule of a row is an inequality and still holds, so
the test passes. -/
theorem fine_row_upward : rowsAt fineTurns _root_.Tables.coarseUp _root_.Tables.fineOnes 174 8
    fineFirst firstX = true := by decide +kernel

/-- The features of site 1 with the record of site 0. The rule of a row is an inequality and still
holds, so the test passes. -/
theorem fine_row_features : rowsAt fineTurns _root_.Tables.fineUp _root_.Tables.fineOnes
    174 8 fineFirst fineSecondX = true := by decide +kernel

/-- The part is missing, so every read of it gives zero. -/
theorem fine_row_missing : siteAll _root_.Tables.fineHalf0 _root_.Tables.fineHalf1
    fineTurns _root_.Tables.fineUp _root_.Tables.fineOnes 20 174 8 1
    (fun _ => 0) (_root_.Tables.phiPart0 % 2^(44*832)) 0 0 = false := by decide +kernel

/-- The row test alone does not notice a missing part, because a record of zeros satisfies its
inequality. Two other statements exclude a missing part. The slot test refuses the record of zeros
(`fine_missing`, and both halves together in `fine_row_missing`), and the presence statement says
that every part is stored (`RealTables.present`, field `fold`). -/
theorem fine_row_alone : rowsAt fineTurns _root_.Tables.fineUp _root_.Tables.fineOnes 174 8
    (record (fun _ => 0) (8*(2*174+1)) 1 0) firstX = true := by decide +kernel

#print axioms fine_first
#print axioms fine_missing
#print axioms fine_row_first
#print axioms fine_row_missing
#print axioms fine_row_alone
end RealTables
