import Growth1324.Upper.Check.Payments.Ranges.StoredSpans
import Tests.Upper.Payments.Ranges.AlteredRecords

/-! Altered inputs of the coarse price tests, on the record of site 0 cut out of the stored bank.

The slot test and the row test refuse the alterations that break their rule. The real record
passes, and so do two alterations that still satisfy the rule. No proof imports this
module. -/
open Lean Elab Command in
run_cmd do
  if autoImplicit.get (← getOptions) then throwError "autoImplicit is on"

namespace RealTables
open PriceSlots
open CloseRule (cut)

noncomputable def coarseFirst : ℕ :=
  record (piece FoldTables.coarseFold 92 2) (8*(2*92+1)) 2 0

/-! ## Slots -/

noncomputable def coarseTest (Z : ℕ) : Bool :=
  site _root_.Tables.coarseHalf0 _root_.Tables.coarseHalf1 _root_.Tables.coarseOnes 10 92 Z firstX

theorem coarse_first : coarseTest coarseFirst = true := by decide +kernel

/-- One output is one too high. -/
theorem coarse_output : coarseTest (bump coarseFirst 93) = false := by decide +kernel

/-- One token is one higher, at a slot whose rounded token moves with it. -/
theorem coarse_token : coarseTest (bump coarseFirst 0) = false := by decide +kernel

/-- One token is one higher, at a slot whose rounded token stays the same. The rule still holds
there, so the test passes. -/
theorem coarse_token_same : coarseTest (bump coarseFirst 1) = true := by decide +kernel

/-- Two neighbouring outputs are exchanged. -/
theorem coarse_neighbours : coarseTest (exchanged 128 93 94 coarseFirst) = false := by
  decide +kernel

/-- Two outputs of the same parity are exchanged. -/
theorem coarse_parity : coarseTest (exchanged 128 93 95 coarseFirst) = false := by decide +kernel

/-- Reserve 0 carries the record of reserve 1. -/
theorem coarse_reserve : coarseTest (replaced (128*(2*92+1)) 0 (cut coarseFirst (128*(2*92+1)) 1)
    coarseFirst) = false := by decide +kernel

/-- One output is exactly `2^90`. -/
theorem coarse_limit : coarseTest (replaced 128 93 (2^127+2^90) coarseFirst) = false := by
  decide +kernel

/-- The part of the outputs is missing, so every read of it gives zero. -/
theorem coarse_missing : siteAt _root_.Tables.coarseHalf0 _root_.Tables.coarseHalf1
    _root_.Tables.coarseOnes 10 92 2 (fun _ => 0) _root_.Tables.phiPart0 0 = false := by
  decide +kernel

/-- The direct matrix of the other tier. -/
theorem coarse_other : site _root_.Tables.fineHalf0 _root_.Tables.fineHalf1
    _root_.Tables.coarseOnes 20 92 coarseFirst firstX = false := by decide +kernel

/-! ## Rows

The row test runs on the site 0 record. The individual output and budget edits target reserve 0. -/

noncomputable def coarseRows (Z : ℕ) : Bool :=
  rowsAt coarseTurns _root_.Tables.coarseUp _root_.Tables.coarseOnes 92 7 Z firstX

/-- The features of the second site. -/
noncomputable def coarseSecondX (q : ℕ) : ℕ := (_root_.Tables.phiPart0 >>> (44*(26+q))) % 2^44

theorem coarse_row_first : coarseRows coarseFirst = true := by decide +kernel

/-- An accepted output in field 96. The next integer fails below. -/
theorem coarse_row_energy_last : coarseRows (replaced 128 96 (2^127+495030926000809065)
    coarseFirst) = true := by decide +kernel

/-- One more is refused. -/
theorem coarse_row_energy : coarseRows (replaced 128 96 (2^127+495030926000809066)
    coarseFirst) = false := by decide +kernel

/-- An accepted budget in field 92. The next integer fails below. -/
theorem coarse_row_budget_last : coarseRows (replaced 128 92 (2^127+2148485278470)
    coarseFirst) = true := by decide +kernel

/-- One more is refused. -/
theorem coarse_row_budget : coarseRows (replaced 128 92 (2^127+2148485278471)
    coarseFirst) = false := by decide +kernel

/-- Reserve 0 carries the record of reserve 1. -/
theorem coarse_row_reserve : coarseRows (replaced (128*185) 0 (cut coarseFirst (128*185) 1)
    coarseFirst) = false := by decide +kernel

/-- The upward matrix of the other tier. -/
theorem coarse_row_upward : rowsAt coarseTurns _root_.Tables.fineUp _root_.Tables.coarseOnes 92 7
    coarseFirst firstX = false := by decide +kernel

/-- The features of site 1 with the record of site 0. The rule of a row is an inequality and still
holds, so the test passes. -/
theorem coarse_row_features : rowsAt coarseTurns _root_.Tables.coarseUp _root_.Tables.coarseOnes
    92 7 coarseFirst coarseSecondX = true := by decide +kernel

/-- The part is missing, so every read of it gives zero. -/
theorem coarse_row_missing : siteAll _root_.Tables.coarseHalf0 _root_.Tables.coarseHalf1
    coarseTurns _root_.Tables.coarseUp _root_.Tables.coarseOnes 10 92 7 2
    (fun _ => 0) (_root_.Tables.phiPart0 % 2^(44*832)) 0 0 = false := by decide +kernel

/-- The row test alone does not notice a missing part, because a record of zeros satisfies its
inequality. Two other statements exclude a missing part. The slot test refuses the record of zeros
(`coarse_missing`, and both halves together in `coarse_row_missing`), and the presence statement
requires every fold part to be stored (`PacketJoin.Missing.fold` in `RealTables.lean`). -/
theorem coarse_row_alone : rowsAt coarseTurns _root_.Tables.coarseUp _root_.Tables.coarseOnes 92 7
    (record (fun _ => 0) (8*(2*92+1)) 2 0) firstX = true := by decide +kernel

#print axioms coarse_first
#print axioms coarse_missing
#print axioms coarse_row_first
#print axioms coarse_row_missing
#print axioms coarse_row_alone
end RealTables
