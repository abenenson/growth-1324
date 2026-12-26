import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Missing parts of the stored fold banks.

A bank without its last parts is not present. The span tests also refuse a site whose
part is missing, and a site behind a border of which only the second part is
missing. -/
open Lean Elab Command in
run_cmd do
  if autoImplicit.get (← getOptions) then throwError "autoImplicit is on"

namespace RealTables
open PriceSlots

/-! ## Presence -/

theorem not_here {b : TableCodec.Bank} {n p : ℕ} (hp : p < (n-1) / b.per + 1)
    (miss : PriceSlots.here b.parts b.depth p = false) : PriceSlots.bankHere b n = false := by
  rw [PriceSlots.bankHere,Bool.and_eq_false_iff]
  exact .inr (List.all_eq_false.mpr
    ⟨p,List.mem_range.mpr hp,by rw [miss]; exact Bool.false_ne_true⟩)

/-- The upper half of the tree, which holds the last parts, replaced by one zero. -/
noncomputable def coarseShort : TableCodec.Bank :=
  { FoldTables.coarseFold with parts := match FoldTables.coarseFold.parts with
      | .node l _ => .node l (.leaf 0)
      | t => t }

theorem coarse_short_read : coarseShort.parts.get 0 9 379 = 0 := by decide +kernel

theorem coarse_short_refused : PriceSlots.bankHere coarseShort (16796*8*(2*92+1)) = false :=
  not_here (p := 379) (by decide +kernel) (by decide +kernel)

/-- The upper half of the tree, which holds the last parts, replaced by one zero. -/
noncomputable def fineShort : TableCodec.Bank :=
  { FoldTables.fineFold with parts := match FoldTables.fineFold.parts with
      | .node l _ => .node l (.leaf 0)
      | t => t }

theorem fine_short_read : fineShort.parts.get 0 10 715 = 0 := by decide +kernel

theorem fine_short_refused : PriceSlots.bankHere fineShort (16796*8*(2*174+1)) = false :=
  not_here (p := 715) (by decide +kernel) (by decide +kernel)

/-! ## Span tests with the final parts zeroed -/

/-- The bank with stored zeros from part `n` onward, simulating the values of missing reads. -/
def upTo (F : TableCodec.Bank) (n : ℕ) : TableCodec.Bank :=
  { F with parts :=
      PayTab.Tab.fill (fun p => if p < n then F.parts.get 0 F.depth p else 0) F.depth 0 }

/-- The last span of 28 coarse sites fails with zeros from part 379. -/
theorem coarse_last_part : (span _root_.Tables.coarseHalf0 _root_.Tables.coarseHalf1 coarseTurns
      _root_.Tables.coarseUp _root_.Tables.coarseOnes 10 92 7 2
      (piece (upTo FoldTables.coarseFold 379) 92 2) 524 16768 28) = false := by decide +kernel

/-- The last span of 28 fine sites fails with zeros from part 715. -/
theorem fine_last_part : (span _root_.Tables.fineHalf0 _root_.Tables.fineHalf1 fineTurns
      _root_.Tables.fineUp _root_.Tables.fineOnes 20 174 8 1
      (piece (upTo FoldTables.fineFold 715) 174 1) 524 16768 28) = false := by decide +kernel

/-- Site 44 crosses from part 0 into the zeroed part 1. Only the head of the
record is right. -/
theorem coarse_split : (span _root_.Tables.coarseHalf0 _root_.Tables.coarseHalf1 coarseTurns
      _root_.Tables.coarseUp _root_.Tables.coarseOnes 10 92 7 2
      (piece (upTo FoldTables.coarseFold 1) 92 2) 1 32 13) = false := by decide +kernel

/-- The sites before it pass. -/
theorem coarse_before : (span _root_.Tables.coarseHalf0 _root_.Tables.coarseHalf1 coarseTurns
      _root_.Tables.coarseUp _root_.Tables.coarseOnes 10 92 7 2
      (piece (upTo FoldTables.coarseFold 1) 92 2) 1 32 12) = true := by decide +kernel

/-- Site 23 crosses from part 0 into the zeroed part 1. -/
theorem fine_split : (span _root_.Tables.fineHalf0 _root_.Tables.fineHalf1 fineTurns
      _root_.Tables.fineUp _root_.Tables.fineOnes 20 174 8 1
      (piece (upTo FoldTables.fineFold 1) 174 1) 0 0 24) = false := by decide +kernel

/-- The sites before it pass. -/
theorem fine_before : (span _root_.Tables.fineHalf0 _root_.Tables.fineHalf1 fineTurns
      _root_.Tables.fineUp _root_.Tables.fineOnes 20 174 8 1
      (piece (upTo FoldTables.fineFold 1) 174 1) 0 0 23) = true := by decide +kernel

#print axioms coarse_short_refused
#print axioms fine_short_refused
#print axioms coarse_last_part
#print axioms fine_last_part
#print axioms coarse_split
#print axioms fine_split
end RealTables
