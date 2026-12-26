import Tests.Upper.Rows.Dense.Samples

/-! Coarse row 4, store test. Each refusal changes one thing in an accepted row. Where a guard is
the only reason in the last four controls, the packed test is shown accepting the same data. -/
namespace RowLeaf.Controls
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

theorem coarse_signed : signed coarseSize coarse = true := by decide +kernel
theorem coarse_leaf : leaf coarseSize coarseLanes coarse = true := by decide +kernel


def slotC : P9Leaf.Slot := slotOf (tiers true) rows 4 0

/-- Field 12 of a coarse output is pinned. Stored as 1, or with a product of a few units, the
coarse test refuses. A separate comparison uses product 5 in both remainder tests. -/
theorem coarse_pinned_output :
    leaf coarseSize coarseLanes (withSlot coarse { slotC with out := slotC.out + 2^672 }) =
      false := by decide +kernel
theorem coarse_pinned_product :
    leaf coarseSize coarseLanes (withSlot coarse { slotC with c := slotC.c + 2^576 }) =
      false := by decide +kernel
theorem coarse_pinned_rest : (rest coarseSize 130 (2^40) slotC.out 12 5,
    rest fineSize 130 (2^40) slotC.out 12 5) = (false,true) := by decide +kernel

/-- The offset of field 0 is 5, not 3. -/
theorem coarse_offset : leaf { coarseSize with off := 3 } coarseLanes coarse = false := by
  decide +kernel
/-- An output one unit too high in field 1. -/
theorem coarse_rounding :
    leaf coarseSize coarseLanes (withSlot coarse { slotC with out := slotC.out + 2^56 }) =
      false := by decide +kernel
/-- One coefficient of field 0 raised by `2^40`. -/
theorem coarse_coefficient : leaf coarseSize coarseLanes
    (withSlot coarse { slotC with a := (slotC.a.headD 0 + 2^40) :: slotC.a.tail }) = false := by
  decide +kernel
theorem coarse_swapped_slot : leaf coarseSize coarseLanes
    (withSlot coarse { slotC with a := (slotOf (tiers true) rows 4 1).a }) = false := by
  decide +kernel

/-! ### Widths, extent and presence of the words -/

/-- Two words of 96-bit lanes are too narrow, and 26 lanes hold 78 of the 80 columns. Twelve
lanes hold 24 of the 26 fields. -/
theorem coarse_lanes : (fitsLanes coarseSize ⟨2,40,2,13⟩,fitsLanes coarseSize ⟨3,26,2,13⟩,
    fitsLanes coarseSize ⟨3,27,2,12⟩) = (false,false,false) := by decide +kernel

theorem coarse_absent_output : leaf coarseSize coarseLanes
    (withSlot coarse { slotC with out := 0 }) = false := by decide +kernel
/-- An output cap that would let the word 0 into range. -/
theorem coarse_loose_cap : leaf coarseSize coarseLanes { coarse with wc := 2^55 } = false := by
  decide +kernel
theorem coarse_short_columns : leaf coarseSize coarseLanes
    (withSlot coarse { slotC with a := slotC.a.dropLast }) = false := by decide +kernel
theorem coarse_short_extra : leaf coarseSize coarseLanes
    (withSlot coarse { slotC with r := slotC.r.dropLast }) = false := by decide +kernel

/-- The next four pass the packed arm. Only `fitsRow` refuses them. -/
theorem coarse_seven_slots : (packed coarseSize coarseLanes
      { coarse with slots := coarse.slots.dropLast },
    leaf coarseSize coarseLanes { coarse with slots := coarse.slots.dropLast }) =
      (true,false) := by decide +kernel
theorem coarse_long_input : (packed coarseSize coarseLanes { coarse with x := coarse.x+2^5760 },
    leaf coarseSize coarseLanes { coarse with x := coarse.x+2^5760 }) = (true,false) := by
  decide +kernel
theorem coarse_no_use : (packed coarseSize coarseLanes { coarse with use := 0 },
    leaf coarseSize coarseLanes { coarse with use := 0 }) = (true,false) := by decide +kernel
theorem coarse_wide_use : (packed coarseSize coarseLanes { coarse with use := 511 },
    leaf coarseSize coarseLanes { coarse with use := 511 }) = (true,false) := by decide +kernel
end
end RowLeaf.Controls
