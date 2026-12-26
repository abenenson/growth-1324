import Tests.Upper.Rows.Dense.FineSecondHalf

/-! Fine row 5: widths, extent and presence of the raw words. A separate module, to keep the
memory of one kernel run low. For seven slots, a long input and both mask changes, the packed arm is
shown accepting the same data. -/
namespace RowLeaf.Controls
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- The third entry is the coarse layout under the fine shape. -/
theorem fine_lanes : (fitsLanes fineSize ⟨2,80,2,13⟩,fitsLanes fineSize ⟨3,53,2,13⟩,
    fitsLanes fineSize coarseLanes,fitsLanes fineSize ⟨3,54,2,12⟩) =
      (false,false,false,false) := by decide +kernel

theorem fine_absent_output : leaf fineSize fineLanes
    (withSlot fine { slotF with out := 0 }) = false := by decide +kernel
theorem fine_loose_cap : leaf fineSize fineLanes { fine with wc := 2^55 } = false := by
  decide +kernel
theorem fine_short_columns : leaf fineSize fineLanes
    (withSlot fine { slotF with a := slotF.a.dropLast }) = false := by decide +kernel
theorem fine_short_extra : leaf fineSize fineLanes
    (withSlot fine { slotF with r := slotF.r.dropLast }) = false := by decide +kernel

theorem fine_seven_slots : (packed fineSize fineLanes
      { fine with slots := fine.slots.dropLast },
    leaf fineSize fineLanes { fine with slots := fine.slots.dropLast }) =
      (true,false) := by decide +kernel
theorem fine_long_input : (packed fineSize fineLanes { fine with x := fine.x+2^11520 },
    leaf fineSize fineLanes { fine with x := fine.x+2^11520 }) = (true,false) := by
  decide +kernel
theorem fine_no_use : (packed fineSize fineLanes { fine with use := 0 },
    leaf fineSize fineLanes { fine with use := 0 }) = (true,false) := by decide +kernel
theorem fine_wide_use : (packed fineSize fineLanes { fine with use := 511 },
    leaf fineSize fineLanes { fine with use := 511 }) = (true,false) := by decide +kernel

/-- Each shape refuses the sample row of the other tier. -/
theorem crossed : (leaf fineSize fineLanes coarse,leaf coarseSize coarseLanes fine) =
    (false,false) := by decide +kernel
end
end RowLeaf.Controls
