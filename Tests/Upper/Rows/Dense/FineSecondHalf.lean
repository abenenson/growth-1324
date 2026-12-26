import Tests.Upper.Rows.Dense.Samples

/-! Fine row 5, store test. Each refusal changes one thing in an accepted row. The refusals about
widths, extent and presence of the words are in `Tests.Upper.Rows.Dense.FineWords`. -/
namespace RowLeaf.Controls
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- The signed arm on slots 0 and 7. All eight at once need too much memory for one kernel run.
They follow from `fine_leaf` by `leaf_signed`, in `Tests.Upper.Rows.Dense.Verdicts`. -/
theorem fine_signed_slots : signed fineSize { fine with use := 129 } = true := by decide +kernel
theorem fine_leaf : leaf fineSize fineLanes fine = true := by decide +kernel

def slotF : P9Leaf.Slot := slotOf (tiers false) rows 5 0

theorem fine_offset : leaf { fineSize with off := 5 } fineLanes fine = false := by decide +kernel
/-- Field 12 of a fine output is an ordinary field, and one unit too high there is refused. -/
theorem fine_rounding :
    leaf fineSize fineLanes (withSlot fine { slotF with out := slotF.out + 2^672 }) =
      false := by decide +kernel
theorem fine_coefficient : leaf fineSize fineLanes
    (withSlot fine { slotF with a := (slotF.a.headD 0 + 2^40) :: slotF.a.tail }) = false := by
  decide +kernel
theorem fine_swapped_slot : leaf fineSize fineLanes
    (withSlot fine { slotF with a := (slotOf (tiers false) rows 5 1).a }) = false := by
  decide +kernel
end
end RowLeaf.Controls
