import Growth1324.Upper.Check.Payments.Ranges.Slots.FineConstants
import Growth1324.Upper.Check.Payments.Ranges.SiteSpans
import Growth1324.Upper.Data.Ranges.Fine.Masks

/-! The masks of the fine rows, checked once, and all checked constants of the tier together. -/
namespace PriceSlots
open Tables CloseRule Word22

noncomputable def fineTurns : Turns :=
  ⟨fineOuts,[fineFlip0,fineFlip1,fineFlip2,fineFlip3,fineFlip4,fineFlip5,fineFlip6,fineFlip7]⟩

theorem fine_outs : fineOuts = pile 128 (fill 2792 fun j =>
    if decide (j % 349 < 174) then 2^128-1 else 0) 12 0 := by decide +kernel

theorem fine_flip0 : fineFlip0 = pile 128 (fill 2792 fun j =>
    if low_ 349 8 0 j then 2^128-1 else 0) 12 0 := by decide +kernel

theorem fine_flip1 : fineFlip1 = pile 128 (fill 2792 fun j =>
    if low_ 349 8 1 j then 2^128-1 else 0) 12 0 := by decide +kernel

theorem fine_flip2 : fineFlip2 = pile 128 (fill 2792 fun j =>
    if low_ 349 8 2 j then 2^128-1 else 0) 12 0 := by decide +kernel

theorem fine_flip3 : fineFlip3 = pile 128 (fill 2792 fun j =>
    if low_ 349 8 3 j then 2^128-1 else 0) 12 0 := by decide +kernel

theorem fine_flip4 : fineFlip4 = pile 128 (fill 2792 fun j =>
    if low_ 349 8 4 j then 2^128-1 else 0) 12 0 := by decide +kernel

theorem fine_flip5 : fineFlip5 = pile 128 (fill 2792 fun j =>
    if low_ 349 8 5 j then 2^128-1 else 0) 12 0 := by decide +kernel

theorem fine_flip6 : fineFlip6 = pile 128 (fill 2792 fun j =>
    if low_ 349 8 6 j then 2^128-1 else 0) 12 0 := by decide +kernel

theorem fine_flip7 : fineFlip7 = pile 128 (fill 2792 fun j =>
    if low_ 349 8 7 j then 2^128-1 else 0) 12 0 := by decide +kernel

theorem fine_route : route 349 8 = true := by decide +kernel

theorem fine_flips : ∀ t, t < 8 →
    fineTurns.flip.getD t 0 = lanes (low_ 349 8 t) 2792
  | 0, _ => fine_flip0.trans (fill_eq (by decide) _)
  | 1, _ => fine_flip1.trans (fill_eq (by decide) _)
  | 2, _ => fine_flip2.trans (fill_eq (by decide) _)
  | 3, _ => fine_flip3.trans (fill_eq (by decide) _)
  | 4, _ => fine_flip4.trans (fill_eq (by decide) _)
  | 5, _ => fine_flip5.trans (fill_eq (by decide) _)
  | 6, _ => fine_flip6.trans (fill_eq (by decide) _)
  | 7, _ => fine_flip7.trans (fill_eq (by decide) _)
  | t+8, e => absurd e (by omega)

theorem fine_turns : fineTurns.Is 174 8 where
  keep := fine_outs.trans (fill_eq (by decide) _)
  flip := fine_flips
  route := fine_route
  wide := by decide
  tall := by decide
  cap := by decide
  pos := by decide

/-- Every constant that the point tests of the fine tier use. -/
theorem fine_tools : Tools fineLanes fineUp 20 174 8 fineOnes fineHalf0 fineHalf1
    fineTurns where
  one := fine_ones
  even := fine_half0
  odd := fine_half1
  turns := fine_turns
  stride := rfl
  bias := by norm_num [fineLanes]
  upStride := rfl
  upBias := by norm_num [fineUp]
  few := by decide
  pos := by decide

end PriceSlots
