import Growth1324.Upper.Check.Payments.Ranges.Slots.CoarseConstants
import Growth1324.Upper.Check.Payments.Ranges.SiteSpans
import Growth1324.Upper.Data.Ranges.Coarse.Masks

/-! The masks of the coarse rows, checked once, and all checked constants of the tier together. -/
namespace PriceSlots
open Tables CloseRule Word22

noncomputable def coarseTurns : Turns :=
  ⟨coarseOuts,[coarseFlip0,coarseFlip1,coarseFlip2,coarseFlip3,coarseFlip4,coarseFlip5,coarseFlip6]⟩

theorem coarse_outs : coarseOuts = pile 128 (fill 1480 fun j =>
    if decide (j % 185 < 92) then 2^128-1 else 0) 11 0 := by decide +kernel

theorem coarse_flip0 : coarseFlip0 = pile 128 (fill 1480 fun j =>
    if low_ 185 7 0 j then 2^128-1 else 0) 11 0 := by decide +kernel

theorem coarse_flip1 : coarseFlip1 = pile 128 (fill 1480 fun j =>
    if low_ 185 7 1 j then 2^128-1 else 0) 11 0 := by decide +kernel

theorem coarse_flip2 : coarseFlip2 = pile 128 (fill 1480 fun j =>
    if low_ 185 7 2 j then 2^128-1 else 0) 11 0 := by decide +kernel

theorem coarse_flip3 : coarseFlip3 = pile 128 (fill 1480 fun j =>
    if low_ 185 7 3 j then 2^128-1 else 0) 11 0 := by decide +kernel

theorem coarse_flip4 : coarseFlip4 = pile 128 (fill 1480 fun j =>
    if low_ 185 7 4 j then 2^128-1 else 0) 11 0 := by decide +kernel

theorem coarse_flip5 : coarseFlip5 = pile 128 (fill 1480 fun j =>
    if low_ 185 7 5 j then 2^128-1 else 0) 11 0 := by decide +kernel

theorem coarse_flip6 : coarseFlip6 = pile 128 (fill 1480 fun j =>
    if low_ 185 7 6 j then 2^128-1 else 0) 11 0 := by decide +kernel

theorem coarse_route : route 185 7 = true := by decide +kernel

theorem coarse_flips : ∀ t, t < 7 →
    coarseTurns.flip.getD t 0 = lanes (low_ 185 7 t) 1480
  | 0, _ => coarse_flip0.trans (fill_eq (by decide) _)
  | 1, _ => coarse_flip1.trans (fill_eq (by decide) _)
  | 2, _ => coarse_flip2.trans (fill_eq (by decide) _)
  | 3, _ => coarse_flip3.trans (fill_eq (by decide) _)
  | 4, _ => coarse_flip4.trans (fill_eq (by decide) _)
  | 5, _ => coarse_flip5.trans (fill_eq (by decide) _)
  | 6, _ => coarse_flip6.trans (fill_eq (by decide) _)
  | t+7, e => absurd e (by omega)

theorem coarse_turns : coarseTurns.Is 92 7 where
  keep := coarse_outs.trans (fill_eq (by decide) _)
  flip := coarse_flips
  route := coarse_route
  wide := by decide
  tall := by decide
  cap := by decide
  pos := by decide

/-- Every constant that the point tests of the coarse tier use. -/
theorem coarse_tools : Tools coarseLanes coarseUp 10 92 7 coarseOnes coarseHalf0 coarseHalf1
    coarseTurns where
  one := coarse_ones
  even := coarse_half0
  odd := coarse_half1
  turns := coarse_turns
  stride := rfl
  bias := by norm_num [coarseLanes]
  upStride := rfl
  upBias := by norm_num [coarseUp]
  few := by decide
  pos := by decide

end PriceSlots
