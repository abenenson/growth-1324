import Growth1324.Upper.Check.Contours.Close.ProductionBanks

/-! The one-time certificate of the coarse constants. Each column has its own theorem, so the
kernel drops the numbers of one column before it starts the next. -/
namespace Tables
open CloseRule

theorem coarseWidths : Widths phi coarseClose coarseUp := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem coarse_rep : coarseRep*(2^192-1) = 2^(192*((2*92+1)*7))-1 := by decide +kernel

theorem coarse_fix : coarseFix + 2^42 * dot (fun _ => 1) (fun q => coarseCols.getD q 0) 26 = start 92 11 := by
  decide +kernel

theorem coarse_col0 : coarseCols.getD 0 0 = column coarseClose coarseUp 10 92 11 0 := by
  decide +kernel
theorem coarse_col1 : coarseCols.getD 1 0 = column coarseClose coarseUp 10 92 11 1 := by
  decide +kernel
theorem coarse_col2 : coarseCols.getD 2 0 = column coarseClose coarseUp 10 92 11 2 := by
  decide +kernel
theorem coarse_col3 : coarseCols.getD 3 0 = column coarseClose coarseUp 10 92 11 3 := by
  decide +kernel
theorem coarse_col4 : coarseCols.getD 4 0 = column coarseClose coarseUp 10 92 11 4 := by
  decide +kernel
theorem coarse_col5 : coarseCols.getD 5 0 = column coarseClose coarseUp 10 92 11 5 := by
  decide +kernel
theorem coarse_col6 : coarseCols.getD 6 0 = column coarseClose coarseUp 10 92 11 6 := by
  decide +kernel
theorem coarse_col7 : coarseCols.getD 7 0 = column coarseClose coarseUp 10 92 11 7 := by
  decide +kernel
theorem coarse_col8 : coarseCols.getD 8 0 = column coarseClose coarseUp 10 92 11 8 := by
  decide +kernel
theorem coarse_col9 : coarseCols.getD 9 0 = column coarseClose coarseUp 10 92 11 9 := by
  decide +kernel
theorem coarse_col10 : coarseCols.getD 10 0 = column coarseClose coarseUp 10 92 11 10 := by
  decide +kernel
theorem coarse_col11 : coarseCols.getD 11 0 = column coarseClose coarseUp 10 92 11 11 := by
  decide +kernel
theorem coarse_col12 : coarseCols.getD 12 0 = column coarseClose coarseUp 10 92 11 12 := by
  decide +kernel
theorem coarse_col13 : coarseCols.getD 13 0 = column coarseClose coarseUp 10 92 11 13 := by
  decide +kernel
theorem coarse_col14 : coarseCols.getD 14 0 = column coarseClose coarseUp 10 92 11 14 := by
  decide +kernel
theorem coarse_col15 : coarseCols.getD 15 0 = column coarseClose coarseUp 10 92 11 15 := by
  decide +kernel
theorem coarse_col16 : coarseCols.getD 16 0 = column coarseClose coarseUp 10 92 11 16 := by
  decide +kernel
theorem coarse_col17 : coarseCols.getD 17 0 = column coarseClose coarseUp 10 92 11 17 := by
  decide +kernel
theorem coarse_col18 : coarseCols.getD 18 0 = column coarseClose coarseUp 10 92 11 18 := by
  decide +kernel
theorem coarse_col19 : coarseCols.getD 19 0 = column coarseClose coarseUp 10 92 11 19 := by
  decide +kernel
theorem coarse_col20 : coarseCols.getD 20 0 = column coarseClose coarseUp 10 92 11 20 := by
  decide +kernel
theorem coarse_col21 : coarseCols.getD 21 0 = column coarseClose coarseUp 10 92 11 21 := by
  decide +kernel
theorem coarse_col22 : coarseCols.getD 22 0 = column coarseClose coarseUp 10 92 11 22 := by
  decide +kernel
theorem coarse_col23 : coarseCols.getD 23 0 = column coarseClose coarseUp 10 92 11 23 := by
  decide +kernel
theorem coarse_col24 : coarseCols.getD 24 0 = column coarseClose coarseUp 10 92 11 24 := by
  decide +kernel
theorem coarse_col25 : coarseCols.getD 25 0 = column coarseClose coarseUp 10 92 11 25 := by
  decide +kernel

theorem coarse_all : ∀ q, q < 26 → coarseCols.getD q 0 = column coarseClose coarseUp 10 92 11 q
  | 0, _ => coarse_col0
  | 1, _ => coarse_col1
  | 2, _ => coarse_col2
  | 3, _ => coarse_col3
  | 4, _ => coarse_col4
  | 5, _ => coarse_col5
  | 6, _ => coarse_col6
  | 7, _ => coarse_col7
  | 8, _ => coarse_col8
  | 9, _ => coarse_col9
  | 10, _ => coarse_col10
  | 11, _ => coarse_col11
  | 12, _ => coarse_col12
  | 13, _ => coarse_col13
  | 14, _ => coarse_col14
  | 15, _ => coarse_col15
  | 16, _ => coarse_col16
  | 17, _ => coarse_col17
  | 18, _ => coarse_col18
  | 19, _ => coarse_col19
  | 20, _ => coarse_col20
  | 21, _ => coarse_col21
  | 22, _ => coarse_col22
  | 23, _ => coarse_col23
  | 24, _ => coarse_col24
  | 25, _ => coarse_col25
  | q+26, hq => absurd hq (by omega)
/-- The stored coarse kit satisfies the close rule for 10 columns and 92 outputs. -/
theorem coarse_for : coarseKit.For coarseClose coarseUp 10 92 :=
  kit_for (h := 11) coarseWidths (by decide) (by decide) (by decide) coarse_rep coarse_all coarse_fix

end Tables
