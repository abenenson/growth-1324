import Growth1324.Upper.Check.Contours.Close.ProductionBanks

/-! The one-time certificate of the fine constants. Each column has its own theorem, so the
kernel drops the numbers of one column before it starts the next. -/
namespace Tables
open CloseRule

theorem fineWidths : Widths phi fineClose fineUp := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem fine_rep : fineRep*(2^192-1) = 2^(192*((2*174+1)*7))-1 := by decide +kernel

theorem fine_fix : fineFix + 2^42 * dot (fun _ => 1) (fun q => fineCols.getD q 0) 26 = start 174 12 := by
  decide +kernel

theorem fine_col0 : fineCols.getD 0 0 = column fineClose fineUp 20 174 12 0 := by
  decide +kernel
theorem fine_col1 : fineCols.getD 1 0 = column fineClose fineUp 20 174 12 1 := by
  decide +kernel
theorem fine_col2 : fineCols.getD 2 0 = column fineClose fineUp 20 174 12 2 := by
  decide +kernel
theorem fine_col3 : fineCols.getD 3 0 = column fineClose fineUp 20 174 12 3 := by
  decide +kernel
theorem fine_col4 : fineCols.getD 4 0 = column fineClose fineUp 20 174 12 4 := by
  decide +kernel
theorem fine_col5 : fineCols.getD 5 0 = column fineClose fineUp 20 174 12 5 := by
  decide +kernel
theorem fine_col6 : fineCols.getD 6 0 = column fineClose fineUp 20 174 12 6 := by
  decide +kernel
theorem fine_col7 : fineCols.getD 7 0 = column fineClose fineUp 20 174 12 7 := by
  decide +kernel
theorem fine_col8 : fineCols.getD 8 0 = column fineClose fineUp 20 174 12 8 := by
  decide +kernel
theorem fine_col9 : fineCols.getD 9 0 = column fineClose fineUp 20 174 12 9 := by
  decide +kernel
theorem fine_col10 : fineCols.getD 10 0 = column fineClose fineUp 20 174 12 10 := by
  decide +kernel
theorem fine_col11 : fineCols.getD 11 0 = column fineClose fineUp 20 174 12 11 := by
  decide +kernel
theorem fine_col12 : fineCols.getD 12 0 = column fineClose fineUp 20 174 12 12 := by
  decide +kernel
theorem fine_col13 : fineCols.getD 13 0 = column fineClose fineUp 20 174 12 13 := by
  decide +kernel
theorem fine_col14 : fineCols.getD 14 0 = column fineClose fineUp 20 174 12 14 := by
  decide +kernel
theorem fine_col15 : fineCols.getD 15 0 = column fineClose fineUp 20 174 12 15 := by
  decide +kernel
theorem fine_col16 : fineCols.getD 16 0 = column fineClose fineUp 20 174 12 16 := by
  decide +kernel
theorem fine_col17 : fineCols.getD 17 0 = column fineClose fineUp 20 174 12 17 := by
  decide +kernel
theorem fine_col18 : fineCols.getD 18 0 = column fineClose fineUp 20 174 12 18 := by
  decide +kernel
theorem fine_col19 : fineCols.getD 19 0 = column fineClose fineUp 20 174 12 19 := by
  decide +kernel
theorem fine_col20 : fineCols.getD 20 0 = column fineClose fineUp 20 174 12 20 := by
  decide +kernel
theorem fine_col21 : fineCols.getD 21 0 = column fineClose fineUp 20 174 12 21 := by
  decide +kernel
theorem fine_col22 : fineCols.getD 22 0 = column fineClose fineUp 20 174 12 22 := by
  decide +kernel
theorem fine_col23 : fineCols.getD 23 0 = column fineClose fineUp 20 174 12 23 := by
  decide +kernel
theorem fine_col24 : fineCols.getD 24 0 = column fineClose fineUp 20 174 12 24 := by
  decide +kernel
theorem fine_col25 : fineCols.getD 25 0 = column fineClose fineUp 20 174 12 25 := by
  decide +kernel

theorem fine_all : ∀ q, q < 26 → fineCols.getD q 0 = column fineClose fineUp 20 174 12 q
  | 0, _ => fine_col0
  | 1, _ => fine_col1
  | 2, _ => fine_col2
  | 3, _ => fine_col3
  | 4, _ => fine_col4
  | 5, _ => fine_col5
  | 6, _ => fine_col6
  | 7, _ => fine_col7
  | 8, _ => fine_col8
  | 9, _ => fine_col9
  | 10, _ => fine_col10
  | 11, _ => fine_col11
  | 12, _ => fine_col12
  | 13, _ => fine_col13
  | 14, _ => fine_col14
  | 15, _ => fine_col15
  | 16, _ => fine_col16
  | 17, _ => fine_col17
  | 18, _ => fine_col18
  | 19, _ => fine_col19
  | 20, _ => fine_col20
  | 21, _ => fine_col21
  | 22, _ => fine_col22
  | 23, _ => fine_col23
  | 24, _ => fine_col24
  | 25, _ => fine_col25
  | q+26, hq => absurd hq (by omega)
/-- The stored fine kit satisfies the close rule for 20 columns and 174 outputs. -/
theorem fine_for : fineKit.For fineClose fineUp 20 174 :=
  kit_for (h := 12) fineWidths (by decide) (by decide) (by decide) fine_rep fine_all fine_fix

end Tables
