import Growth1324.Upper.Check.Payments.Ranges.Slots.CoarseBank

/-! The packed constants of the coarse tier are the ones its direct matrix asks for. Checked once. -/
namespace PriceSlots
open Tables CloseRule Word22

/-- Every coefficient of the bank, read from the record of its lane. -/
theorem coarse_lanes (l i : ℕ) (hl : l < 92) (hi : i < 8*10) : coarseLanes.int (8*10*l+i) =
    (((coarseLane l >>> (128*i)) % 2^128 : ℕ) : ℤ) - 2^127 :=
  record_read (b := coarseLanes) (n := 80) (c := 48) (parts := coarseDirectTree.get 0 1) rfl
    (by norm_num [coarseLanes]) rfl rfl hi (show 80*l+i < 7360 by omega)

theorem coarse_rep : coarseWide*(2^256-1) = 2^(256*(4*(2*92+1)))-1 := by decide +kernel

theorem coarse_ones : coarseOnes*(2^128-1) = 2^(128*(8*(2*92+1)))-1 := by decide +kernel

theorem coarse_col0_00 : each (fun q => decide (coarseEven.getD (0+q) 0 =
    column coarseLane 10 92 0 10 (0+q))) 5 = true := by decide +kernel

theorem coarse_col0_05 : each (fun q => decide (coarseEven.getD (5+q) 0 =
    column coarseLane 10 92 0 10 (5+q))) 5 = true := by decide +kernel

theorem coarse_cols0 (q : ℕ) (hq : q < 10) : coarseEven.getD q 0 = column coarseLane 10 92 0 10 q := by
  by_cases h0 : q < 5
  · have a := of_decide_eq_true (each_iff.mp coarse_col0_00 (q-0) (by omega))
    rwa [show 0+(q-0) = q by omega] at a
  have a := of_decide_eq_true (each_iff.mp coarse_col0_05 (q-5) (by omega))
  rwa [show 5+(q-5) = q by omega] at a

theorem coarse_col1_00 : each (fun q => decide (coarseOdd.getD (0+q) 0 =
    column coarseLane 10 92 1 10 (0+q))) 5 = true := by decide +kernel

theorem coarse_col1_05 : each (fun q => decide (coarseOdd.getD (5+q) 0 =
    column coarseLane 10 92 1 10 (5+q))) 5 = true := by decide +kernel

theorem coarse_cols1 (q : ℕ) (hq : q < 10) : coarseOdd.getD q 0 = column coarseLane 10 92 1 10 q := by
  by_cases h0 : q < 5
  · have a := of_decide_eq_true (each_iff.mp coarse_col1_00 (q-0) (by omega))
    rwa [show 0+(q-0) = q by omega] at a
  have a := of_decide_eq_true (each_iff.mp coarse_col1_05 (q-5) (by omega))
  rwa [show 5+(q-5) = q by omega] at a

theorem coarse_half0 : coarseHalf0.Is coarseLanes 10 92 0 :=
  half_is (h := 10) (by decide) coarse_lanes (by decide) coarse_rep coarse_cols0
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem coarse_half1 : coarseHalf1.Is coarseLanes 10 92 1 :=
  half_is (h := 10) (by decide) coarse_lanes (by decide) coarse_rep coarse_cols1
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PriceSlots
