import Growth1324.Upper.Check.Payments.Ranges.Slots.FineBank

/-! The packed constants of the fine tier are the ones its direct matrix asks for. Checked once. -/
namespace PriceSlots
open Tables CloseRule Word22

/-- Every coefficient of the bank, read from the record of its lane. -/
theorem fine_lanes (l i : ℕ) (hl : l < 174) (hi : i < 8*20) : fineLanes.int (8*20*l+i) =
    (((fineLane l >>> (128*i)) % 2^128 : ℕ) : ℤ) - 2^127 :=
  record_read (b := fineLanes) (n := 160) (c := 25) (parts := fineDirectTree.get 0 3) rfl
    (by norm_num [fineLanes]) rfl rfl hi (show 160*l+i < 27840 by omega)

theorem fine_rep : fineWide*(2^256-1) = 2^(256*(4*(2*174+1)))-1 := by decide +kernel

theorem fine_ones : fineOnes*(2^128-1) = 2^(128*(8*(2*174+1)))-1 := by decide +kernel

theorem fine_col0_00 : each (fun q => decide (fineEven.getD (0+q) 0 =
    column fineLane 20 174 0 11 (0+q))) 5 = true := by decide +kernel

theorem fine_col0_05 : each (fun q => decide (fineEven.getD (5+q) 0 =
    column fineLane 20 174 0 11 (5+q))) 5 = true := by decide +kernel

theorem fine_col0_10 : each (fun q => decide (fineEven.getD (10+q) 0 =
    column fineLane 20 174 0 11 (10+q))) 5 = true := by decide +kernel

theorem fine_col0_15 : each (fun q => decide (fineEven.getD (15+q) 0 =
    column fineLane 20 174 0 11 (15+q))) 5 = true := by decide +kernel

theorem fine_cols0 (q : ℕ) (hq : q < 20) : fineEven.getD q 0 = column fineLane 20 174 0 11 q := by
  by_cases h0 : q < 5
  · have a := of_decide_eq_true (each_iff.mp fine_col0_00 (q-0) (by omega))
    rwa [show 0+(q-0) = q by omega] at a
  by_cases h5 : q < 10
  · have a := of_decide_eq_true (each_iff.mp fine_col0_05 (q-5) (by omega))
    rwa [show 5+(q-5) = q by omega] at a
  by_cases h10 : q < 15
  · have a := of_decide_eq_true (each_iff.mp fine_col0_10 (q-10) (by omega))
    rwa [show 10+(q-10) = q by omega] at a
  have a := of_decide_eq_true (each_iff.mp fine_col0_15 (q-15) (by omega))
  rwa [show 15+(q-15) = q by omega] at a

theorem fine_col1_00 : each (fun q => decide (fineOdd.getD (0+q) 0 =
    column fineLane 20 174 1 11 (0+q))) 5 = true := by decide +kernel

theorem fine_col1_05 : each (fun q => decide (fineOdd.getD (5+q) 0 =
    column fineLane 20 174 1 11 (5+q))) 5 = true := by decide +kernel

theorem fine_col1_10 : each (fun q => decide (fineOdd.getD (10+q) 0 =
    column fineLane 20 174 1 11 (10+q))) 5 = true := by decide +kernel

theorem fine_col1_15 : each (fun q => decide (fineOdd.getD (15+q) 0 =
    column fineLane 20 174 1 11 (15+q))) 5 = true := by decide +kernel

theorem fine_cols1 (q : ℕ) (hq : q < 20) : fineOdd.getD q 0 = column fineLane 20 174 1 11 q := by
  by_cases h0 : q < 5
  · have a := of_decide_eq_true (each_iff.mp fine_col1_00 (q-0) (by omega))
    rwa [show 0+(q-0) = q by omega] at a
  by_cases h5 : q < 10
  · have a := of_decide_eq_true (each_iff.mp fine_col1_05 (q-5) (by omega))
    rwa [show 5+(q-5) = q by omega] at a
  by_cases h10 : q < 15
  · have a := of_decide_eq_true (each_iff.mp fine_col1_10 (q-10) (by omega))
    rwa [show 10+(q-10) = q by omega] at a
  have a := of_decide_eq_true (each_iff.mp fine_col1_15 (q-15) (by omega))
  rwa [show 15+(q-15) = q by omega] at a

theorem fine_half0 : fineHalf0.Is fineLanes 20 174 0 :=
  half_is (h := 11) (by decide) fine_lanes (by decide) fine_rep fine_cols0
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem fine_half1 : fineHalf1.Is fineLanes 20 174 1 :=
  half_is (h := 11) (by decide) fine_lanes (by decide) fine_rep fine_cols1
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PriceSlots
