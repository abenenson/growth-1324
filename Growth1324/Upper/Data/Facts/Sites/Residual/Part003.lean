import Growth1324.Upper.Check.SiteWalk.Residual.RealSites

/-! Window 3 of the field `sites`: sites 12288 to 16383. -/
namespace PacketFields
open Word22
open _root_.Tables (phi)

theorem run3_0 : each (siteTest copies (block phi 1 12288 128)) 128 = true := by
  decide +kernel
theorem run3_1 : each (siteTest copies (block phi 1 12416 128)) 128 = true := by
  decide +kernel
theorem run3_2 : each (siteTest copies (block phi 1 12544 128)) 128 = true := by
  decide +kernel
theorem run3_3 : each (siteTest copies (block phi 1 12672 128)) 128 = true := by
  decide +kernel
theorem run3_4 : each (siteTest copies (block phi 1 12800 128)) 128 = true := by
  decide +kernel
theorem run3_5 : each (siteTest copies (block phi 1 12928 128)) 128 = true := by
  decide +kernel
theorem run3_6 : each (siteTest copies (block phi 1 13056 128)) 128 = true := by
  decide +kernel
theorem run3_7 : each (siteTest copies (block phi 1 13184 128)) 128 = true := by
  decide +kernel
theorem run3_8 : each (siteTest copies (block phi 1 13312 128)) 128 = true := by
  decide +kernel
theorem run3_9 : each (siteTest copies (block phi 1 13440 128)) 128 = true := by
  decide +kernel
theorem run3_10 : each (siteTest copies (block phi 1 13568 128)) 128 = true := by
  decide +kernel
theorem run3_11 : each (siteTest copies (block phi 1 13696 128)) 128 = true := by
  decide +kernel
theorem run3_12 : each (siteTest copies (block phi 1 13824 128)) 128 = true := by
  decide +kernel
theorem run3_13 : each (siteTest copies (block phi 1 13952 128)) 128 = true := by
  decide +kernel
theorem run3_14 : each (siteTest copies (block phi 1 14080 128)) 128 = true := by
  decide +kernel
theorem run3_15 : each (siteTest copies (block phi 1 14208 128)) 128 = true := by
  decide +kernel
theorem run3_16 : each (siteTest copies (block phi 1 14336 128)) 128 = true := by
  decide +kernel
theorem run3_17 : each (siteTest copies (block phi 1 14464 128)) 128 = true := by
  decide +kernel
theorem run3_18 : each (siteTest copies (block phi 1 14592 73)) 73 = true := by
  decide +kernel
theorem run3_19 : siteTest copies (single phi 14665) 0 = true := by
  decide +kernel
theorem run3_20 : each (siteTest copies (block phi 2 14666 128)) 128 = true := by
  decide +kernel
theorem run3_21 : each (siteTest copies (block phi 2 14794 128)) 128 = true := by
  decide +kernel
theorem run3_22 : each (siteTest copies (block phi 2 14922 128)) 128 = true := by
  decide +kernel
theorem run3_23 : each (siteTest copies (block phi 2 15050 128)) 128 = true := by
  decide +kernel
theorem run3_24 : each (siteTest copies (block phi 2 15178 128)) 128 = true := by
  decide +kernel
theorem run3_25 : each (siteTest copies (block phi 2 15306 128)) 128 = true := by
  decide +kernel
theorem run3_26 : each (siteTest copies (block phi 2 15434 128)) 128 = true := by
  decide +kernel
theorem run3_27 : each (siteTest copies (block phi 2 15562 128)) 128 = true := by
  decide +kernel
theorem run3_28 : each (siteTest copies (block phi 2 15690 128)) 128 = true := by
  decide +kernel
theorem run3_29 : each (siteTest copies (block phi 2 15818 128)) 128 = true := by
  decide +kernel
theorem run3_30 : each (siteTest copies (block phi 2 15946 128)) 128 = true := by
  decide +kernel
theorem run3_31 : each (siteTest copies (block phi 2 16074 128)) 128 = true := by
  decide +kernel
theorem run3_32 : each (siteTest copies (block phi 2 16202 128)) 128 = true := by
  decide +kernel
theorem run3_33 : each (siteTest copies (block phi 2 16330 54)) 54 = true := by
  decide +kernel

theorem good3 (i : ℕ) (lo : 12288 ≤ i) (hi : i < 16384) : Good i := by
  rcases Nat.lt_or_ge i 12416 with h | g
  · exact good_block run3_0 (by decide) (by decide) (by decide) i lo h
  rcases Nat.lt_or_ge i 12544 with h | g
  · exact good_block run3_1 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 12672 with h | g
  · exact good_block run3_2 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 12800 with h | g
  · exact good_block run3_3 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 12928 with h | g
  · exact good_block run3_4 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 13056 with h | g
  · exact good_block run3_5 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 13184 with h | g
  · exact good_block run3_6 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 13312 with h | g
  · exact good_block run3_7 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 13440 with h | g
  · exact good_block run3_8 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 13568 with h | g
  · exact good_block run3_9 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 13696 with h | g
  · exact good_block run3_10 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 13824 with h | g
  · exact good_block run3_11 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 13952 with h | g
  · exact good_block run3_12 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 14080 with h | g
  · exact good_block run3_13 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 14208 with h | g
  · exact good_block run3_14 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 14336 with h | g
  · exact good_block run3_15 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 14464 with h | g
  · exact good_block run3_16 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 14592 with h | g
  · exact good_block run3_17 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 14665 with h | g
  · exact good_block run3_18 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 14666 with h | g
  · exact (by omega : i = 14665) ▸ good_single run3_19
  rcases Nat.lt_or_ge i 14794 with h | g
  · exact good_block run3_20 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 14922 with h | g
  · exact good_block run3_21 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 15050 with h | g
  · exact good_block run3_22 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 15178 with h | g
  · exact good_block run3_23 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 15306 with h | g
  · exact good_block run3_24 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 15434 with h | g
  · exact good_block run3_25 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 15562 with h | g
  · exact good_block run3_26 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 15690 with h | g
  · exact good_block run3_27 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 15818 with h | g
  · exact good_block run3_28 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 15946 with h | g
  · exact good_block run3_29 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 16074 with h | g
  · exact good_block run3_30 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 16202 with h | g
  · exact good_block run3_31 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 16330 with h | g
  · exact good_block run3_32 (by decide) (by decide) (by decide) i g h
  exact good_block run3_33 (by decide) (by decide) (by decide) i g hi

/-- **Window 3 of the field `sites`.** -/
theorem sites3 (Y : PacketJoin.Tables) :
    Sharded.window (PacketJoin.bank (PacketJoin.real Y)).siteOK 3 = true :=
  site_window Y (by decide) fun i lo hi top => good3 i lo (by omega)

end PacketFields
