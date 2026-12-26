import Growth1324.Upper.Check.SiteWalk.Residual.RealSites

/-! Window 0 of the field `sites`: sites 0 to 4095. -/
namespace PacketFields
open Word22
open _root_.Tables (phi)

theorem run0_0 : each (siteTest copies (block phi 0 0 128)) 128 = true := by
  decide +kernel
theorem run0_1 : each (siteTest copies (block phi 0 128 128)) 128 = true := by
  decide +kernel
theorem run0_2 : each (siteTest copies (block phi 0 256 128)) 128 = true := by
  decide +kernel
theorem run0_3 : each (siteTest copies (block phi 0 384 128)) 128 = true := by
  decide +kernel
theorem run0_4 : each (siteTest copies (block phi 0 512 128)) 128 = true := by
  decide +kernel
theorem run0_5 : each (siteTest copies (block phi 0 640 128)) 128 = true := by
  decide +kernel
theorem run0_6 : each (siteTest copies (block phi 0 768 128)) 128 = true := by
  decide +kernel
theorem run0_7 : each (siteTest copies (block phi 0 896 128)) 128 = true := by
  decide +kernel
theorem run0_8 : each (siteTest copies (block phi 0 1024 128)) 128 = true := by
  decide +kernel
theorem run0_9 : each (siteTest copies (block phi 0 1152 128)) 128 = true := by
  decide +kernel
theorem run0_10 : each (siteTest copies (block phi 0 1280 128)) 128 = true := by
  decide +kernel
theorem run0_11 : each (siteTest copies (block phi 0 1408 128)) 128 = true := by
  decide +kernel
theorem run0_12 : each (siteTest copies (block phi 0 1536 128)) 128 = true := by
  decide +kernel
theorem run0_13 : each (siteTest copies (block phi 0 1664 128)) 128 = true := by
  decide +kernel
theorem run0_14 : each (siteTest copies (block phi 0 1792 128)) 128 = true := by
  decide +kernel
theorem run0_15 : each (siteTest copies (block phi 0 1920 128)) 128 = true := by
  decide +kernel
theorem run0_16 : each (siteTest copies (block phi 0 2048 128)) 128 = true := by
  decide +kernel
theorem run0_17 : each (siteTest copies (block phi 0 2176 128)) 128 = true := by
  decide +kernel
theorem run0_18 : each (siteTest copies (block phi 0 2304 128)) 128 = true := by
  decide +kernel
theorem run0_19 : each (siteTest copies (block phi 0 2432 128)) 128 = true := by
  decide +kernel
theorem run0_20 : each (siteTest copies (block phi 0 2560 128)) 128 = true := by
  decide +kernel
theorem run0_21 : each (siteTest copies (block phi 0 2688 128)) 128 = true := by
  decide +kernel
theorem run0_22 : each (siteTest copies (block phi 0 2816 128)) 128 = true := by
  decide +kernel
theorem run0_23 : each (siteTest copies (block phi 0 2944 128)) 128 = true := by
  decide +kernel
theorem run0_24 : each (siteTest copies (block phi 0 3072 128)) 128 = true := by
  decide +kernel
theorem run0_25 : each (siteTest copies (block phi 0 3200 128)) 128 = true := by
  decide +kernel
theorem run0_26 : each (siteTest copies (block phi 0 3328 128)) 128 = true := by
  decide +kernel
theorem run0_27 : each (siteTest copies (block phi 0 3456 128)) 128 = true := by
  decide +kernel
theorem run0_28 : each (siteTest copies (block phi 0 3584 128)) 128 = true := by
  decide +kernel
theorem run0_29 : each (siteTest copies (block phi 0 3712 128)) 128 = true := by
  decide +kernel
theorem run0_30 : each (siteTest copies (block phi 0 3840 128)) 128 = true := by
  decide +kernel
theorem run0_31 : each (siteTest copies (block phi 0 3968 128)) 128 = true := by
  decide +kernel

theorem good0 (i : ℕ) (lo : 0 ≤ i) (hi : i < 4096) : Good i := by
  rcases Nat.lt_or_ge i 128 with h | g
  · exact good_block run0_0 (by decide) (by decide) (by decide) i lo h
  rcases Nat.lt_or_ge i 256 with h | g
  · exact good_block run0_1 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 384 with h | g
  · exact good_block run0_2 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 512 with h | g
  · exact good_block run0_3 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 640 with h | g
  · exact good_block run0_4 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 768 with h | g
  · exact good_block run0_5 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 896 with h | g
  · exact good_block run0_6 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 1024 with h | g
  · exact good_block run0_7 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 1152 with h | g
  · exact good_block run0_8 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 1280 with h | g
  · exact good_block run0_9 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 1408 with h | g
  · exact good_block run0_10 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 1536 with h | g
  · exact good_block run0_11 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 1664 with h | g
  · exact good_block run0_12 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 1792 with h | g
  · exact good_block run0_13 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 1920 with h | g
  · exact good_block run0_14 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 2048 with h | g
  · exact good_block run0_15 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 2176 with h | g
  · exact good_block run0_16 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 2304 with h | g
  · exact good_block run0_17 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 2432 with h | g
  · exact good_block run0_18 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 2560 with h | g
  · exact good_block run0_19 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 2688 with h | g
  · exact good_block run0_20 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 2816 with h | g
  · exact good_block run0_21 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 2944 with h | g
  · exact good_block run0_22 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 3072 with h | g
  · exact good_block run0_23 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 3200 with h | g
  · exact good_block run0_24 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 3328 with h | g
  · exact good_block run0_25 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 3456 with h | g
  · exact good_block run0_26 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 3584 with h | g
  · exact good_block run0_27 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 3712 with h | g
  · exact good_block run0_28 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 3840 with h | g
  · exact good_block run0_29 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 3968 with h | g
  · exact good_block run0_30 (by decide) (by decide) (by decide) i g h
  exact good_block run0_31 (by decide) (by decide) (by decide) i g hi

/-- **Window 0 of the field `sites`.** -/
theorem sites0 (Y : PacketJoin.Tables) :
    Sharded.window (PacketJoin.bank (PacketJoin.real Y)).siteOK 0 = true :=
  site_window Y (by decide) fun i lo hi top => good0 i lo (by omega)

end PacketFields
