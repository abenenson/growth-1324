import Growth1324.Upper.Check.SiteWalk.Residual.RealSites

/-! Window 1 of the field `sites`: sites 4096 to 8191. -/
namespace PacketFields
open Word22
open _root_.Tables (phi)

theorem run1_0 : each (siteTest copies (block phi 0 4096 128)) 128 = true := by
  decide +kernel
theorem run1_1 : each (siteTest copies (block phi 0 4224 128)) 128 = true := by
  decide +kernel
theorem run1_2 : each (siteTest copies (block phi 0 4352 128)) 128 = true := by
  decide +kernel
theorem run1_3 : each (siteTest copies (block phi 0 4480 128)) 128 = true := by
  decide +kernel
theorem run1_4 : each (siteTest copies (block phi 0 4608 128)) 128 = true := by
  decide +kernel
theorem run1_5 : each (siteTest copies (block phi 0 4736 128)) 128 = true := by
  decide +kernel
theorem run1_6 : each (siteTest copies (block phi 0 4864 128)) 128 = true := by
  decide +kernel
theorem run1_7 : each (siteTest copies (block phi 0 4992 128)) 128 = true := by
  decide +kernel
theorem run1_8 : each (siteTest copies (block phi 0 5120 128)) 128 = true := by
  decide +kernel
theorem run1_9 : each (siteTest copies (block phi 0 5248 128)) 128 = true := by
  decide +kernel
theorem run1_10 : each (siteTest copies (block phi 0 5376 128)) 128 = true := by
  decide +kernel
theorem run1_11 : each (siteTest copies (block phi 0 5504 128)) 128 = true := by
  decide +kernel
theorem run1_12 : each (siteTest copies (block phi 0 5632 128)) 128 = true := by
  decide +kernel
theorem run1_13 : each (siteTest copies (block phi 0 5760 128)) 128 = true := by
  decide +kernel
theorem run1_14 : each (siteTest copies (block phi 0 5888 128)) 128 = true := by
  decide +kernel
theorem run1_15 : each (siteTest copies (block phi 0 6016 128)) 128 = true := by
  decide +kernel
theorem run1_16 : each (siteTest copies (block phi 0 6144 128)) 128 = true := by
  decide +kernel
theorem run1_17 : each (siteTest copies (block phi 0 6272 128)) 128 = true := by
  decide +kernel
theorem run1_18 : each (siteTest copies (block phi 0 6400 128)) 128 = true := by
  decide +kernel
theorem run1_19 : each (siteTest copies (block phi 0 6528 128)) 128 = true := by
  decide +kernel
theorem run1_20 : each (siteTest copies (block phi 0 6656 128)) 128 = true := by
  decide +kernel
theorem run1_21 : each (siteTest copies (block phi 0 6784 128)) 128 = true := by
  decide +kernel
theorem run1_22 : each (siteTest copies (block phi 0 6912 128)) 128 = true := by
  decide +kernel
theorem run1_23 : each (siteTest copies (block phi 0 7040 128)) 128 = true := by
  decide +kernel
theorem run1_24 : each (siteTest copies (block phi 0 7168 128)) 128 = true := by
  decide +kernel
theorem run1_25 : each (siteTest copies (block phi 0 7296 36)) 36 = true := by
  decide +kernel
theorem run1_26 : siteTest copies (single phi 7332) 0 = true := by
  decide +kernel
theorem run1_27 : each (siteTest copies (block phi 1 7333 128)) 128 = true := by
  decide +kernel
theorem run1_28 : each (siteTest copies (block phi 1 7461 128)) 128 = true := by
  decide +kernel
theorem run1_29 : each (siteTest copies (block phi 1 7589 128)) 128 = true := by
  decide +kernel
theorem run1_30 : each (siteTest copies (block phi 1 7717 128)) 128 = true := by
  decide +kernel
theorem run1_31 : each (siteTest copies (block phi 1 7845 128)) 128 = true := by
  decide +kernel
theorem run1_32 : each (siteTest copies (block phi 1 7973 128)) 128 = true := by
  decide +kernel
theorem run1_33 : each (siteTest copies (block phi 1 8101 91)) 91 = true := by
  decide +kernel

theorem good1 (i : ℕ) (lo : 4096 ≤ i) (hi : i < 8192) : Good i := by
  rcases Nat.lt_or_ge i 4224 with h | g
  · exact good_block run1_0 (by decide) (by decide) (by decide) i lo h
  rcases Nat.lt_or_ge i 4352 with h | g
  · exact good_block run1_1 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 4480 with h | g
  · exact good_block run1_2 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 4608 with h | g
  · exact good_block run1_3 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 4736 with h | g
  · exact good_block run1_4 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 4864 with h | g
  · exact good_block run1_5 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 4992 with h | g
  · exact good_block run1_6 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 5120 with h | g
  · exact good_block run1_7 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 5248 with h | g
  · exact good_block run1_8 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 5376 with h | g
  · exact good_block run1_9 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 5504 with h | g
  · exact good_block run1_10 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 5632 with h | g
  · exact good_block run1_11 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 5760 with h | g
  · exact good_block run1_12 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 5888 with h | g
  · exact good_block run1_13 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 6016 with h | g
  · exact good_block run1_14 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 6144 with h | g
  · exact good_block run1_15 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 6272 with h | g
  · exact good_block run1_16 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 6400 with h | g
  · exact good_block run1_17 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 6528 with h | g
  · exact good_block run1_18 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 6656 with h | g
  · exact good_block run1_19 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 6784 with h | g
  · exact good_block run1_20 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 6912 with h | g
  · exact good_block run1_21 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 7040 with h | g
  · exact good_block run1_22 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 7168 with h | g
  · exact good_block run1_23 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 7296 with h | g
  · exact good_block run1_24 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 7332 with h | g
  · exact good_block run1_25 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 7333 with h | g
  · exact (by omega : i = 7332) ▸ good_single run1_26
  rcases Nat.lt_or_ge i 7461 with h | g
  · exact good_block run1_27 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 7589 with h | g
  · exact good_block run1_28 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 7717 with h | g
  · exact good_block run1_29 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 7845 with h | g
  · exact good_block run1_30 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 7973 with h | g
  · exact good_block run1_31 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 8101 with h | g
  · exact good_block run1_32 (by decide) (by decide) (by decide) i g h
  exact good_block run1_33 (by decide) (by decide) (by decide) i g hi

/-- **Window 1 of the field `sites`.** -/
theorem sites1 (Y : PacketJoin.Tables) :
    Sharded.window (PacketJoin.bank (PacketJoin.real Y)).siteOK 1 = true :=
  site_window Y (by decide) fun i lo hi top => good1 i lo (by omega)

end PacketFields
