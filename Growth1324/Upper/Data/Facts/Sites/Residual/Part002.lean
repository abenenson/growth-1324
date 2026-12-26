import Growth1324.Upper.Check.SiteWalk.Residual.RealSites

/-! Window 2 of the field `sites`: sites 8192 to 12287. -/
namespace PacketFields
open Word22
open _root_.Tables (phi)

theorem run2_0 : each (siteTest copies (block phi 1 8192 128)) 128 = true := by
  decide +kernel
theorem run2_1 : each (siteTest copies (block phi 1 8320 128)) 128 = true := by
  decide +kernel
theorem run2_2 : each (siteTest copies (block phi 1 8448 128)) 128 = true := by
  decide +kernel
theorem run2_3 : each (siteTest copies (block phi 1 8576 128)) 128 = true := by
  decide +kernel
theorem run2_4 : each (siteTest copies (block phi 1 8704 128)) 128 = true := by
  decide +kernel
theorem run2_5 : each (siteTest copies (block phi 1 8832 128)) 128 = true := by
  decide +kernel
theorem run2_6 : each (siteTest copies (block phi 1 8960 128)) 128 = true := by
  decide +kernel
theorem run2_7 : each (siteTest copies (block phi 1 9088 128)) 128 = true := by
  decide +kernel
theorem run2_8 : each (siteTest copies (block phi 1 9216 128)) 128 = true := by
  decide +kernel
theorem run2_9 : each (siteTest copies (block phi 1 9344 128)) 128 = true := by
  decide +kernel
theorem run2_10 : each (siteTest copies (block phi 1 9472 128)) 128 = true := by
  decide +kernel
theorem run2_11 : each (siteTest copies (block phi 1 9600 128)) 128 = true := by
  decide +kernel
theorem run2_12 : each (siteTest copies (block phi 1 9728 128)) 128 = true := by
  decide +kernel
theorem run2_13 : each (siteTest copies (block phi 1 9856 128)) 128 = true := by
  decide +kernel
theorem run2_14 : each (siteTest copies (block phi 1 9984 128)) 128 = true := by
  decide +kernel
theorem run2_15 : each (siteTest copies (block phi 1 10112 128)) 128 = true := by
  decide +kernel
theorem run2_16 : each (siteTest copies (block phi 1 10240 128)) 128 = true := by
  decide +kernel
theorem run2_17 : each (siteTest copies (block phi 1 10368 128)) 128 = true := by
  decide +kernel
theorem run2_18 : each (siteTest copies (block phi 1 10496 128)) 128 = true := by
  decide +kernel
theorem run2_19 : each (siteTest copies (block phi 1 10624 128)) 128 = true := by
  decide +kernel
theorem run2_20 : each (siteTest copies (block phi 1 10752 128)) 128 = true := by
  decide +kernel
theorem run2_21 : each (siteTest copies (block phi 1 10880 128)) 128 = true := by
  decide +kernel
theorem run2_22 : each (siteTest copies (block phi 1 11008 128)) 128 = true := by
  decide +kernel
theorem run2_23 : each (siteTest copies (block phi 1 11136 128)) 128 = true := by
  decide +kernel
theorem run2_24 : each (siteTest copies (block phi 1 11264 128)) 128 = true := by
  decide +kernel
theorem run2_25 : each (siteTest copies (block phi 1 11392 128)) 128 = true := by
  decide +kernel
theorem run2_26 : each (siteTest copies (block phi 1 11520 128)) 128 = true := by
  decide +kernel
theorem run2_27 : each (siteTest copies (block phi 1 11648 128)) 128 = true := by
  decide +kernel
theorem run2_28 : each (siteTest copies (block phi 1 11776 128)) 128 = true := by
  decide +kernel
theorem run2_29 : each (siteTest copies (block phi 1 11904 128)) 128 = true := by
  decide +kernel
theorem run2_30 : each (siteTest copies (block phi 1 12032 128)) 128 = true := by
  decide +kernel
theorem run2_31 : each (siteTest copies (block phi 1 12160 128)) 128 = true := by
  decide +kernel

theorem good2 (i : ℕ) (lo : 8192 ≤ i) (hi : i < 12288) : Good i := by
  rcases Nat.lt_or_ge i 8320 with h | g
  · exact good_block run2_0 (by decide) (by decide) (by decide) i lo h
  rcases Nat.lt_or_ge i 8448 with h | g
  · exact good_block run2_1 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 8576 with h | g
  · exact good_block run2_2 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 8704 with h | g
  · exact good_block run2_3 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 8832 with h | g
  · exact good_block run2_4 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 8960 with h | g
  · exact good_block run2_5 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 9088 with h | g
  · exact good_block run2_6 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 9216 with h | g
  · exact good_block run2_7 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 9344 with h | g
  · exact good_block run2_8 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 9472 with h | g
  · exact good_block run2_9 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 9600 with h | g
  · exact good_block run2_10 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 9728 with h | g
  · exact good_block run2_11 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 9856 with h | g
  · exact good_block run2_12 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 9984 with h | g
  · exact good_block run2_13 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 10112 with h | g
  · exact good_block run2_14 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 10240 with h | g
  · exact good_block run2_15 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 10368 with h | g
  · exact good_block run2_16 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 10496 with h | g
  · exact good_block run2_17 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 10624 with h | g
  · exact good_block run2_18 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 10752 with h | g
  · exact good_block run2_19 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 10880 with h | g
  · exact good_block run2_20 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 11008 with h | g
  · exact good_block run2_21 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 11136 with h | g
  · exact good_block run2_22 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 11264 with h | g
  · exact good_block run2_23 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 11392 with h | g
  · exact good_block run2_24 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 11520 with h | g
  · exact good_block run2_25 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 11648 with h | g
  · exact good_block run2_26 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 11776 with h | g
  · exact good_block run2_27 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 11904 with h | g
  · exact good_block run2_28 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 12032 with h | g
  · exact good_block run2_29 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 12160 with h | g
  · exact good_block run2_30 (by decide) (by decide) (by decide) i g h
  exact good_block run2_31 (by decide) (by decide) (by decide) i g hi

/-- **Window 2 of the field `sites`.** -/
theorem sites2 (Y : PacketJoin.Tables) :
    Sharded.window (PacketJoin.bank (PacketJoin.real Y)).siteOK 2 = true :=
  site_window Y (by decide) fun i lo hi top => good2 i lo (by omega)

end PacketFields
