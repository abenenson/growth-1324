import Growth1324.Upper.Check.SiteWalk.Residual.RealSites

/-! Window 4 of the field `sites`: sites 16384 to 16795. -/
namespace PacketFields
open Word22
open _root_.Tables (phi)

theorem run4_0 : each (siteTest copies (block phi 2 16384 128)) 128 = true := by
  decide +kernel
theorem run4_1 : each (siteTest copies (block phi 2 16512 128)) 128 = true := by
  decide +kernel
theorem run4_2 : each (siteTest copies (block phi 2 16640 128)) 128 = true := by
  decide +kernel
theorem run4_3 : each (siteTest copies (block phi 2 16768 28)) 28 = true := by
  decide +kernel

theorem good4 (i : ℕ) (lo : 16384 ≤ i) (hi : i < 16796) : Good i := by
  rcases Nat.lt_or_ge i 16512 with h | g
  · exact good_block run4_0 (by decide) (by decide) (by decide) i lo h
  rcases Nat.lt_or_ge i 16640 with h | g
  · exact good_block run4_1 (by decide) (by decide) (by decide) i g h
  rcases Nat.lt_or_ge i 16768 with h | g
  · exact good_block run4_2 (by decide) (by decide) (by decide) i g h
  exact good_block run4_3 (by decide) (by decide) (by decide) i g hi

/-- **Window 4 of the field `sites`.** -/
theorem sites4 (Y : PacketJoin.Tables) :
    Sharded.window (PacketJoin.bank (PacketJoin.real Y)).siteOK 4 = true :=
  site_window Y (by decide) fun i lo hi top => good4 i lo (by omega)

end PacketFields
