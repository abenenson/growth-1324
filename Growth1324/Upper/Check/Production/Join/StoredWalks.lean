import Growth1324.Upper.Check.Production.Join.WalkField
import Growth1324.Upper.Check.Payments.Sites.StoredBanks
import Growth1324.Upper.Data.Payments.Columns.Gap

/-! The stored walks of the packet against the walks of the payment bank, all 16796 sites and eleven
cells each, in 33 blocks of 512. -/
namespace RealTables
open PaySites

theorem pathAt0 : block 16796 (pathOK bank GapReal.walkT) 0 = true := by decide +kernel
theorem pathAt1 : block 16796 (pathOK bank GapReal.walkT) 1 = true := by decide +kernel
theorem pathAt2 : block 16796 (pathOK bank GapReal.walkT) 2 = true := by decide +kernel
theorem pathAt3 : block 16796 (pathOK bank GapReal.walkT) 3 = true := by decide +kernel
theorem pathAt4 : block 16796 (pathOK bank GapReal.walkT) 4 = true := by decide +kernel
theorem pathAt5 : block 16796 (pathOK bank GapReal.walkT) 5 = true := by decide +kernel
theorem pathAt6 : block 16796 (pathOK bank GapReal.walkT) 6 = true := by decide +kernel
theorem pathAt7 : block 16796 (pathOK bank GapReal.walkT) 7 = true := by decide +kernel
theorem pathAt8 : block 16796 (pathOK bank GapReal.walkT) 8 = true := by decide +kernel
theorem pathAt9 : block 16796 (pathOK bank GapReal.walkT) 9 = true := by decide +kernel
theorem pathAt10 : block 16796 (pathOK bank GapReal.walkT) 10 = true := by decide +kernel
theorem pathAt11 : block 16796 (pathOK bank GapReal.walkT) 11 = true := by decide +kernel
theorem pathAt12 : block 16796 (pathOK bank GapReal.walkT) 12 = true := by decide +kernel
theorem pathAt13 : block 16796 (pathOK bank GapReal.walkT) 13 = true := by decide +kernel
theorem pathAt14 : block 16796 (pathOK bank GapReal.walkT) 14 = true := by decide +kernel
theorem pathAt15 : block 16796 (pathOK bank GapReal.walkT) 15 = true := by decide +kernel
theorem pathAt16 : block 16796 (pathOK bank GapReal.walkT) 16 = true := by decide +kernel
theorem pathAt17 : block 16796 (pathOK bank GapReal.walkT) 17 = true := by decide +kernel
theorem pathAt18 : block 16796 (pathOK bank GapReal.walkT) 18 = true := by decide +kernel
theorem pathAt19 : block 16796 (pathOK bank GapReal.walkT) 19 = true := by decide +kernel
theorem pathAt20 : block 16796 (pathOK bank GapReal.walkT) 20 = true := by decide +kernel
theorem pathAt21 : block 16796 (pathOK bank GapReal.walkT) 21 = true := by decide +kernel
theorem pathAt22 : block 16796 (pathOK bank GapReal.walkT) 22 = true := by decide +kernel
theorem pathAt23 : block 16796 (pathOK bank GapReal.walkT) 23 = true := by decide +kernel
theorem pathAt24 : block 16796 (pathOK bank GapReal.walkT) 24 = true := by decide +kernel
theorem pathAt25 : block 16796 (pathOK bank GapReal.walkT) 25 = true := by decide +kernel
theorem pathAt26 : block 16796 (pathOK bank GapReal.walkT) 26 = true := by decide +kernel
theorem pathAt27 : block 16796 (pathOK bank GapReal.walkT) 27 = true := by decide +kernel
theorem pathAt28 : block 16796 (pathOK bank GapReal.walkT) 28 = true := by decide +kernel
theorem pathAt29 : block 16796 (pathOK bank GapReal.walkT) 29 = true := by decide +kernel
theorem pathAt30 : block 16796 (pathOK bank GapReal.walkT) 30 = true := by decide +kernel
theorem pathAt31 : block 16796 (pathOK bank GapReal.walkT) 31 = true := by decide +kernel
theorem pathAt32 : block 16796 (pathOK bank GapReal.walkT) 32 = true := by decide +kernel

theorem paths_blocks : ∀ m, m < 33 → block 16796 (pathOK bank GapReal.walkT) m = true
  | 0, _ => pathAt0 | 1, _ => pathAt1 | 2, _ => pathAt2 | 3, _ => pathAt3 | 4, _ => pathAt4
  | 5, _ => pathAt5 | 6, _ => pathAt6 | 7, _ => pathAt7 | 8, _ => pathAt8 | 9, _ => pathAt9
  | 10, _ => pathAt10 | 11, _ => pathAt11 | 12, _ => pathAt12 | 13, _ => pathAt13
  | 14, _ => pathAt14 | 15, _ => pathAt15 | 16, _ => pathAt16 | 17, _ => pathAt17
  | 18, _ => pathAt18 | 19, _ => pathAt19 | 20, _ => pathAt20 | 21, _ => pathAt21
  | 22, _ => pathAt22 | 23, _ => pathAt23 | 24, _ => pathAt24 | 25, _ => pathAt25
  | 26, _ => pathAt26 | 27, _ => pathAt27 | 28, _ => pathAt28 | 29, _ => pathAt29
  | 30, _ => pathAt30 | 31, _ => pathAt31 | 32, _ => pathAt32
  | m+33, h => absurd h (by omega)

/-- **The field `walk` of `Supplied`,** which is also the one of `PaySites.Loaded`. -/
theorem paths : ∀ i, i < 16796 → PacketJoin.find GapReal.walkT 15 i = walkO bank i :=
  fun i hi => path_sound hi (block_sound hi (paths_blocks (i/512) (by omega)))

/-- A tree that is one level too high holds no walk at height 15 and is refused. -/
theorem path_moved : pathOK bank (.node GapReal.walkT GapReal.walkT) 0 = false := by
  decide +kernel

end RealTables
