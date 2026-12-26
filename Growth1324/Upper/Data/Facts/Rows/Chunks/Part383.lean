import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part015
import Growth1324.Upper.Data.Rows.Blocks.Part016
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part200
import Growth1324.Upper.Data.Rows.Outputs.Part201
import Growth1324.Upper.Data.Rows.Outputs.Part209

/-! Rows 392192 to 392347 of the row test, window 383 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, at most eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part383` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part383
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[1432,1433,1434,1435,1436,1437,1438,1439,1440,1441,1442,1443,1444,
    1532],[383],[179,180,191],[15625,15626,15627,15628,15629,15630,15631,15632,15637,15640,15641,15642,15643,15644,
    15645,15646,15647,15648,15649,15650,15651,15652,15653,15654,15655,15656,15657,15658,15659,15660,15661,15662,15663,
    15664,15665,15666,15667,15668,15669,15670,15671,15674,15675,15676,15677,15678,15679,15680,15681,15682,15683,15684,
    15685,15686,15687,16304,16305,16306],[191],[],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1438 (.fork 1435 (.fork 1433 (.fork 1432 (.one 1432 Edges.chunk01432) (.one 1433
    Edges.chunk01433)) (.fork 1434 (.one 1434 Edges.chunk01434) (.one 1435 Edges.chunk01435))) (.fork 1437
    (.fork 1436 (.one 1436 Edges.chunk01436) (.one 1437 Edges.chunk01437)) (.one 1438 Edges.chunk01438))) (.fork 1442
    (.fork 1440 (.fork 1439 (.one 1439 Edges.chunk01439) (.one 1440 Edges.chunk01440)) (.fork 1441 (.one 1441
    Edges.chunk01441) (.one 1442 Edges.chunk01442))) (.fork 1444 (.fork 1443 (.one 1443 Edges.chunk01443) (.one 1444
    Edges.chunk01444)) (.one 1532 Edges.chunk01532))))
  gauge := ChunkTree.get (.one 383 Gauges.chunk00383)
  start := ChunkTree.get (.fork 180 (.fork 179 (.one 179 OutputStarts.chunk00179) (.one 180 OutputStarts.chunk00180))
    (.one 191 OutputStarts.chunk00191))
  out := ChunkTree.get (.fork 15659 (.fork 15645 (.fork 15632 (.fork 15628 (.fork 15626 (.fork 15625 (.one 15625
    Outputs.chunk15625) (.one 15626 Outputs.chunk15626)) (.fork 15627 (.one 15627 Outputs.chunk15627) (.one 15628
    Outputs.chunk15628))) (.fork 15630 (.fork 15629 (.one 15629 Outputs.chunk15629) (.one 15630 Outputs.chunk15630))
    (.fork 15631 (.one 15631 Outputs.chunk15631) (.one 15632 Outputs.chunk15632)))) (.fork 15642 (.fork 15640
    (.fork 15637 (.one 15637 Outputs.chunk15637) (.one 15640 Outputs.chunk15640)) (.fork 15641 (.one 15641
    Outputs.chunk15641) (.one 15642 Outputs.chunk15642))) (.fork 15644 (.fork 15643 (.one 15643 Outputs.chunk15643)
    (.one 15644 Outputs.chunk15644)) (.one 15645 Outputs.chunk15645)))) (.fork 15652 (.fork 15649 (.fork 15647
    (.fork 15646 (.one 15646 Outputs.chunk15646) (.one 15647 Outputs.chunk15647)) (.fork 15648 (.one 15648
    Outputs.chunk15648) (.one 15649 Outputs.chunk15649))) (.fork 15651 (.fork 15650 (.one 15650 Outputs.chunk15650)
    (.one 15651 Outputs.chunk15651)) (.one 15652 Outputs.chunk15652))) (.fork 15656 (.fork 15654 (.fork 15653
    (.one 15653 Outputs.chunk15653) (.one 15654 Outputs.chunk15654)) (.fork 15655 (.one 15655 Outputs.chunk15655)
    (.one 15656 Outputs.chunk15656))) (.fork 15658 (.fork 15657 (.one 15657 Outputs.chunk15657) (.one 15658
    Outputs.chunk15658)) (.one 15659 Outputs.chunk15659))))) (.fork 15676 (.fork 15667 (.fork 15663 (.fork 15661
    (.fork 15660 (.one 15660 Outputs.chunk15660) (.one 15661 Outputs.chunk15661)) (.fork 15662 (.one 15662
    Outputs.chunk15662) (.one 15663 Outputs.chunk15663))) (.fork 15665 (.fork 15664 (.one 15664 Outputs.chunk15664)
    (.one 15665 Outputs.chunk15665)) (.fork 15666 (.one 15666 Outputs.chunk15666) (.one 15667 Outputs.chunk15667))))
    (.fork 15671 (.fork 15669 (.fork 15668 (.one 15668 Outputs.chunk15668) (.one 15669 Outputs.chunk15669))
    (.fork 15670 (.one 15670 Outputs.chunk15670) (.one 15671 Outputs.chunk15671))) (.fork 15675 (.fork 15674
    (.one 15674 Outputs.chunk15674) (.one 15675 Outputs.chunk15675)) (.one 15676 Outputs.chunk15676)))) (.fork 15683
    (.fork 15680 (.fork 15678 (.fork 15677 (.one 15677 Outputs.chunk15677) (.one 15678 Outputs.chunk15678))
    (.fork 15679 (.one 15679 Outputs.chunk15679) (.one 15680 Outputs.chunk15680))) (.fork 15682 (.fork 15681
    (.one 15681 Outputs.chunk15681) (.one 15682 Outputs.chunk15682)) (.one 15683 Outputs.chunk15683))) (.fork 15687
    (.fork 15685 (.fork 15684 (.one 15684 Outputs.chunk15684) (.one 15685 Outputs.chunk15685)) (.fork 15686
    (.one 15686 Outputs.chunk15686) (.one 15687 Outputs.chunk15687))) (.fork 16305 (.fork 16304 (.one 16304
    Outputs.chunk16304) (.one 16305 Outputs.chunk16305)) (.one 16306 Outputs.chunk16306))))))
  cstart := ChunkTree.get (.one 191 CopyStarts.chunk00191)
  copy := ChunkTree.get .none
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 392192 to 392199. -/
theorem rows000 : run test 392192 8 = true := by decide +kernel
/-- Rows 392200 to 392207. -/
theorem rows001 : run test 392200 8 = true := by decide +kernel
/-- Rows 392208 to 392215. -/
theorem rows002 : run test 392208 8 = true := by decide +kernel
/-- Rows 392216 to 392223. -/
theorem rows003 : run test 392216 8 = true := by decide +kernel
/-- Rows 392224 to 392231. -/
theorem rows004 : run test 392224 8 = true := by decide +kernel
/-- Rows 392232 to 392239. -/
theorem rows005 : run test 392232 8 = true := by decide +kernel
/-- Rows 392240 to 392247. -/
theorem rows006 : run test 392240 8 = true := by decide +kernel
/-- Rows 392248 to 392255. -/
theorem rows007 : run test 392248 8 = true := by decide +kernel
/-- Rows 392256 to 392263. -/
theorem rows008 : run test 392256 8 = true := by decide +kernel
/-- Rows 392264 to 392271. -/
theorem rows009 : run test 392264 8 = true := by decide +kernel
/-- Rows 392272 to 392279. -/
theorem rows010 : run test 392272 8 = true := by decide +kernel
/-- Rows 392280 to 392287. -/
theorem rows011 : run test 392280 8 = true := by decide +kernel
/-- Rows 392288 to 392295. -/
theorem rows012 : run test 392288 8 = true := by decide +kernel
/-- Rows 392296 to 392303. -/
theorem rows013 : run test 392296 8 = true := by decide +kernel
/-- Rows 392304 to 392311. -/
theorem rows014 : run test 392304 8 = true := by decide +kernel
/-- Rows 392312 to 392319. -/
theorem rows015 : run test 392312 8 = true := by decide +kernel
/-- Rows 392320 to 392327. -/
theorem rows016 : run test 392320 8 = true := by decide +kernel
/-- Rows 392328 to 392335. -/
theorem rows017 : run test 392328 8 = true := by decide +kernel
/-- Rows 392336 to 392343. -/
theorem rows018 : run test 392336 8 = true := by decide +kernel
/-- Rows 392344 to 392347. -/
theorem rows019 : run test 392344 4 = true := by decide +kernel

/-- Rows 392192 to 392319 pass. -/
theorem upto0016 : Upto test 392192 128 :=
  Upto.nil (p := test) (a := 392192) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 392192 to 392347 pass. -/
theorem rows : Upto test 392192 156 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019

end Growth1324.Upper.Data.RowWindows.Rows.Part383
