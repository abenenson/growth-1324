import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part147
import Growth1324.Upper.Data.Rows.Outputs.Part148
import Growth1324.Upper.Data.Rows.Outputs.Part149
import Growth1324.Upper.Data.Rows.Outputs.Part150
import Growth1324.Upper.Data.Rows.Outputs.Part177
import Growth1324.Upper.Data.Rows.Outputs.Part180
import Growth1324.Upper.Data.Rows.Outputs.Part181

/-! Rows 307200 to 308223 of the row test, window 300 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part300` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part300
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[872,874,876,880,881,882,883,885,888,889,890,892,895,897,903,904,905,
    1157,1158,1159,1160,1161,1162,1197,1198,1199,1200,1201,1202,1203],[300],[109,110,111,112,113,144,145,149,150],
    [11485,11486,11487,11488,11489,11490,11491,11492,11498,11499,11500,11501,11502,11503,11504,11505,11512,11513,
    11514,11515,11516,11517,11518,11519,11548,11549,11550,11551,11552,11553,11554,11555,11562,11563,11564,11565,11566,
    11567,11568,11569,11575,11576,11577,11578,11579,11580,11581,11582,11589,11590,11591,11592,11593,11594,11595,11608,
    11609,11610,11611,11612,11613,11614,11615,11622,11623,11624,11625,11626,11627,11628,11629,11635,11636,11637,11638,
    11639,11640,11641,11642,11655,11656,11657,11658,11659,11660,11661,11662,11668,11669,11670,11671,11672,11673,11674,
    11675,11700,11701,11702,11703,11704,11705,11706,11707,11708,11709,11710,11711,11712,11713,11714,11715,11716,11717,
    11718,11719,11720,11721,11722,11723,11724,11725,11726,11727,11728,11729,11730,11731,11732,11733,11734,11735,11736,
    11737,11738,11739,11740,11741,11743,11744,13820,13822,13824,13829,13830,13831,13832,13833,13834,13835,13836,13838,
    13840,13842,13845,13846,13847,13851,13852,13853,13854,13855,13856,13857,13858,14111,14113,14115,14117,14120,14122,
    14124,14127,14128,14130,14131,14132,14133,14134,14135,14136,14137,14138,14139,14140,14141,14142,14143,14144,14145,
    14146,14147,14148,14149,14150,14151],[111,113,144,145,150],[800,801,802,803,804,805,956,957,958,959,960],[65],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 903 (.fork 885 (.fork 880 (.fork 874 (.fork 872 (.one 872 Edges.chunk00872) (.one 874
    Edges.chunk00874)) (.fork 876 (.one 876 Edges.chunk00876) (.one 880 Edges.chunk00880))) (.fork 882 (.fork 881
    (.one 881 Edges.chunk00881) (.one 882 Edges.chunk00882)) (.fork 883 (.one 883 Edges.chunk00883) (.one 885
    Edges.chunk00885)))) (.fork 892 (.fork 889 (.fork 888 (.one 888 Edges.chunk00888) (.one 889 Edges.chunk00889))
    (.fork 890 (.one 890 Edges.chunk00890) (.one 892 Edges.chunk00892))) (.fork 897 (.fork 895 (.one 895
    Edges.chunk00895) (.one 897 Edges.chunk00897)) (.one 903 Edges.chunk00903)))) (.fork 1162 (.fork 1158 (.fork 905
    (.fork 904 (.one 904 Edges.chunk00904) (.one 905 Edges.chunk00905)) (.fork 1157 (.one 1157 Edges.chunk01157)
    (.one 1158 Edges.chunk01158))) (.fork 1160 (.fork 1159 (.one 1159 Edges.chunk01159) (.one 1160 Edges.chunk01160))
    (.fork 1161 (.one 1161 Edges.chunk01161) (.one 1162 Edges.chunk01162)))) (.fork 1200 (.fork 1198 (.fork 1197
    (.one 1197 Edges.chunk01197) (.one 1198 Edges.chunk01198)) (.fork 1199 (.one 1199 Edges.chunk01199) (.one 1200
    Edges.chunk01200))) (.fork 1202 (.fork 1201 (.one 1201 Edges.chunk01201) (.one 1202 Edges.chunk01202)) (.one 1203
    Edges.chunk01203)))))
  gauge := ChunkTree.get (.one 300 Gauges.chunk00300)
  start := ChunkTree.get (.fork 113 (.fork 111 (.fork 110 (.fork 109 (.one 109 OutputStarts.chunk00109) (.one 110
    OutputStarts.chunk00110)) (.one 111 OutputStarts.chunk00111)) (.fork 112 (.one 112 OutputStarts.chunk00112)
    (.one 113 OutputStarts.chunk00113))) (.fork 145 (.fork 144 (.one 144 OutputStarts.chunk00144) (.one 145
    OutputStarts.chunk00145)) (.fork 149 (.one 149 OutputStarts.chunk00149) (.one 150 OutputStarts.chunk00150))))
  out := ChunkTree.get (.fork 11702 (.fork 11589 (.fork 11548 (.fork 11502 (.fork 11491 (.fork 11488 (.fork 11486
    (.fork 11485 (.one 11485 Outputs.chunk11485) (.one 11486 Outputs.chunk11486)) (.fork 11487 (.one 11487
    Outputs.chunk11487) (.one 11488 Outputs.chunk11488))) (.fork 11490 (.fork 11489 (.one 11489 Outputs.chunk11489)
    (.one 11490 Outputs.chunk11490)) (.one 11491 Outputs.chunk11491))) (.fork 11499 (.fork 11498 (.fork 11492
    (.one 11492 Outputs.chunk11492) (.one 11498 Outputs.chunk11498)) (.one 11499 Outputs.chunk11499)) (.fork 11501
    (.fork 11500 (.one 11500 Outputs.chunk11500) (.one 11501 Outputs.chunk11501)) (.one 11502 Outputs.chunk11502))))
    (.fork 11514 (.fork 11505 (.fork 11504 (.fork 11503 (.one 11503 Outputs.chunk11503) (.one 11504
    Outputs.chunk11504)) (.one 11505 Outputs.chunk11505)) (.fork 11513 (.fork 11512 (.one 11512 Outputs.chunk11512)
    (.one 11513 Outputs.chunk11513)) (.one 11514 Outputs.chunk11514))) (.fork 11517 (.fork 11516 (.fork 11515
    (.one 11515 Outputs.chunk11515) (.one 11516 Outputs.chunk11516)) (.one 11517 Outputs.chunk11517)) (.fork 11519
    (.fork 11518 (.one 11518 Outputs.chunk11518) (.one 11519 Outputs.chunk11519)) (.one 11548 Outputs.chunk11548)))))
    (.fork 11566 (.fork 11554 (.fork 11551 (.fork 11550 (.fork 11549 (.one 11549 Outputs.chunk11549) (.one 11550
    Outputs.chunk11550)) (.one 11551 Outputs.chunk11551)) (.fork 11553 (.fork 11552 (.one 11552 Outputs.chunk11552)
    (.one 11553 Outputs.chunk11553)) (.one 11554 Outputs.chunk11554))) (.fork 11563 (.fork 11562 (.fork 11555
    (.one 11555 Outputs.chunk11555) (.one 11562 Outputs.chunk11562)) (.one 11563 Outputs.chunk11563)) (.fork 11565
    (.fork 11564 (.one 11564 Outputs.chunk11564) (.one 11565 Outputs.chunk11565)) (.one 11566 Outputs.chunk11566))))
    (.fork 11577 (.fork 11569 (.fork 11568 (.fork 11567 (.one 11567 Outputs.chunk11567) (.one 11568
    Outputs.chunk11568)) (.one 11569 Outputs.chunk11569)) (.fork 11576 (.fork 11575 (.one 11575 Outputs.chunk11575)
    (.one 11576 Outputs.chunk11576)) (.one 11577 Outputs.chunk11577))) (.fork 11580 (.fork 11579 (.fork 11578
    (.one 11578 Outputs.chunk11578) (.one 11579 Outputs.chunk11579)) (.one 11580 Outputs.chunk11580)) (.fork 11582
    (.fork 11581 (.one 11581 Outputs.chunk11581) (.one 11582 Outputs.chunk11582)) (.one 11589
    Outputs.chunk11589)))))) (.fork 11637 (.fork 11614 (.fork 11608 (.fork 11593 (.fork 11591 (.fork 11590
    (.one 11590 Outputs.chunk11590) (.one 11591 Outputs.chunk11591)) (.fork 11592 (.one 11592 Outputs.chunk11592)
    (.one 11593 Outputs.chunk11593))) (.fork 11595 (.fork 11594 (.one 11594 Outputs.chunk11594) (.one 11595
    Outputs.chunk11595)) (.one 11608 Outputs.chunk11608))) (.fork 11611 (.fork 11610 (.fork 11609 (.one 11609
    Outputs.chunk11609) (.one 11610 Outputs.chunk11610)) (.one 11611 Outputs.chunk11611)) (.fork 11613 (.fork 11612
    (.one 11612 Outputs.chunk11612) (.one 11613 Outputs.chunk11613)) (.one 11614 Outputs.chunk11614)))) (.fork 11626
    (.fork 11623 (.fork 11622 (.fork 11615 (.one 11615 Outputs.chunk11615) (.one 11622 Outputs.chunk11622))
    (.one 11623 Outputs.chunk11623)) (.fork 11625 (.fork 11624 (.one 11624 Outputs.chunk11624) (.one 11625
    Outputs.chunk11625)) (.one 11626 Outputs.chunk11626))) (.fork 11629 (.fork 11628 (.fork 11627 (.one 11627
    Outputs.chunk11627) (.one 11628 Outputs.chunk11628)) (.one 11629 Outputs.chunk11629)) (.fork 11636 (.fork 11635
    (.one 11635 Outputs.chunk11635) (.one 11636 Outputs.chunk11636)) (.one 11637 Outputs.chunk11637))))) (.fork 11661
    (.fork 11655 (.fork 11640 (.fork 11639 (.fork 11638 (.one 11638 Outputs.chunk11638) (.one 11639
    Outputs.chunk11639)) (.one 11640 Outputs.chunk11640)) (.fork 11642 (.fork 11641 (.one 11641 Outputs.chunk11641)
    (.one 11642 Outputs.chunk11642)) (.one 11655 Outputs.chunk11655))) (.fork 11658 (.fork 11657 (.fork 11656
    (.one 11656 Outputs.chunk11656) (.one 11657 Outputs.chunk11657)) (.one 11658 Outputs.chunk11658)) (.fork 11660
    (.fork 11659 (.one 11659 Outputs.chunk11659) (.one 11660 Outputs.chunk11660)) (.one 11661 Outputs.chunk11661))))
    (.fork 11672 (.fork 11669 (.fork 11668 (.fork 11662 (.one 11662 Outputs.chunk11662) (.one 11668
    Outputs.chunk11668)) (.one 11669 Outputs.chunk11669)) (.fork 11671 (.fork 11670 (.one 11670 Outputs.chunk11670)
    (.one 11671 Outputs.chunk11671)) (.one 11672 Outputs.chunk11672))) (.fork 11675 (.fork 11674 (.fork 11673
    (.one 11673 Outputs.chunk11673) (.one 11674 Outputs.chunk11674)) (.one 11675 Outputs.chunk11675)) (.fork 11701
    (.fork 11700 (.one 11700 Outputs.chunk11700) (.one 11701 Outputs.chunk11701)) (.one 11702
    Outputs.chunk11702))))))) (.fork 13833 (.fork 11727 (.fork 11715 (.fork 11709 (.fork 11706 (.fork 11704
    (.fork 11703 (.one 11703 Outputs.chunk11703) (.one 11704 Outputs.chunk11704)) (.fork 11705 (.one 11705
    Outputs.chunk11705) (.one 11706 Outputs.chunk11706))) (.fork 11708 (.fork 11707 (.one 11707 Outputs.chunk11707)
    (.one 11708 Outputs.chunk11708)) (.one 11709 Outputs.chunk11709))) (.fork 11712 (.fork 11711 (.fork 11710
    (.one 11710 Outputs.chunk11710) (.one 11711 Outputs.chunk11711)) (.one 11712 Outputs.chunk11712)) (.fork 11714
    (.fork 11713 (.one 11713 Outputs.chunk11713) (.one 11714 Outputs.chunk11714)) (.one 11715 Outputs.chunk11715))))
    (.fork 11721 (.fork 11718 (.fork 11717 (.fork 11716 (.one 11716 Outputs.chunk11716) (.one 11717
    Outputs.chunk11717)) (.one 11718 Outputs.chunk11718)) (.fork 11720 (.fork 11719 (.one 11719 Outputs.chunk11719)
    (.one 11720 Outputs.chunk11720)) (.one 11721 Outputs.chunk11721))) (.fork 11724 (.fork 11723 (.fork 11722
    (.one 11722 Outputs.chunk11722) (.one 11723 Outputs.chunk11723)) (.one 11724 Outputs.chunk11724)) (.fork 11726
    (.fork 11725 (.one 11725 Outputs.chunk11725) (.one 11726 Outputs.chunk11726)) (.one 11727 Outputs.chunk11727)))))
    (.fork 11739 (.fork 11733 (.fork 11730 (.fork 11729 (.fork 11728 (.one 11728 Outputs.chunk11728) (.one 11729
    Outputs.chunk11729)) (.one 11730 Outputs.chunk11730)) (.fork 11732 (.fork 11731 (.one 11731 Outputs.chunk11731)
    (.one 11732 Outputs.chunk11732)) (.one 11733 Outputs.chunk11733))) (.fork 11736 (.fork 11735 (.fork 11734
    (.one 11734 Outputs.chunk11734) (.one 11735 Outputs.chunk11735)) (.one 11736 Outputs.chunk11736)) (.fork 11738
    (.fork 11737 (.one 11737 Outputs.chunk11737) (.one 11738 Outputs.chunk11738)) (.one 11739 Outputs.chunk11739))))
    (.fork 13822 (.fork 11743 (.fork 11741 (.fork 11740 (.one 11740 Outputs.chunk11740) (.one 11741
    Outputs.chunk11741)) (.one 11743 Outputs.chunk11743)) (.fork 13820 (.fork 11744 (.one 11744 Outputs.chunk11744)
    (.one 13820 Outputs.chunk13820)) (.one 13822 Outputs.chunk13822))) (.fork 13830 (.fork 13829 (.fork 13824
    (.one 13824 Outputs.chunk13824) (.one 13829 Outputs.chunk13829)) (.one 13830 Outputs.chunk13830)) (.fork 13832
    (.fork 13831 (.one 13831 Outputs.chunk13831) (.one 13832 Outputs.chunk13832)) (.one 13833
    Outputs.chunk13833)))))) (.fork 14124 (.fork 13853 (.fork 13842 (.fork 13836 (.fork 13835 (.fork 13834
    (.one 13834 Outputs.chunk13834) (.one 13835 Outputs.chunk13835)) (.one 13836 Outputs.chunk13836)) (.fork 13840
    (.fork 13838 (.one 13838 Outputs.chunk13838) (.one 13840 Outputs.chunk13840)) (.one 13842 Outputs.chunk13842)))
    (.fork 13847 (.fork 13846 (.fork 13845 (.one 13845 Outputs.chunk13845) (.one 13846 Outputs.chunk13846))
    (.one 13847 Outputs.chunk13847)) (.fork 13852 (.fork 13851 (.one 13851 Outputs.chunk13851) (.one 13852
    Outputs.chunk13852)) (.one 13853 Outputs.chunk13853)))) (.fork 14111 (.fork 13856 (.fork 13855 (.fork 13854
    (.one 13854 Outputs.chunk13854) (.one 13855 Outputs.chunk13855)) (.one 13856 Outputs.chunk13856)) (.fork 13858
    (.fork 13857 (.one 13857 Outputs.chunk13857) (.one 13858 Outputs.chunk13858)) (.one 14111 Outputs.chunk14111)))
    (.fork 14117 (.fork 14115 (.fork 14113 (.one 14113 Outputs.chunk14113) (.one 14115 Outputs.chunk14115))
    (.one 14117 Outputs.chunk14117)) (.fork 14122 (.fork 14120 (.one 14120 Outputs.chunk14120) (.one 14122
    Outputs.chunk14122)) (.one 14124 Outputs.chunk14124))))) (.fork 14139 (.fork 14133 (.fork 14130 (.fork 14128
    (.fork 14127 (.one 14127 Outputs.chunk14127) (.one 14128 Outputs.chunk14128)) (.one 14130 Outputs.chunk14130))
    (.fork 14132 (.fork 14131 (.one 14131 Outputs.chunk14131) (.one 14132 Outputs.chunk14132)) (.one 14133
    Outputs.chunk14133))) (.fork 14136 (.fork 14135 (.fork 14134 (.one 14134 Outputs.chunk14134) (.one 14135
    Outputs.chunk14135)) (.one 14136 Outputs.chunk14136)) (.fork 14138 (.fork 14137 (.one 14137 Outputs.chunk14137)
    (.one 14138 Outputs.chunk14138)) (.one 14139 Outputs.chunk14139)))) (.fork 14145 (.fork 14142 (.fork 14141
    (.fork 14140 (.one 14140 Outputs.chunk14140) (.one 14141 Outputs.chunk14141)) (.one 14142 Outputs.chunk14142))
    (.fork 14144 (.fork 14143 (.one 14143 Outputs.chunk14143) (.one 14144 Outputs.chunk14144)) (.one 14145
    Outputs.chunk14145))) (.fork 14148 (.fork 14147 (.fork 14146 (.one 14146 Outputs.chunk14146) (.one 14147
    Outputs.chunk14147)) (.one 14148 Outputs.chunk14148)) (.fork 14150 (.fork 14149 (.one 14149 Outputs.chunk14149)
    (.one 14150 Outputs.chunk14150)) (.one 14151 Outputs.chunk14151))))))))
  cstart := ChunkTree.get (.fork 144 (.fork 113 (.fork 111 (.one 111 CopyStarts.chunk00111) (.one 113
    CopyStarts.chunk00113)) (.one 144 CopyStarts.chunk00144)) (.fork 145 (.one 145 CopyStarts.chunk00145) (.one 150
    CopyStarts.chunk00150)))
  copy := ChunkTree.get (.fork 805 (.fork 802 (.fork 801 (.fork 800 (.one 800 Copies.chunk00800) (.one 801
    Copies.chunk00801)) (.one 802 Copies.chunk00802)) (.fork 804 (.fork 803 (.one 803 Copies.chunk00803) (.one 804
    Copies.chunk00804)) (.one 805 Copies.chunk00805))) (.fork 958 (.fork 957 (.fork 956 (.one 956 Copies.chunk00956)
    (.one 957 Copies.chunk00957)) (.one 958 Copies.chunk00958)) (.fork 959 (.one 959 Copies.chunk00959) (.one 960
    Copies.chunk00960))))
  label := ChunkTree.get (.one 65 Labels.chunk00065)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 307200 to 307207. -/
theorem rows000 : run test 307200 8 = true := by decide +kernel
/-- Rows 307208 to 307215. -/
theorem rows001 : run test 307208 8 = true := by decide +kernel
/-- Rows 307216 to 307223. -/
theorem rows002 : run test 307216 8 = true := by decide +kernel
/-- Rows 307224 to 307231. -/
theorem rows003 : run test 307224 8 = true := by decide +kernel
/-- Rows 307232 to 307239. -/
theorem rows004 : run test 307232 8 = true := by decide +kernel
/-- Rows 307240 to 307247. -/
theorem rows005 : run test 307240 8 = true := by decide +kernel
/-- Rows 307248 to 307255. -/
theorem rows006 : run test 307248 8 = true := by decide +kernel
/-- Rows 307256 to 307263. -/
theorem rows007 : run test 307256 8 = true := by decide +kernel
/-- Rows 307264 to 307271. -/
theorem rows008 : run test 307264 8 = true := by decide +kernel
/-- Rows 307272 to 307279. -/
theorem rows009 : run test 307272 8 = true := by decide +kernel
/-- Rows 307280 to 307287. -/
theorem rows010 : run test 307280 8 = true := by decide +kernel
/-- Rows 307288 to 307295. -/
theorem rows011 : run test 307288 8 = true := by decide +kernel
/-- Rows 307296 to 307303. -/
theorem rows012 : run test 307296 8 = true := by decide +kernel
/-- Rows 307304 to 307311. -/
theorem rows013 : run test 307304 8 = true := by decide +kernel
/-- Rows 307312 to 307319. -/
theorem rows014 : run test 307312 8 = true := by decide +kernel
/-- Rows 307320 to 307327. -/
theorem rows015 : run test 307320 8 = true := by decide +kernel
/-- Rows 307328 to 307335. -/
theorem rows016 : run test 307328 8 = true := by decide +kernel
/-- Rows 307336 to 307343. -/
theorem rows017 : run test 307336 8 = true := by decide +kernel
/-- Rows 307344 to 307351. -/
theorem rows018 : run test 307344 8 = true := by decide +kernel
/-- Rows 307352 to 307359. -/
theorem rows019 : run test 307352 8 = true := by decide +kernel
/-- Rows 307360 to 307367. -/
theorem rows020 : run test 307360 8 = true := by decide +kernel
/-- Rows 307368 to 307375. -/
theorem rows021 : run test 307368 8 = true := by decide +kernel
/-- Rows 307376 to 307383. -/
theorem rows022 : run test 307376 8 = true := by decide +kernel
/-- Rows 307384 to 307391. -/
theorem rows023 : run test 307384 8 = true := by decide +kernel
/-- Rows 307392 to 307399. -/
theorem rows024 : run test 307392 8 = true := by decide +kernel
/-- Rows 307400 to 307407. -/
theorem rows025 : run test 307400 8 = true := by decide +kernel
/-- Rows 307408 to 307415. -/
theorem rows026 : run test 307408 8 = true := by decide +kernel
/-- Rows 307416 to 307423. -/
theorem rows027 : run test 307416 8 = true := by decide +kernel
/-- Rows 307424 to 307431. -/
theorem rows028 : run test 307424 8 = true := by decide +kernel
/-- Rows 307432 to 307439. -/
theorem rows029 : run test 307432 8 = true := by decide +kernel
/-- Rows 307440 to 307447. -/
theorem rows030 : run test 307440 8 = true := by decide +kernel
/-- Rows 307448 to 307455. -/
theorem rows031 : run test 307448 8 = true := by decide +kernel
/-- Rows 307456 to 307463. -/
theorem rows032 : run test 307456 8 = true := by decide +kernel
/-- Rows 307464 to 307471. -/
theorem rows033 : run test 307464 8 = true := by decide +kernel
/-- Rows 307472 to 307479. -/
theorem rows034 : run test 307472 8 = true := by decide +kernel
/-- Rows 307480 to 307487. -/
theorem rows035 : run test 307480 8 = true := by decide +kernel
/-- Rows 307488 to 307495. -/
theorem rows036 : run test 307488 8 = true := by decide +kernel
/-- Rows 307496 to 307503. -/
theorem rows037 : run test 307496 8 = true := by decide +kernel
/-- Rows 307504 to 307511. -/
theorem rows038 : run test 307504 8 = true := by decide +kernel
/-- Rows 307512 to 307519. -/
theorem rows039 : run test 307512 8 = true := by decide +kernel
/-- Rows 307520 to 307527. -/
theorem rows040 : run test 307520 8 = true := by decide +kernel
/-- Rows 307528 to 307535. -/
theorem rows041 : run test 307528 8 = true := by decide +kernel
/-- Rows 307536 to 307543. -/
theorem rows042 : run test 307536 8 = true := by decide +kernel
/-- Rows 307544 to 307551. -/
theorem rows043 : run test 307544 8 = true := by decide +kernel
/-- Rows 307552 to 307559. -/
theorem rows044 : run test 307552 8 = true := by decide +kernel
/-- Rows 307560 to 307567. -/
theorem rows045 : run test 307560 8 = true := by decide +kernel
/-- Rows 307568 to 307575. -/
theorem rows046 : run test 307568 8 = true := by decide +kernel
/-- Rows 307576 to 307583. -/
theorem rows047 : run test 307576 8 = true := by decide +kernel
/-- Rows 307584 to 307591. -/
theorem rows048 : run test 307584 8 = true := by decide +kernel
/-- Rows 307592 to 307599. -/
theorem rows049 : run test 307592 8 = true := by decide +kernel
/-- Rows 307600 to 307607. -/
theorem rows050 : run test 307600 8 = true := by decide +kernel
/-- Rows 307608 to 307615. -/
theorem rows051 : run test 307608 8 = true := by decide +kernel
/-- Rows 307616 to 307623. -/
theorem rows052 : run test 307616 8 = true := by decide +kernel
/-- Rows 307624 to 307631. -/
theorem rows053 : run test 307624 8 = true := by decide +kernel
/-- Rows 307632 to 307639. -/
theorem rows054 : run test 307632 8 = true := by decide +kernel
/-- Rows 307640 to 307647. -/
theorem rows055 : run test 307640 8 = true := by decide +kernel
/-- Rows 307648 to 307655. -/
theorem rows056 : run test 307648 8 = true := by decide +kernel
/-- Rows 307656 to 307663. -/
theorem rows057 : run test 307656 8 = true := by decide +kernel
/-- Rows 307664 to 307671. -/
theorem rows058 : run test 307664 8 = true := by decide +kernel
/-- Rows 307672 to 307679. -/
theorem rows059 : run test 307672 8 = true := by decide +kernel
/-- Rows 307680 to 307687. -/
theorem rows060 : run test 307680 8 = true := by decide +kernel
/-- Rows 307688 to 307695. -/
theorem rows061 : run test 307688 8 = true := by decide +kernel
/-- Rows 307696 to 307703. -/
theorem rows062 : run test 307696 8 = true := by decide +kernel
/-- Rows 307704 to 307711. -/
theorem rows063 : run test 307704 8 = true := by decide +kernel
/-- Rows 307712 to 307719. -/
theorem rows064 : run test 307712 8 = true := by decide +kernel
/-- Rows 307720 to 307727. -/
theorem rows065 : run test 307720 8 = true := by decide +kernel
/-- Rows 307728 to 307735. -/
theorem rows066 : run test 307728 8 = true := by decide +kernel
/-- Rows 307736 to 307743. -/
theorem rows067 : run test 307736 8 = true := by decide +kernel
/-- Rows 307744 to 307751. -/
theorem rows068 : run test 307744 8 = true := by decide +kernel
/-- Rows 307752 to 307759. -/
theorem rows069 : run test 307752 8 = true := by decide +kernel
/-- Rows 307760 to 307767. -/
theorem rows070 : run test 307760 8 = true := by decide +kernel
/-- Rows 307768 to 307775. -/
theorem rows071 : run test 307768 8 = true := by decide +kernel
/-- Rows 307776 to 307783. -/
theorem rows072 : run test 307776 8 = true := by decide +kernel
/-- Rows 307784 to 307791. -/
theorem rows073 : run test 307784 8 = true := by decide +kernel
/-- Rows 307792 to 307799. -/
theorem rows074 : run test 307792 8 = true := by decide +kernel
/-- Rows 307800 to 307807. -/
theorem rows075 : run test 307800 8 = true := by decide +kernel
/-- Rows 307808 to 307815. -/
theorem rows076 : run test 307808 8 = true := by decide +kernel
/-- Rows 307816 to 307823. -/
theorem rows077 : run test 307816 8 = true := by decide +kernel
/-- Rows 307824 to 307831. -/
theorem rows078 : run test 307824 8 = true := by decide +kernel
/-- Rows 307832 to 307839. -/
theorem rows079 : run test 307832 8 = true := by decide +kernel
/-- Rows 307840 to 307847. -/
theorem rows080 : run test 307840 8 = true := by decide +kernel
/-- Rows 307848 to 307855. -/
theorem rows081 : run test 307848 8 = true := by decide +kernel
/-- Rows 307856 to 307863. -/
theorem rows082 : run test 307856 8 = true := by decide +kernel
/-- Rows 307864 to 307871. -/
theorem rows083 : run test 307864 8 = true := by decide +kernel
/-- Rows 307872 to 307879. -/
theorem rows084 : run test 307872 8 = true := by decide +kernel
/-- Rows 307880 to 307887. -/
theorem rows085 : run test 307880 8 = true := by decide +kernel
/-- Rows 307888 to 307895. -/
theorem rows086 : run test 307888 8 = true := by decide +kernel
/-- Rows 307896 to 307903. -/
theorem rows087 : run test 307896 8 = true := by decide +kernel
/-- Rows 307904 to 307911. -/
theorem rows088 : run test 307904 8 = true := by decide +kernel
/-- Rows 307912 to 307919. -/
theorem rows089 : run test 307912 8 = true := by decide +kernel
/-- Rows 307920 to 307927. -/
theorem rows090 : run test 307920 8 = true := by decide +kernel
/-- Rows 307928 to 307935. -/
theorem rows091 : run test 307928 8 = true := by decide +kernel
/-- Rows 307936 to 307943. -/
theorem rows092 : run test 307936 8 = true := by decide +kernel
/-- Rows 307944 to 307951. -/
theorem rows093 : run test 307944 8 = true := by decide +kernel
/-- Rows 307952 to 307959. -/
theorem rows094 : run test 307952 8 = true := by decide +kernel
/-- Rows 307960 to 307967. -/
theorem rows095 : run test 307960 8 = true := by decide +kernel
/-- Rows 307968 to 307975. -/
theorem rows096 : run test 307968 8 = true := by decide +kernel
/-- Rows 307976 to 307983. -/
theorem rows097 : run test 307976 8 = true := by decide +kernel
/-- Rows 307984 to 307991. -/
theorem rows098 : run test 307984 8 = true := by decide +kernel
/-- Rows 307992 to 307999. -/
theorem rows099 : run test 307992 8 = true := by decide +kernel
/-- Rows 308000 to 308007. -/
theorem rows100 : run test 308000 8 = true := by decide +kernel
/-- Rows 308008 to 308015. -/
theorem rows101 : run test 308008 8 = true := by decide +kernel
/-- Rows 308016 to 308023. -/
theorem rows102 : run test 308016 8 = true := by decide +kernel
/-- Rows 308024 to 308031. -/
theorem rows103 : run test 308024 8 = true := by decide +kernel
/-- Rows 308032 to 308039. -/
theorem rows104 : run test 308032 8 = true := by decide +kernel
/-- Rows 308040 to 308047. -/
theorem rows105 : run test 308040 8 = true := by decide +kernel
/-- Rows 308048 to 308055. -/
theorem rows106 : run test 308048 8 = true := by decide +kernel
/-- Rows 308056 to 308063. -/
theorem rows107 : run test 308056 8 = true := by decide +kernel
/-- Rows 308064 to 308071. -/
theorem rows108 : run test 308064 8 = true := by decide +kernel
/-- Rows 308072 to 308079. -/
theorem rows109 : run test 308072 8 = true := by decide +kernel
/-- Rows 308080 to 308087. -/
theorem rows110 : run test 308080 8 = true := by decide +kernel
/-- Rows 308088 to 308095. -/
theorem rows111 : run test 308088 8 = true := by decide +kernel
/-- Rows 308096 to 308103. -/
theorem rows112 : run test 308096 8 = true := by decide +kernel
/-- Rows 308104 to 308111. -/
theorem rows113 : run test 308104 8 = true := by decide +kernel
/-- Rows 308112 to 308119. -/
theorem rows114 : run test 308112 8 = true := by decide +kernel
/-- Rows 308120 to 308127. -/
theorem rows115 : run test 308120 8 = true := by decide +kernel
/-- Rows 308128 to 308135. -/
theorem rows116 : run test 308128 8 = true := by decide +kernel
/-- Rows 308136 to 308143. -/
theorem rows117 : run test 308136 8 = true := by decide +kernel
/-- Rows 308144 to 308151. -/
theorem rows118 : run test 308144 8 = true := by decide +kernel
/-- Rows 308152 to 308159. -/
theorem rows119 : run test 308152 8 = true := by decide +kernel
/-- Rows 308160 to 308167. -/
theorem rows120 : run test 308160 8 = true := by decide +kernel
/-- Rows 308168 to 308175. -/
theorem rows121 : run test 308168 8 = true := by decide +kernel
/-- Rows 308176 to 308183. -/
theorem rows122 : run test 308176 8 = true := by decide +kernel
/-- Rows 308184 to 308191. -/
theorem rows123 : run test 308184 8 = true := by decide +kernel
/-- Rows 308192 to 308199. -/
theorem rows124 : run test 308192 8 = true := by decide +kernel
/-- Rows 308200 to 308207. -/
theorem rows125 : run test 308200 8 = true := by decide +kernel
/-- Rows 308208 to 308215. -/
theorem rows126 : run test 308208 8 = true := by decide +kernel
/-- Rows 308216 to 308223. -/
theorem rows127 : run test 308216 8 = true := by decide +kernel

/-- Rows 307200 to 307327 pass. -/
theorem upto0016 : Upto test 307200 128 :=
  Upto.nil (p := test) (a := 307200) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 307200 to 307455 pass. -/
theorem upto0032 : Upto test 307200 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 307200 to 307583 pass. -/
theorem upto0048 : Upto test 307200 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 307200 to 307711 pass. -/
theorem upto0064 : Upto test 307200 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 307200 to 307839 pass. -/
theorem upto0080 : Upto test 307200 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 307200 to 307967 pass. -/
theorem upto0096 : Upto test 307200 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 307200 to 308095 pass. -/
theorem upto0112 : Upto test 307200 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 307200 to 308223 pass. -/
theorem rows : Upto test 307200 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part300
