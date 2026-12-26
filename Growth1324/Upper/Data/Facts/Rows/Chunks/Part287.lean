import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part120
import Growth1324.Upper.Data.Rows.Outputs.Part121
import Growth1324.Upper.Data.Rows.Outputs.Part174
import Growth1324.Upper.Data.Rows.Outputs.Part175
import Growth1324.Upper.Data.Rows.Outputs.Part176

/-! Rows 293888 to 294911 of the row test, window 287 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part287` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part287
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[689,690,691,692,693,694,695,1136,1137,1138,1139,1140,1141,1142,1143,
    1144,1145,1147,1148,1149,1150,1151],[287],[86,142,143,144],[9370,9371,9373,9374,9376,9377,9380,9381,9383,9384,
    9388,9389,9391,9392,9393,9394,9395,9396,9398,9399,9400,9401,9402,9403,9404,9405,9406,9407,9408,9410,9411,9413,
    9414,9415,9416,9417,9418,9420,9421,9422,9423,9424,9425,9426,9427,9428,9429,9430,9432,9433,9435,9436,9437,9438,
    9439,9440,9441,9442,9443,9444,9445,9446,9447,9448,9449,9452,9453,9454,9455,9456,9457,9459,9460,9461,9462,9463,
    9464,9465,9466,9467,9469,9470,9471,9472,9473,9474,9475,9476,9477,9478,9479,9480,9481,13648,13652,13653,13654,
    13655,13656,13657,13658,13659,13661,13662,13663,13664,13665,13667,13668,13669,13670,13674,13675,13676,13677,13678,
    13679,13680,13683,13684,13685,13687,13689,13690,13691,13692,13696,13698,13699,13700,13702,13703,13704,13705,13725,
    13726,13727,13728,13729,13730,13731,13732,13733,13734,13735,13736,13737,13738,13739,13740,13741,13742,13743,13744,
    13745,13746,13747,13748,13749,13750,13751,13752,13753,13754,13755,13756,13757,13758,13759,13760,13761,13762,13763,
    13764,13765,13766,13767,13768,13769],[86,142,143,144],[639,641,642,643,644,645,646,647,648,649,650,651,652,653,
    654,655,656,657,658,939,940,941,942,943,946,947,948,949],[56,57,58],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1139 (.fork 694 (.fork 691 (.fork 690 (.fork 689 (.one 689 Edges.chunk00689) (.one 690
    Edges.chunk00690)) (.one 691 Edges.chunk00691)) (.fork 693 (.fork 692 (.one 692 Edges.chunk00692) (.one 693
    Edges.chunk00693)) (.one 694 Edges.chunk00694))) (.fork 1137 (.fork 1136 (.fork 695 (.one 695 Edges.chunk00695)
    (.one 1136 Edges.chunk01136)) (.one 1137 Edges.chunk01137)) (.fork 1138 (.one 1138 Edges.chunk01138) (.one 1139
    Edges.chunk01139)))) (.fork 1145 (.fork 1142 (.fork 1141 (.fork 1140 (.one 1140 Edges.chunk01140) (.one 1141
    Edges.chunk01141)) (.one 1142 Edges.chunk01142)) (.fork 1144 (.fork 1143 (.one 1143 Edges.chunk01143) (.one 1144
    Edges.chunk01144)) (.one 1145 Edges.chunk01145))) (.fork 1149 (.fork 1148 (.fork 1147 (.one 1147
    Edges.chunk01147) (.one 1148 Edges.chunk01148)) (.one 1149 Edges.chunk01149)) (.fork 1150 (.one 1150
    Edges.chunk01150) (.one 1151 Edges.chunk01151)))))
  gauge := ChunkTree.get (.one 287 Gauges.chunk00287)
  start := ChunkTree.get (.fork 142 (.fork 86 (.one 86 OutputStarts.chunk00086) (.one 142 OutputStarts.chunk00142))
    (.fork 143 (.one 143 OutputStarts.chunk00143) (.one 144 OutputStarts.chunk00144)))
  out := ChunkTree.get (.fork 9478 (.fork 9427 (.fork 9402 (.fork 9389 (.fork 9377 (.fork 9373 (.fork 9371
    (.fork 9370 (.one 9370 Outputs.chunk09370) (.one 9371 Outputs.chunk09371)) (.one 9373 Outputs.chunk09373))
    (.fork 9376 (.fork 9374 (.one 9374 Outputs.chunk09374) (.one 9376 Outputs.chunk09376)) (.one 9377
    Outputs.chunk09377))) (.fork 9383 (.fork 9381 (.fork 9380 (.one 9380 Outputs.chunk09380) (.one 9381
    Outputs.chunk09381)) (.one 9383 Outputs.chunk09383)) (.fork 9388 (.fork 9384 (.one 9384 Outputs.chunk09384)
    (.one 9388 Outputs.chunk09388)) (.one 9389 Outputs.chunk09389)))) (.fork 9396 (.fork 9393 (.fork 9392 (.fork 9391
    (.one 9391 Outputs.chunk09391) (.one 9392 Outputs.chunk09392)) (.one 9393 Outputs.chunk09393)) (.fork 9395
    (.fork 9394 (.one 9394 Outputs.chunk09394) (.one 9395 Outputs.chunk09395)) (.one 9396 Outputs.chunk09396)))
    (.fork 9400 (.fork 9399 (.fork 9398 (.one 9398 Outputs.chunk09398) (.one 9399 Outputs.chunk09399)) (.one 9400
    Outputs.chunk09400)) (.fork 9401 (.one 9401 Outputs.chunk09401) (.one 9402 Outputs.chunk09402))))) (.fork 9415
    (.fork 9408 (.fork 9405 (.fork 9404 (.fork 9403 (.one 9403 Outputs.chunk09403) (.one 9404 Outputs.chunk09404))
    (.one 9405 Outputs.chunk09405)) (.fork 9407 (.fork 9406 (.one 9406 Outputs.chunk09406) (.one 9407
    Outputs.chunk09407)) (.one 9408 Outputs.chunk09408))) (.fork 9413 (.fork 9411 (.fork 9410 (.one 9410
    Outputs.chunk09410) (.one 9411 Outputs.chunk09411)) (.one 9413 Outputs.chunk09413)) (.fork 9414 (.one 9414
    Outputs.chunk09414) (.one 9415 Outputs.chunk09415)))) (.fork 9422 (.fork 9418 (.fork 9417 (.fork 9416 (.one 9416
    Outputs.chunk09416) (.one 9417 Outputs.chunk09417)) (.one 9418 Outputs.chunk09418)) (.fork 9421 (.fork 9420
    (.one 9420 Outputs.chunk09420) (.one 9421 Outputs.chunk09421)) (.one 9422 Outputs.chunk09422))) (.fork 9425
    (.fork 9424 (.fork 9423 (.one 9423 Outputs.chunk09423) (.one 9424 Outputs.chunk09424)) (.one 9425
    Outputs.chunk09425)) (.fork 9426 (.one 9426 Outputs.chunk09426) (.one 9427 Outputs.chunk09427)))))) (.fork 9454
    (.fork 9441 (.fork 9435 (.fork 9430 (.fork 9429 (.fork 9428 (.one 9428 Outputs.chunk09428) (.one 9429
    Outputs.chunk09429)) (.one 9430 Outputs.chunk09430)) (.fork 9433 (.fork 9432 (.one 9432 Outputs.chunk09432)
    (.one 9433 Outputs.chunk09433)) (.one 9435 Outputs.chunk09435))) (.fork 9438 (.fork 9437 (.fork 9436 (.one 9436
    Outputs.chunk09436) (.one 9437 Outputs.chunk09437)) (.one 9438 Outputs.chunk09438)) (.fork 9440 (.fork 9439
    (.one 9439 Outputs.chunk09439) (.one 9440 Outputs.chunk09440)) (.one 9441 Outputs.chunk09441)))) (.fork 9447
    (.fork 9444 (.fork 9443 (.fork 9442 (.one 9442 Outputs.chunk09442) (.one 9443 Outputs.chunk09443)) (.one 9444
    Outputs.chunk09444)) (.fork 9446 (.fork 9445 (.one 9445 Outputs.chunk09445) (.one 9446 Outputs.chunk09446))
    (.one 9447 Outputs.chunk09447))) (.fork 9452 (.fork 9449 (.fork 9448 (.one 9448 Outputs.chunk09448) (.one 9449
    Outputs.chunk09449)) (.one 9452 Outputs.chunk09452)) (.fork 9453 (.one 9453 Outputs.chunk09453) (.one 9454
    Outputs.chunk09454))))) (.fork 9466 (.fork 9461 (.fork 9457 (.fork 9456 (.fork 9455 (.one 9455
    Outputs.chunk09455) (.one 9456 Outputs.chunk09456)) (.one 9457 Outputs.chunk09457)) (.fork 9460 (.fork 9459
    (.one 9459 Outputs.chunk09459) (.one 9460 Outputs.chunk09460)) (.one 9461 Outputs.chunk09461))) (.fork 9464
    (.fork 9463 (.fork 9462 (.one 9462 Outputs.chunk09462) (.one 9463 Outputs.chunk09463)) (.one 9464
    Outputs.chunk09464)) (.fork 9465 (.one 9465 Outputs.chunk09465) (.one 9466 Outputs.chunk09466)))) (.fork 9473
    (.fork 9470 (.fork 9469 (.fork 9467 (.one 9467 Outputs.chunk09467) (.one 9469 Outputs.chunk09469)) (.one 9470
    Outputs.chunk09470)) (.fork 9472 (.fork 9471 (.one 9471 Outputs.chunk09471) (.one 9472 Outputs.chunk09472))
    (.one 9473 Outputs.chunk09473))) (.fork 9476 (.fork 9475 (.fork 9474 (.one 9474 Outputs.chunk09474) (.one 9475
    Outputs.chunk09475)) (.one 9476 Outputs.chunk09476)) (.fork 9477 (.one 9477 Outputs.chunk09477) (.one 9478
    Outputs.chunk09478))))))) (.fork 13725 (.fork 13675 (.fork 13659 (.fork 13653 (.fork 9481 (.fork 9480 (.fork 9479
    (.one 9479 Outputs.chunk09479) (.one 9480 Outputs.chunk09480)) (.one 9481 Outputs.chunk09481)) (.fork 13652
    (.fork 13648 (.one 13648 Outputs.chunk13648) (.one 13652 Outputs.chunk13652)) (.one 13653 Outputs.chunk13653)))
    (.fork 13656 (.fork 13655 (.fork 13654 (.one 13654 Outputs.chunk13654) (.one 13655 Outputs.chunk13655))
    (.one 13656 Outputs.chunk13656)) (.fork 13658 (.fork 13657 (.one 13657 Outputs.chunk13657) (.one 13658
    Outputs.chunk13658)) (.one 13659 Outputs.chunk13659)))) (.fork 13667 (.fork 13663 (.fork 13662 (.fork 13661
    (.one 13661 Outputs.chunk13661) (.one 13662 Outputs.chunk13662)) (.one 13663 Outputs.chunk13663)) (.fork 13665
    (.fork 13664 (.one 13664 Outputs.chunk13664) (.one 13665 Outputs.chunk13665)) (.one 13667 Outputs.chunk13667)))
    (.fork 13670 (.fork 13669 (.fork 13668 (.one 13668 Outputs.chunk13668) (.one 13669 Outputs.chunk13669))
    (.one 13670 Outputs.chunk13670)) (.fork 13674 (.one 13674 Outputs.chunk13674) (.one 13675 Outputs.chunk13675)))))
    (.fork 13690 (.fork 13683 (.fork 13678 (.fork 13677 (.fork 13676 (.one 13676 Outputs.chunk13676) (.one 13677
    Outputs.chunk13677)) (.one 13678 Outputs.chunk13678)) (.fork 13680 (.fork 13679 (.one 13679 Outputs.chunk13679)
    (.one 13680 Outputs.chunk13680)) (.one 13683 Outputs.chunk13683))) (.fork 13687 (.fork 13685 (.fork 13684
    (.one 13684 Outputs.chunk13684) (.one 13685 Outputs.chunk13685)) (.one 13687 Outputs.chunk13687)) (.fork 13689
    (.one 13689 Outputs.chunk13689) (.one 13690 Outputs.chunk13690)))) (.fork 13700 (.fork 13696 (.fork 13692
    (.fork 13691 (.one 13691 Outputs.chunk13691) (.one 13692 Outputs.chunk13692)) (.one 13696 Outputs.chunk13696))
    (.fork 13699 (.fork 13698 (.one 13698 Outputs.chunk13698) (.one 13699 Outputs.chunk13699)) (.one 13700
    Outputs.chunk13700))) (.fork 13704 (.fork 13703 (.fork 13702 (.one 13702 Outputs.chunk13702) (.one 13703
    Outputs.chunk13703)) (.one 13704 Outputs.chunk13704)) (.fork 13705 (.one 13705 Outputs.chunk13705) (.one 13725
    Outputs.chunk13725)))))) (.fork 13747 (.fork 13736 (.fork 13731 (.fork 13728 (.fork 13727 (.fork 13726
    (.one 13726 Outputs.chunk13726) (.one 13727 Outputs.chunk13727)) (.one 13728 Outputs.chunk13728)) (.fork 13730
    (.fork 13729 (.one 13729 Outputs.chunk13729) (.one 13730 Outputs.chunk13730)) (.one 13731 Outputs.chunk13731)))
    (.fork 13734 (.fork 13733 (.fork 13732 (.one 13732 Outputs.chunk13732) (.one 13733 Outputs.chunk13733))
    (.one 13734 Outputs.chunk13734)) (.fork 13735 (.one 13735 Outputs.chunk13735) (.one 13736 Outputs.chunk13736))))
    (.fork 13742 (.fork 13739 (.fork 13738 (.fork 13737 (.one 13737 Outputs.chunk13737) (.one 13738
    Outputs.chunk13738)) (.one 13739 Outputs.chunk13739)) (.fork 13741 (.fork 13740 (.one 13740 Outputs.chunk13740)
    (.one 13741 Outputs.chunk13741)) (.one 13742 Outputs.chunk13742))) (.fork 13745 (.fork 13744 (.fork 13743
    (.one 13743 Outputs.chunk13743) (.one 13744 Outputs.chunk13744)) (.one 13745 Outputs.chunk13745)) (.fork 13746
    (.one 13746 Outputs.chunk13746) (.one 13747 Outputs.chunk13747))))) (.fork 13758 (.fork 13753 (.fork 13750
    (.fork 13749 (.fork 13748 (.one 13748 Outputs.chunk13748) (.one 13749 Outputs.chunk13749)) (.one 13750
    Outputs.chunk13750)) (.fork 13752 (.fork 13751 (.one 13751 Outputs.chunk13751) (.one 13752 Outputs.chunk13752))
    (.one 13753 Outputs.chunk13753))) (.fork 13756 (.fork 13755 (.fork 13754 (.one 13754 Outputs.chunk13754)
    (.one 13755 Outputs.chunk13755)) (.one 13756 Outputs.chunk13756)) (.fork 13757 (.one 13757 Outputs.chunk13757)
    (.one 13758 Outputs.chunk13758)))) (.fork 13764 (.fork 13761 (.fork 13760 (.fork 13759 (.one 13759
    Outputs.chunk13759) (.one 13760 Outputs.chunk13760)) (.one 13761 Outputs.chunk13761)) (.fork 13763 (.fork 13762
    (.one 13762 Outputs.chunk13762) (.one 13763 Outputs.chunk13763)) (.one 13764 Outputs.chunk13764))) (.fork 13767
    (.fork 13766 (.fork 13765 (.one 13765 Outputs.chunk13765) (.one 13766 Outputs.chunk13766)) (.one 13767
    Outputs.chunk13767)) (.fork 13768 (.one 13768 Outputs.chunk13768) (.one 13769 Outputs.chunk13769))))))))
  cstart := ChunkTree.get (.fork 142 (.fork 86 (.one 86 CopyStarts.chunk00086) (.one 142 CopyStarts.chunk00142))
    (.fork 143 (.one 143 CopyStarts.chunk00143) (.one 144 CopyStarts.chunk00144)))
  copy := ChunkTree.get (.fork 653 (.fork 646 (.fork 643 (.fork 641 (.fork 639 (.one 639 Copies.chunk00639) (.one 641
    Copies.chunk00641)) (.fork 642 (.one 642 Copies.chunk00642) (.one 643 Copies.chunk00643))) (.fork 645 (.fork 644
    (.one 644 Copies.chunk00644) (.one 645 Copies.chunk00645)) (.one 646 Copies.chunk00646))) (.fork 650 (.fork 648
    (.fork 647 (.one 647 Copies.chunk00647) (.one 648 Copies.chunk00648)) (.fork 649 (.one 649 Copies.chunk00649)
    (.one 650 Copies.chunk00650))) (.fork 652 (.fork 651 (.one 651 Copies.chunk00651) (.one 652 Copies.chunk00652))
    (.one 653 Copies.chunk00653)))) (.fork 940 (.fork 657 (.fork 655 (.fork 654 (.one 654 Copies.chunk00654)
    (.one 655 Copies.chunk00655)) (.fork 656 (.one 656 Copies.chunk00656) (.one 657 Copies.chunk00657))) (.fork 939
    (.fork 658 (.one 658 Copies.chunk00658) (.one 939 Copies.chunk00939)) (.one 940 Copies.chunk00940))) (.fork 946
    (.fork 942 (.fork 941 (.one 941 Copies.chunk00941) (.one 942 Copies.chunk00942)) (.fork 943 (.one 943
    Copies.chunk00943) (.one 946 Copies.chunk00946))) (.fork 948 (.fork 947 (.one 947 Copies.chunk00947) (.one 948
    Copies.chunk00948)) (.one 949 Copies.chunk00949)))))
  label := ChunkTree.get (.fork 57 (.fork 56 (.one 56 Labels.chunk00056) (.one 57 Labels.chunk00057)) (.one 58
    Labels.chunk00058))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 293888 to 293895. -/
theorem rows000 : run test 293888 8 = true := by decide +kernel
/-- Rows 293896 to 293903. -/
theorem rows001 : run test 293896 8 = true := by decide +kernel
/-- Rows 293904 to 293911. -/
theorem rows002 : run test 293904 8 = true := by decide +kernel
/-- Rows 293912 to 293919. -/
theorem rows003 : run test 293912 8 = true := by decide +kernel
/-- Rows 293920 to 293927. -/
theorem rows004 : run test 293920 8 = true := by decide +kernel
/-- Rows 293928 to 293935. -/
theorem rows005 : run test 293928 8 = true := by decide +kernel
/-- Rows 293936 to 293943. -/
theorem rows006 : run test 293936 8 = true := by decide +kernel
/-- Rows 293944 to 293951. -/
theorem rows007 : run test 293944 8 = true := by decide +kernel
/-- Rows 293952 to 293959. -/
theorem rows008 : run test 293952 8 = true := by decide +kernel
/-- Rows 293960 to 293967. -/
theorem rows009 : run test 293960 8 = true := by decide +kernel
/-- Rows 293968 to 293975. -/
theorem rows010 : run test 293968 8 = true := by decide +kernel
/-- Rows 293976 to 293983. -/
theorem rows011 : run test 293976 8 = true := by decide +kernel
/-- Rows 293984 to 293991. -/
theorem rows012 : run test 293984 8 = true := by decide +kernel
/-- Rows 293992 to 293999. -/
theorem rows013 : run test 293992 8 = true := by decide +kernel
/-- Rows 294000 to 294007. -/
theorem rows014 : run test 294000 8 = true := by decide +kernel
/-- Rows 294008 to 294015. -/
theorem rows015 : run test 294008 8 = true := by decide +kernel
/-- Rows 294016 to 294023. -/
theorem rows016 : run test 294016 8 = true := by decide +kernel
/-- Rows 294024 to 294031. -/
theorem rows017 : run test 294024 8 = true := by decide +kernel
/-- Rows 294032 to 294039. -/
theorem rows018 : run test 294032 8 = true := by decide +kernel
/-- Rows 294040 to 294047. -/
theorem rows019 : run test 294040 8 = true := by decide +kernel
/-- Rows 294048 to 294055. -/
theorem rows020 : run test 294048 8 = true := by decide +kernel
/-- Rows 294056 to 294063. -/
theorem rows021 : run test 294056 8 = true := by decide +kernel
/-- Rows 294064 to 294071. -/
theorem rows022 : run test 294064 8 = true := by decide +kernel
/-- Rows 294072 to 294079. -/
theorem rows023 : run test 294072 8 = true := by decide +kernel
/-- Rows 294080 to 294087. -/
theorem rows024 : run test 294080 8 = true := by decide +kernel
/-- Rows 294088 to 294095. -/
theorem rows025 : run test 294088 8 = true := by decide +kernel
/-- Rows 294096 to 294103. -/
theorem rows026 : run test 294096 8 = true := by decide +kernel
/-- Rows 294104 to 294111. -/
theorem rows027 : run test 294104 8 = true := by decide +kernel
/-- Rows 294112 to 294119. -/
theorem rows028 : run test 294112 8 = true := by decide +kernel
/-- Rows 294120 to 294127. -/
theorem rows029 : run test 294120 8 = true := by decide +kernel
/-- Rows 294128 to 294135. -/
theorem rows030 : run test 294128 8 = true := by decide +kernel
/-- Rows 294136 to 294143. -/
theorem rows031 : run test 294136 8 = true := by decide +kernel
/-- Rows 294144 to 294151. -/
theorem rows032 : run test 294144 8 = true := by decide +kernel
/-- Rows 294152 to 294159. -/
theorem rows033 : run test 294152 8 = true := by decide +kernel
/-- Rows 294160 to 294167. -/
theorem rows034 : run test 294160 8 = true := by decide +kernel
/-- Rows 294168 to 294175. -/
theorem rows035 : run test 294168 8 = true := by decide +kernel
/-- Rows 294176 to 294183. -/
theorem rows036 : run test 294176 8 = true := by decide +kernel
/-- Rows 294184 to 294191. -/
theorem rows037 : run test 294184 8 = true := by decide +kernel
/-- Rows 294192 to 294199. -/
theorem rows038 : run test 294192 8 = true := by decide +kernel
/-- Rows 294200 to 294207. -/
theorem rows039 : run test 294200 8 = true := by decide +kernel
/-- Rows 294208 to 294215. -/
theorem rows040 : run test 294208 8 = true := by decide +kernel
/-- Rows 294216 to 294223. -/
theorem rows041 : run test 294216 8 = true := by decide +kernel
/-- Rows 294224 to 294231. -/
theorem rows042 : run test 294224 8 = true := by decide +kernel
/-- Rows 294232 to 294239. -/
theorem rows043 : run test 294232 8 = true := by decide +kernel
/-- Rows 294240 to 294247. -/
theorem rows044 : run test 294240 8 = true := by decide +kernel
/-- Rows 294248 to 294255. -/
theorem rows045 : run test 294248 8 = true := by decide +kernel
/-- Rows 294256 to 294263. -/
theorem rows046 : run test 294256 8 = true := by decide +kernel
/-- Rows 294264 to 294271. -/
theorem rows047 : run test 294264 8 = true := by decide +kernel
/-- Rows 294272 to 294279. -/
theorem rows048 : run test 294272 8 = true := by decide +kernel
/-- Rows 294280 to 294287. -/
theorem rows049 : run test 294280 8 = true := by decide +kernel
/-- Rows 294288 to 294295. -/
theorem rows050 : run test 294288 8 = true := by decide +kernel
/-- Rows 294296 to 294303. -/
theorem rows051 : run test 294296 8 = true := by decide +kernel
/-- Rows 294304 to 294311. -/
theorem rows052 : run test 294304 8 = true := by decide +kernel
/-- Rows 294312 to 294319. -/
theorem rows053 : run test 294312 8 = true := by decide +kernel
/-- Rows 294320 to 294327. -/
theorem rows054 : run test 294320 8 = true := by decide +kernel
/-- Rows 294328 to 294335. -/
theorem rows055 : run test 294328 8 = true := by decide +kernel
/-- Rows 294336 to 294343. -/
theorem rows056 : run test 294336 8 = true := by decide +kernel
/-- Rows 294344 to 294351. -/
theorem rows057 : run test 294344 8 = true := by decide +kernel
/-- Rows 294352 to 294359. -/
theorem rows058 : run test 294352 8 = true := by decide +kernel
/-- Rows 294360 to 294367. -/
theorem rows059 : run test 294360 8 = true := by decide +kernel
/-- Rows 294368 to 294375. -/
theorem rows060 : run test 294368 8 = true := by decide +kernel
/-- Rows 294376 to 294383. -/
theorem rows061 : run test 294376 8 = true := by decide +kernel
/-- Rows 294384 to 294391. -/
theorem rows062 : run test 294384 8 = true := by decide +kernel
/-- Rows 294392 to 294399. -/
theorem rows063 : run test 294392 8 = true := by decide +kernel
/-- Rows 294400 to 294407. -/
theorem rows064 : run test 294400 8 = true := by decide +kernel
/-- Rows 294408 to 294415. -/
theorem rows065 : run test 294408 8 = true := by decide +kernel
/-- Rows 294416 to 294423. -/
theorem rows066 : run test 294416 8 = true := by decide +kernel
/-- Rows 294424 to 294431. -/
theorem rows067 : run test 294424 8 = true := by decide +kernel
/-- Rows 294432 to 294439. -/
theorem rows068 : run test 294432 8 = true := by decide +kernel
/-- Rows 294440 to 294447. -/
theorem rows069 : run test 294440 8 = true := by decide +kernel
/-- Rows 294448 to 294455. -/
theorem rows070 : run test 294448 8 = true := by decide +kernel
/-- Rows 294456 to 294463. -/
theorem rows071 : run test 294456 8 = true := by decide +kernel
/-- Rows 294464 to 294471. -/
theorem rows072 : run test 294464 8 = true := by decide +kernel
/-- Rows 294472 to 294479. -/
theorem rows073 : run test 294472 8 = true := by decide +kernel
/-- Rows 294480 to 294487. -/
theorem rows074 : run test 294480 8 = true := by decide +kernel
/-- Rows 294488 to 294495. -/
theorem rows075 : run test 294488 8 = true := by decide +kernel
/-- Rows 294496 to 294503. -/
theorem rows076 : run test 294496 8 = true := by decide +kernel
/-- Rows 294504 to 294511. -/
theorem rows077 : run test 294504 8 = true := by decide +kernel
/-- Rows 294512 to 294519. -/
theorem rows078 : run test 294512 8 = true := by decide +kernel
/-- Rows 294520 to 294527. -/
theorem rows079 : run test 294520 8 = true := by decide +kernel
/-- Rows 294528 to 294535. -/
theorem rows080 : run test 294528 8 = true := by decide +kernel
/-- Rows 294536 to 294543. -/
theorem rows081 : run test 294536 8 = true := by decide +kernel
/-- Rows 294544 to 294551. -/
theorem rows082 : run test 294544 8 = true := by decide +kernel
/-- Rows 294552 to 294559. -/
theorem rows083 : run test 294552 8 = true := by decide +kernel
/-- Rows 294560 to 294567. -/
theorem rows084 : run test 294560 8 = true := by decide +kernel
/-- Rows 294568 to 294575. -/
theorem rows085 : run test 294568 8 = true := by decide +kernel
/-- Rows 294576 to 294583. -/
theorem rows086 : run test 294576 8 = true := by decide +kernel
/-- Rows 294584 to 294591. -/
theorem rows087 : run test 294584 8 = true := by decide +kernel
/-- Rows 294592 to 294599. -/
theorem rows088 : run test 294592 8 = true := by decide +kernel
/-- Rows 294600 to 294607. -/
theorem rows089 : run test 294600 8 = true := by decide +kernel
/-- Rows 294608 to 294615. -/
theorem rows090 : run test 294608 8 = true := by decide +kernel
/-- Rows 294616 to 294623. -/
theorem rows091 : run test 294616 8 = true := by decide +kernel
/-- Rows 294624 to 294631. -/
theorem rows092 : run test 294624 8 = true := by decide +kernel
/-- Rows 294632 to 294639. -/
theorem rows093 : run test 294632 8 = true := by decide +kernel
/-- Rows 294640 to 294647. -/
theorem rows094 : run test 294640 8 = true := by decide +kernel
/-- Rows 294648 to 294655. -/
theorem rows095 : run test 294648 8 = true := by decide +kernel
/-- Rows 294656 to 294663. -/
theorem rows096 : run test 294656 8 = true := by decide +kernel
/-- Rows 294664 to 294671. -/
theorem rows097 : run test 294664 8 = true := by decide +kernel
/-- Rows 294672 to 294679. -/
theorem rows098 : run test 294672 8 = true := by decide +kernel
/-- Rows 294680 to 294687. -/
theorem rows099 : run test 294680 8 = true := by decide +kernel
/-- Rows 294688 to 294695. -/
theorem rows100 : run test 294688 8 = true := by decide +kernel
/-- Rows 294696 to 294703. -/
theorem rows101 : run test 294696 8 = true := by decide +kernel
/-- Rows 294704 to 294711. -/
theorem rows102 : run test 294704 8 = true := by decide +kernel
/-- Rows 294712 to 294719. -/
theorem rows103 : run test 294712 8 = true := by decide +kernel
/-- Rows 294720 to 294727. -/
theorem rows104 : run test 294720 8 = true := by decide +kernel
/-- Rows 294728 to 294735. -/
theorem rows105 : run test 294728 8 = true := by decide +kernel
/-- Rows 294736 to 294743. -/
theorem rows106 : run test 294736 8 = true := by decide +kernel
/-- Rows 294744 to 294751. -/
theorem rows107 : run test 294744 8 = true := by decide +kernel
/-- Rows 294752 to 294759. -/
theorem rows108 : run test 294752 8 = true := by decide +kernel
/-- Rows 294760 to 294767. -/
theorem rows109 : run test 294760 8 = true := by decide +kernel
/-- Rows 294768 to 294775. -/
theorem rows110 : run test 294768 8 = true := by decide +kernel
/-- Rows 294776 to 294783. -/
theorem rows111 : run test 294776 8 = true := by decide +kernel
/-- Rows 294784 to 294791. -/
theorem rows112 : run test 294784 8 = true := by decide +kernel
/-- Rows 294792 to 294799. -/
theorem rows113 : run test 294792 8 = true := by decide +kernel
/-- Rows 294800 to 294807. -/
theorem rows114 : run test 294800 8 = true := by decide +kernel
/-- Rows 294808 to 294815. -/
theorem rows115 : run test 294808 8 = true := by decide +kernel
/-- Rows 294816 to 294823. -/
theorem rows116 : run test 294816 8 = true := by decide +kernel
/-- Rows 294824 to 294831. -/
theorem rows117 : run test 294824 8 = true := by decide +kernel
/-- Rows 294832 to 294839. -/
theorem rows118 : run test 294832 8 = true := by decide +kernel
/-- Rows 294840 to 294847. -/
theorem rows119 : run test 294840 8 = true := by decide +kernel
/-- Rows 294848 to 294855. -/
theorem rows120 : run test 294848 8 = true := by decide +kernel
/-- Rows 294856 to 294863. -/
theorem rows121 : run test 294856 8 = true := by decide +kernel
/-- Rows 294864 to 294871. -/
theorem rows122 : run test 294864 8 = true := by decide +kernel
/-- Rows 294872 to 294879. -/
theorem rows123 : run test 294872 8 = true := by decide +kernel
/-- Rows 294880 to 294887. -/
theorem rows124 : run test 294880 8 = true := by decide +kernel
/-- Rows 294888 to 294895. -/
theorem rows125 : run test 294888 8 = true := by decide +kernel
/-- Rows 294896 to 294903. -/
theorem rows126 : run test 294896 8 = true := by decide +kernel
/-- Rows 294904 to 294911. -/
theorem rows127 : run test 294904 8 = true := by decide +kernel

/-- Rows 293888 to 294015 pass. -/
theorem upto0016 : Upto test 293888 128 :=
  Upto.nil (p := test) (a := 293888) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 293888 to 294143 pass. -/
theorem upto0032 : Upto test 293888 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 293888 to 294271 pass. -/
theorem upto0048 : Upto test 293888 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 293888 to 294399 pass. -/
theorem upto0064 : Upto test 293888 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 293888 to 294527 pass. -/
theorem upto0080 : Upto test 293888 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 293888 to 294655 pass. -/
theorem upto0096 : Upto test 293888 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 293888 to 294783 pass. -/
theorem upto0112 : Upto test 293888 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 293888 to 294911 pass. -/
theorem rows : Upto test 293888 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part287
