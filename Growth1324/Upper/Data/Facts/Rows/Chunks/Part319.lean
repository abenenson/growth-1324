import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part082
import Growth1324.Upper.Data.Rows.Outputs.Part083
import Growth1324.Upper.Data.Rows.Outputs.Part084
import Growth1324.Upper.Data.Rows.Outputs.Part085
import Growth1324.Upper.Data.Rows.Outputs.Part086
import Growth1324.Upper.Data.Rows.Outputs.Part173
import Growth1324.Upper.Data.Rows.Outputs.Part174
import Growth1324.Upper.Data.Rows.Outputs.Part187

/-! Rows 326656 to 327679 of the row test, window 319 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part319` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part319
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[454,456,463,464,468,469,470,472,473,475,476,1123,1124,1126,1127,1271,
    1272,1275,1276,1277,1278,1279],[319],[56,57,58,59,140,158,159,160],[6426,6434,6455,6456,6510,6511,6519,6567,6570,
    6571,6572,6573,6574,6576,6579,6580,6581,6582,6583,6585,6586,6588,6589,6590,6591,6592,6593,6595,6598,6599,6600,
    6601,6602,6607,6608,6609,6610,6663,6666,6667,6668,6669,6670,6673,6676,6677,6678,6679,6680,6682,6685,6686,6687,
    6688,6689,6691,6694,6695,6696,6697,6698,6704,6705,6706,6707,6760,6763,6764,6765,6766,6767,6769,13538,13539,13540,
    13541,13542,13543,13545,13546,13547,13559,13560,13561,13562,13563,13564,13565,13566,13567,13568,13569,13570,13571,
    13572,13573,13574,13575,14598,14600,14602,14605,14607,14624,14625,14626,14627,14628,14629,14630,14631,14632,14633,
    14634,14635,14636,14637,14638,14639,14640,14641,14642,14643,14644,14645,14646,14647,14648],[56,57,58,59,140,159,
    160],[524,525,526,527,528,538,539,540,541,542,543,544,545,546,547,548,549,550,925,926,927,929],[71,72],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 476 (.fork 469 (.fork 463 (.fork 456 (.fork 454 (.one 454 Edges.chunk00454) (.one 456
    Edges.chunk00456)) (.one 463 Edges.chunk00463)) (.fork 468 (.fork 464 (.one 464 Edges.chunk00464) (.one 468
    Edges.chunk00468)) (.one 469 Edges.chunk00469))) (.fork 473 (.fork 472 (.fork 470 (.one 470 Edges.chunk00470)
    (.one 472 Edges.chunk00472)) (.one 473 Edges.chunk00473)) (.fork 475 (.one 475 Edges.chunk00475) (.one 476
    Edges.chunk00476)))) (.fork 1272 (.fork 1126 (.fork 1124 (.fork 1123 (.one 1123 Edges.chunk01123) (.one 1124
    Edges.chunk01124)) (.one 1126 Edges.chunk01126)) (.fork 1271 (.fork 1127 (.one 1127 Edges.chunk01127) (.one 1271
    Edges.chunk01271)) (.one 1272 Edges.chunk01272))) (.fork 1277 (.fork 1276 (.fork 1275 (.one 1275
    Edges.chunk01275) (.one 1276 Edges.chunk01276)) (.one 1277 Edges.chunk01277)) (.fork 1278 (.one 1278
    Edges.chunk01278) (.one 1279 Edges.chunk01279)))))
  gauge := ChunkTree.get (.one 319 Gauges.chunk00319)
  start := ChunkTree.get (.fork 59 (.fork 57 (.fork 56 (.one 56 OutputStarts.chunk00056) (.one 57
    OutputStarts.chunk00057)) (.fork 58 (.one 58 OutputStarts.chunk00058) (.one 59 OutputStarts.chunk00059)))
    (.fork 158 (.fork 140 (.one 140 OutputStarts.chunk00140) (.one 158 OutputStarts.chunk00158)) (.fork 159 (.one 159
    OutputStarts.chunk00159) (.one 160 OutputStarts.chunk00160))))
  out := ChunkTree.get (.fork 6706 (.fork 6601 (.fork 6580 (.fork 6567 (.fork 6456 (.fork 6434 (.fork 6426 (.one 6426
    Outputs.chunk06426) (.one 6434 Outputs.chunk06434)) (.fork 6455 (.one 6455 Outputs.chunk06455) (.one 6456
    Outputs.chunk06456))) (.fork 6511 (.fork 6510 (.one 6510 Outputs.chunk06510) (.one 6511 Outputs.chunk06511))
    (.fork 6519 (.one 6519 Outputs.chunk06519) (.one 6567 Outputs.chunk06567)))) (.fork 6573 (.fork 6571 (.fork 6570
    (.one 6570 Outputs.chunk06570) (.one 6571 Outputs.chunk06571)) (.fork 6572 (.one 6572 Outputs.chunk06572)
    (.one 6573 Outputs.chunk06573))) (.fork 6576 (.fork 6574 (.one 6574 Outputs.chunk06574) (.one 6576
    Outputs.chunk06576)) (.fork 6579 (.one 6579 Outputs.chunk06579) (.one 6580 Outputs.chunk06580))))) (.fork 6590
    (.fork 6585 (.fork 6582 (.fork 6581 (.one 6581 Outputs.chunk06581) (.one 6582 Outputs.chunk06582)) (.fork 6583
    (.one 6583 Outputs.chunk06583) (.one 6585 Outputs.chunk06585))) (.fork 6588 (.fork 6586 (.one 6586
    Outputs.chunk06586) (.one 6588 Outputs.chunk06588)) (.fork 6589 (.one 6589 Outputs.chunk06589) (.one 6590
    Outputs.chunk06590)))) (.fork 6595 (.fork 6592 (.fork 6591 (.one 6591 Outputs.chunk06591) (.one 6592
    Outputs.chunk06592)) (.fork 6593 (.one 6593 Outputs.chunk06593) (.one 6595 Outputs.chunk06595))) (.fork 6599
    (.fork 6598 (.one 6598 Outputs.chunk06598) (.one 6599 Outputs.chunk06599)) (.fork 6600 (.one 6600
    Outputs.chunk06600) (.one 6601 Outputs.chunk06601)))))) (.fork 6679 (.fork 6667 (.fork 6609 (.fork 6607
    (.fork 6602 (.one 6602 Outputs.chunk06602) (.one 6607 Outputs.chunk06607)) (.fork 6608 (.one 6608
    Outputs.chunk06608) (.one 6609 Outputs.chunk06609))) (.fork 6663 (.fork 6610 (.one 6610 Outputs.chunk06610)
    (.one 6663 Outputs.chunk06663)) (.fork 6666 (.one 6666 Outputs.chunk06666) (.one 6667 Outputs.chunk06667))))
    (.fork 6673 (.fork 6669 (.fork 6668 (.one 6668 Outputs.chunk06668) (.one 6669 Outputs.chunk06669)) (.fork 6670
    (.one 6670 Outputs.chunk06670) (.one 6673 Outputs.chunk06673))) (.fork 6677 (.fork 6676 (.one 6676
    Outputs.chunk06676) (.one 6677 Outputs.chunk06677)) (.fork 6678 (.one 6678 Outputs.chunk06678) (.one 6679
    Outputs.chunk06679))))) (.fork 6691 (.fork 6686 (.fork 6682 (.fork 6680 (.one 6680 Outputs.chunk06680) (.one 6682
    Outputs.chunk06682)) (.fork 6685 (.one 6685 Outputs.chunk06685) (.one 6686 Outputs.chunk06686))) (.fork 6688
    (.fork 6687 (.one 6687 Outputs.chunk06687) (.one 6688 Outputs.chunk06688)) (.fork 6689 (.one 6689
    Outputs.chunk06689) (.one 6691 Outputs.chunk06691)))) (.fork 6697 (.fork 6695 (.fork 6694 (.one 6694
    Outputs.chunk06694) (.one 6695 Outputs.chunk06695)) (.fork 6696 (.one 6696 Outputs.chunk06696) (.one 6697
    Outputs.chunk06697))) (.fork 6704 (.fork 6698 (.one 6698 Outputs.chunk06698) (.one 6704 Outputs.chunk06704))
    (.fork 6705 (.one 6705 Outputs.chunk06705) (.one 6706 Outputs.chunk06706))))))) (.fork 13573 (.fork 13546
    (.fork 6769 (.fork 6764 (.fork 6760 (.fork 6707 (.one 6707 Outputs.chunk06707) (.one 6760 Outputs.chunk06760))
    (.fork 6763 (.one 6763 Outputs.chunk06763) (.one 6764 Outputs.chunk06764))) (.fork 6766 (.fork 6765 (.one 6765
    Outputs.chunk06765) (.one 6766 Outputs.chunk06766)) (.fork 6767 (.one 6767 Outputs.chunk06767) (.one 6769
    Outputs.chunk06769)))) (.fork 13541 (.fork 13539 (.fork 13538 (.one 13538 Outputs.chunk13538) (.one 13539
    Outputs.chunk13539)) (.fork 13540 (.one 13540 Outputs.chunk13540) (.one 13541 Outputs.chunk13541))) (.fork 13543
    (.fork 13542 (.one 13542 Outputs.chunk13542) (.one 13543 Outputs.chunk13543)) (.fork 13545 (.one 13545
    Outputs.chunk13545) (.one 13546 Outputs.chunk13546))))) (.fork 13565 (.fork 13561 (.fork 13559 (.fork 13547
    (.one 13547 Outputs.chunk13547) (.one 13559 Outputs.chunk13559)) (.fork 13560 (.one 13560 Outputs.chunk13560)
    (.one 13561 Outputs.chunk13561))) (.fork 13563 (.fork 13562 (.one 13562 Outputs.chunk13562) (.one 13563
    Outputs.chunk13563)) (.fork 13564 (.one 13564 Outputs.chunk13564) (.one 13565 Outputs.chunk13565)))) (.fork 13569
    (.fork 13567 (.fork 13566 (.one 13566 Outputs.chunk13566) (.one 13567 Outputs.chunk13567)) (.fork 13568
    (.one 13568 Outputs.chunk13568) (.one 13569 Outputs.chunk13569))) (.fork 13571 (.fork 13570 (.one 13570
    Outputs.chunk13570) (.one 13571 Outputs.chunk13571)) (.fork 13572 (.one 13572 Outputs.chunk13572) (.one 13573
    Outputs.chunk13573)))))) (.fork 14632 (.fork 14624 (.fork 14600 (.fork 13575 (.fork 13574 (.one 13574
    Outputs.chunk13574) (.one 13575 Outputs.chunk13575)) (.fork 14598 (.one 14598 Outputs.chunk14598) (.one 14600
    Outputs.chunk14600))) (.fork 14605 (.fork 14602 (.one 14602 Outputs.chunk14602) (.one 14605 Outputs.chunk14605))
    (.fork 14607 (.one 14607 Outputs.chunk14607) (.one 14624 Outputs.chunk14624)))) (.fork 14628 (.fork 14626
    (.fork 14625 (.one 14625 Outputs.chunk14625) (.one 14626 Outputs.chunk14626)) (.fork 14627 (.one 14627
    Outputs.chunk14627) (.one 14628 Outputs.chunk14628))) (.fork 14630 (.fork 14629 (.one 14629 Outputs.chunk14629)
    (.one 14630 Outputs.chunk14630)) (.fork 14631 (.one 14631 Outputs.chunk14631) (.one 14632 Outputs.chunk14632)))))
    (.fork 14640 (.fork 14636 (.fork 14634 (.fork 14633 (.one 14633 Outputs.chunk14633) (.one 14634
    Outputs.chunk14634)) (.fork 14635 (.one 14635 Outputs.chunk14635) (.one 14636 Outputs.chunk14636))) (.fork 14638
    (.fork 14637 (.one 14637 Outputs.chunk14637) (.one 14638 Outputs.chunk14638)) (.fork 14639 (.one 14639
    Outputs.chunk14639) (.one 14640 Outputs.chunk14640)))) (.fork 14644 (.fork 14642 (.fork 14641 (.one 14641
    Outputs.chunk14641) (.one 14642 Outputs.chunk14642)) (.fork 14643 (.one 14643 Outputs.chunk14643) (.one 14644
    Outputs.chunk14644))) (.fork 14646 (.fork 14645 (.one 14645 Outputs.chunk14645) (.one 14646 Outputs.chunk14646))
    (.fork 14647 (.one 14647 Outputs.chunk14647) (.one 14648 Outputs.chunk14648))))))))
  cstart := ChunkTree.get (.fork 59 (.fork 57 (.fork 56 (.one 56 CopyStarts.chunk00056) (.one 57
    CopyStarts.chunk00057)) (.fork 58 (.one 58 CopyStarts.chunk00058) (.one 59 CopyStarts.chunk00059))) (.fork 159
    (.fork 140 (.one 140 CopyStarts.chunk00140) (.one 159 CopyStarts.chunk00159)) (.one 160 CopyStarts.chunk00160)))
  copy := ChunkTree.get (.fork 543 (.fork 538 (.fork 526 (.fork 525 (.fork 524 (.one 524 Copies.chunk00524) (.one 525
    Copies.chunk00525)) (.one 526 Copies.chunk00526)) (.fork 528 (.fork 527 (.one 527 Copies.chunk00527) (.one 528
    Copies.chunk00528)) (.one 538 Copies.chunk00538))) (.fork 541 (.fork 540 (.fork 539 (.one 539 Copies.chunk00539)
    (.one 540 Copies.chunk00540)) (.one 541 Copies.chunk00541)) (.fork 542 (.one 542 Copies.chunk00542) (.one 543
    Copies.chunk00543)))) (.fork 549 (.fork 546 (.fork 545 (.fork 544 (.one 544 Copies.chunk00544) (.one 545
    Copies.chunk00545)) (.one 546 Copies.chunk00546)) (.fork 548 (.fork 547 (.one 547 Copies.chunk00547) (.one 548
    Copies.chunk00548)) (.one 549 Copies.chunk00549))) (.fork 926 (.fork 925 (.fork 550 (.one 550 Copies.chunk00550)
    (.one 925 Copies.chunk00925)) (.one 926 Copies.chunk00926)) (.fork 927 (.one 927 Copies.chunk00927) (.one 929
    Copies.chunk00929)))))
  label := ChunkTree.get (.fork 71 (.one 71 Labels.chunk00071) (.one 72 Labels.chunk00072))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 326656 to 326663. -/
theorem rows000 : run test 326656 8 = true := by decide +kernel
/-- Rows 326664 to 326671. -/
theorem rows001 : run test 326664 8 = true := by decide +kernel
/-- Rows 326672 to 326679. -/
theorem rows002 : run test 326672 8 = true := by decide +kernel
/-- Rows 326680 to 326687. -/
theorem rows003 : run test 326680 8 = true := by decide +kernel
/-- Rows 326688 to 326695. -/
theorem rows004 : run test 326688 8 = true := by decide +kernel
/-- Rows 326696 to 326703. -/
theorem rows005 : run test 326696 8 = true := by decide +kernel
/-- Rows 326704 to 326711. -/
theorem rows006 : run test 326704 8 = true := by decide +kernel
/-- Rows 326712 to 326719. -/
theorem rows007 : run test 326712 8 = true := by decide +kernel
/-- Rows 326720 to 326727. -/
theorem rows008 : run test 326720 8 = true := by decide +kernel
/-- Rows 326728 to 326735. -/
theorem rows009 : run test 326728 8 = true := by decide +kernel
/-- Rows 326736 to 326743. -/
theorem rows010 : run test 326736 8 = true := by decide +kernel
/-- Rows 326744 to 326751. -/
theorem rows011 : run test 326744 8 = true := by decide +kernel
/-- Rows 326752 to 326759. -/
theorem rows012 : run test 326752 8 = true := by decide +kernel
/-- Rows 326760 to 326767. -/
theorem rows013 : run test 326760 8 = true := by decide +kernel
/-- Rows 326768 to 326775. -/
theorem rows014 : run test 326768 8 = true := by decide +kernel
/-- Rows 326776 to 326783. -/
theorem rows015 : run test 326776 8 = true := by decide +kernel
/-- Rows 326784 to 326791. -/
theorem rows016 : run test 326784 8 = true := by decide +kernel
/-- Rows 326792 to 326799. -/
theorem rows017 : run test 326792 8 = true := by decide +kernel
/-- Rows 326800 to 326807. -/
theorem rows018 : run test 326800 8 = true := by decide +kernel
/-- Rows 326808 to 326815. -/
theorem rows019 : run test 326808 8 = true := by decide +kernel
/-- Rows 326816 to 326823. -/
theorem rows020 : run test 326816 8 = true := by decide +kernel
/-- Rows 326824 to 326831. -/
theorem rows021 : run test 326824 8 = true := by decide +kernel
/-- Rows 326832 to 326839. -/
theorem rows022 : run test 326832 8 = true := by decide +kernel
/-- Rows 326840 to 326847. -/
theorem rows023 : run test 326840 8 = true := by decide +kernel
/-- Rows 326848 to 326855. -/
theorem rows024 : run test 326848 8 = true := by decide +kernel
/-- Rows 326856 to 326863. -/
theorem rows025 : run test 326856 8 = true := by decide +kernel
/-- Rows 326864 to 326871. -/
theorem rows026 : run test 326864 8 = true := by decide +kernel
/-- Rows 326872 to 326879. -/
theorem rows027 : run test 326872 8 = true := by decide +kernel
/-- Rows 326880 to 326887. -/
theorem rows028 : run test 326880 8 = true := by decide +kernel
/-- Rows 326888 to 326895. -/
theorem rows029 : run test 326888 8 = true := by decide +kernel
/-- Rows 326896 to 326903. -/
theorem rows030 : run test 326896 8 = true := by decide +kernel
/-- Rows 326904 to 326911. -/
theorem rows031 : run test 326904 8 = true := by decide +kernel
/-- Rows 326912 to 326919. -/
theorem rows032 : run test 326912 8 = true := by decide +kernel
/-- Rows 326920 to 326927. -/
theorem rows033 : run test 326920 8 = true := by decide +kernel
/-- Rows 326928 to 326935. -/
theorem rows034 : run test 326928 8 = true := by decide +kernel
/-- Rows 326936 to 326943. -/
theorem rows035 : run test 326936 8 = true := by decide +kernel
/-- Rows 326944 to 326951. -/
theorem rows036 : run test 326944 8 = true := by decide +kernel
/-- Rows 326952 to 326959. -/
theorem rows037 : run test 326952 8 = true := by decide +kernel
/-- Rows 326960 to 326967. -/
theorem rows038 : run test 326960 8 = true := by decide +kernel
/-- Rows 326968 to 326975. -/
theorem rows039 : run test 326968 8 = true := by decide +kernel
/-- Rows 326976 to 326983. -/
theorem rows040 : run test 326976 8 = true := by decide +kernel
/-- Rows 326984 to 326991. -/
theorem rows041 : run test 326984 8 = true := by decide +kernel
/-- Rows 326992 to 326999. -/
theorem rows042 : run test 326992 8 = true := by decide +kernel
/-- Rows 327000 to 327007. -/
theorem rows043 : run test 327000 8 = true := by decide +kernel
/-- Rows 327008 to 327015. -/
theorem rows044 : run test 327008 8 = true := by decide +kernel
/-- Rows 327016 to 327023. -/
theorem rows045 : run test 327016 8 = true := by decide +kernel
/-- Rows 327024 to 327031. -/
theorem rows046 : run test 327024 8 = true := by decide +kernel
/-- Rows 327032 to 327039. -/
theorem rows047 : run test 327032 8 = true := by decide +kernel
/-- Rows 327040 to 327047. -/
theorem rows048 : run test 327040 8 = true := by decide +kernel
/-- Rows 327048 to 327055. -/
theorem rows049 : run test 327048 8 = true := by decide +kernel
/-- Rows 327056 to 327063. -/
theorem rows050 : run test 327056 8 = true := by decide +kernel
/-- Rows 327064 to 327071. -/
theorem rows051 : run test 327064 8 = true := by decide +kernel
/-- Rows 327072 to 327079. -/
theorem rows052 : run test 327072 8 = true := by decide +kernel
/-- Rows 327080 to 327087. -/
theorem rows053 : run test 327080 8 = true := by decide +kernel
/-- Rows 327088 to 327095. -/
theorem rows054 : run test 327088 8 = true := by decide +kernel
/-- Rows 327096 to 327103. -/
theorem rows055 : run test 327096 8 = true := by decide +kernel
/-- Rows 327104 to 327111. -/
theorem rows056 : run test 327104 8 = true := by decide +kernel
/-- Rows 327112 to 327119. -/
theorem rows057 : run test 327112 8 = true := by decide +kernel
/-- Rows 327120 to 327127. -/
theorem rows058 : run test 327120 8 = true := by decide +kernel
/-- Rows 327128 to 327135. -/
theorem rows059 : run test 327128 8 = true := by decide +kernel
/-- Rows 327136 to 327143. -/
theorem rows060 : run test 327136 8 = true := by decide +kernel
/-- Rows 327144 to 327151. -/
theorem rows061 : run test 327144 8 = true := by decide +kernel
/-- Rows 327152 to 327159. -/
theorem rows062 : run test 327152 8 = true := by decide +kernel
/-- Rows 327160 to 327167. -/
theorem rows063 : run test 327160 8 = true := by decide +kernel
/-- Rows 327168 to 327175. -/
theorem rows064 : run test 327168 8 = true := by decide +kernel
/-- Rows 327176 to 327183. -/
theorem rows065 : run test 327176 8 = true := by decide +kernel
/-- Rows 327184 to 327191. -/
theorem rows066 : run test 327184 8 = true := by decide +kernel
/-- Rows 327192 to 327199. -/
theorem rows067 : run test 327192 8 = true := by decide +kernel
/-- Rows 327200 to 327207. -/
theorem rows068 : run test 327200 8 = true := by decide +kernel
/-- Rows 327208 to 327215. -/
theorem rows069 : run test 327208 8 = true := by decide +kernel
/-- Rows 327216 to 327223. -/
theorem rows070 : run test 327216 8 = true := by decide +kernel
/-- Rows 327224 to 327231. -/
theorem rows071 : run test 327224 8 = true := by decide +kernel
/-- Rows 327232 to 327239. -/
theorem rows072 : run test 327232 8 = true := by decide +kernel
/-- Rows 327240 to 327247. -/
theorem rows073 : run test 327240 8 = true := by decide +kernel
/-- Rows 327248 to 327255. -/
theorem rows074 : run test 327248 8 = true := by decide +kernel
/-- Rows 327256 to 327263. -/
theorem rows075 : run test 327256 8 = true := by decide +kernel
/-- Rows 327264 to 327271. -/
theorem rows076 : run test 327264 8 = true := by decide +kernel
/-- Rows 327272 to 327279. -/
theorem rows077 : run test 327272 8 = true := by decide +kernel
/-- Rows 327280 to 327287. -/
theorem rows078 : run test 327280 8 = true := by decide +kernel
/-- Rows 327288 to 327295. -/
theorem rows079 : run test 327288 8 = true := by decide +kernel
/-- Rows 327296 to 327303. -/
theorem rows080 : run test 327296 8 = true := by decide +kernel
/-- Rows 327304 to 327311. -/
theorem rows081 : run test 327304 8 = true := by decide +kernel
/-- Rows 327312 to 327319. -/
theorem rows082 : run test 327312 8 = true := by decide +kernel
/-- Rows 327320 to 327327. -/
theorem rows083 : run test 327320 8 = true := by decide +kernel
/-- Rows 327328 to 327335. -/
theorem rows084 : run test 327328 8 = true := by decide +kernel
/-- Rows 327336 to 327343. -/
theorem rows085 : run test 327336 8 = true := by decide +kernel
/-- Rows 327344 to 327351. -/
theorem rows086 : run test 327344 8 = true := by decide +kernel
/-- Rows 327352 to 327359. -/
theorem rows087 : run test 327352 8 = true := by decide +kernel
/-- Rows 327360 to 327367. -/
theorem rows088 : run test 327360 8 = true := by decide +kernel
/-- Rows 327368 to 327375. -/
theorem rows089 : run test 327368 8 = true := by decide +kernel
/-- Rows 327376 to 327383. -/
theorem rows090 : run test 327376 8 = true := by decide +kernel
/-- Rows 327384 to 327391. -/
theorem rows091 : run test 327384 8 = true := by decide +kernel
/-- Rows 327392 to 327399. -/
theorem rows092 : run test 327392 8 = true := by decide +kernel
/-- Rows 327400 to 327407. -/
theorem rows093 : run test 327400 8 = true := by decide +kernel
/-- Rows 327408 to 327415. -/
theorem rows094 : run test 327408 8 = true := by decide +kernel
/-- Rows 327416 to 327423. -/
theorem rows095 : run test 327416 8 = true := by decide +kernel
/-- Rows 327424 to 327431. -/
theorem rows096 : run test 327424 8 = true := by decide +kernel
/-- Rows 327432 to 327439. -/
theorem rows097 : run test 327432 8 = true := by decide +kernel
/-- Rows 327440 to 327447. -/
theorem rows098 : run test 327440 8 = true := by decide +kernel
/-- Rows 327448 to 327455. -/
theorem rows099 : run test 327448 8 = true := by decide +kernel
/-- Rows 327456 to 327463. -/
theorem rows100 : run test 327456 8 = true := by decide +kernel
/-- Rows 327464 to 327471. -/
theorem rows101 : run test 327464 8 = true := by decide +kernel
/-- Rows 327472 to 327479. -/
theorem rows102 : run test 327472 8 = true := by decide +kernel
/-- Rows 327480 to 327487. -/
theorem rows103 : run test 327480 8 = true := by decide +kernel
/-- Rows 327488 to 327495. -/
theorem rows104 : run test 327488 8 = true := by decide +kernel
/-- Rows 327496 to 327503. -/
theorem rows105 : run test 327496 8 = true := by decide +kernel
/-- Rows 327504 to 327511. -/
theorem rows106 : run test 327504 8 = true := by decide +kernel
/-- Rows 327512 to 327519. -/
theorem rows107 : run test 327512 8 = true := by decide +kernel
/-- Rows 327520 to 327527. -/
theorem rows108 : run test 327520 8 = true := by decide +kernel
/-- Rows 327528 to 327535. -/
theorem rows109 : run test 327528 8 = true := by decide +kernel
/-- Rows 327536 to 327543. -/
theorem rows110 : run test 327536 8 = true := by decide +kernel
/-- Rows 327544 to 327551. -/
theorem rows111 : run test 327544 8 = true := by decide +kernel
/-- Rows 327552 to 327559. -/
theorem rows112 : run test 327552 8 = true := by decide +kernel
/-- Rows 327560 to 327567. -/
theorem rows113 : run test 327560 8 = true := by decide +kernel
/-- Rows 327568 to 327575. -/
theorem rows114 : run test 327568 8 = true := by decide +kernel
/-- Rows 327576 to 327583. -/
theorem rows115 : run test 327576 8 = true := by decide +kernel
/-- Rows 327584 to 327591. -/
theorem rows116 : run test 327584 8 = true := by decide +kernel
/-- Rows 327592 to 327599. -/
theorem rows117 : run test 327592 8 = true := by decide +kernel
/-- Rows 327600 to 327607. -/
theorem rows118 : run test 327600 8 = true := by decide +kernel
/-- Rows 327608 to 327615. -/
theorem rows119 : run test 327608 8 = true := by decide +kernel
/-- Rows 327616 to 327623. -/
theorem rows120 : run test 327616 8 = true := by decide +kernel
/-- Rows 327624 to 327631. -/
theorem rows121 : run test 327624 8 = true := by decide +kernel
/-- Rows 327632 to 327639. -/
theorem rows122 : run test 327632 8 = true := by decide +kernel
/-- Rows 327640 to 327647. -/
theorem rows123 : run test 327640 8 = true := by decide +kernel
/-- Rows 327648 to 327655. -/
theorem rows124 : run test 327648 8 = true := by decide +kernel
/-- Rows 327656 to 327663. -/
theorem rows125 : run test 327656 8 = true := by decide +kernel
/-- Rows 327664 to 327671. -/
theorem rows126 : run test 327664 8 = true := by decide +kernel
/-- Rows 327672 to 327679. -/
theorem rows127 : run test 327672 8 = true := by decide +kernel

/-- Rows 326656 to 326783 pass. -/
theorem upto0016 : Upto test 326656 128 :=
  Upto.nil (p := test) (a := 326656) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 326656 to 326911 pass. -/
theorem upto0032 : Upto test 326656 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 326656 to 327039 pass. -/
theorem upto0048 : Upto test 326656 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 326656 to 327167 pass. -/
theorem upto0064 : Upto test 326656 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 326656 to 327295 pass. -/
theorem upto0080 : Upto test 326656 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 326656 to 327423 pass. -/
theorem upto0096 : Upto test 326656 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 326656 to 327551 pass. -/
theorem upto0112 : Upto test 326656 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 326656 to 327679 pass. -/
theorem rows : Upto test 326656 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part319
