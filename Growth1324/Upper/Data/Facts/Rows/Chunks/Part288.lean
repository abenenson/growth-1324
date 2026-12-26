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
import Growth1324.Upper.Data.Rows.Outputs.Part121
import Growth1324.Upper.Data.Rows.Outputs.Part122
import Growth1324.Upper.Data.Rows.Outputs.Part123
import Growth1324.Upper.Data.Rows.Outputs.Part176
import Growth1324.Upper.Data.Rows.Outputs.Part177

/-! Rows 294912 to 295935 of the row test, window 288 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part288` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part288
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[695,697,698,699,700,701,702,704,705,706,1151,1152,1153,1154,1155],
    [288],[86,87,88,143,144],[9481,9482,9483,9484,9485,9486,9487,9488,9489,9490,9491,9492,9493,9494,9495,9501,9502,
    9503,9504,9505,9506,9507,9508,9509,9516,9517,9519,9520,9521,9522,9524,9525,9526,9527,9528,9529,9531,9532,9533,
    9534,9535,9536,9537,9538,9541,9542,9543,9544,9546,9548,9549,9550,9551,9552,9553,9554,9555,9556,9557,9558,9560,
    9561,9563,9564,9565,9566,9567,9568,9569,9570,9571,9572,9573,9574,9575,9578,9579,9580,9581,9582,9583,9584,9585,
    9586,9587,9588,9589,9590,9591,9592,9593,9594,9595,9596,9597,9598,9599,9600,9601,9602,9603,9610,9611,9612,9613,
    9614,9615,9616,9617,9618,9625,9626,9627,9628,9630,9631,13761,13762,13763,13764,13765,13766,13767,13768,13769,
    13770,13771,13772,13773,13774,13775,13776,13777,13778,13779,13780,13781,13782,13783,13784,13785,13786,13787,13788,
    13789,13790,13791,13792,13793,13794,13795,13796,13797,13798,13799,13800,13801,13802,13803,13804,13805,13806,
    13807],[87,88,143,144],[658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,949,950,951,952,953,954],[58,
    59],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 704 (.fork 699 (.fork 697 (.fork 695 (.one 695 Edges.chunk00695) (.one 697
    Edges.chunk00697)) (.fork 698 (.one 698 Edges.chunk00698) (.one 699 Edges.chunk00699))) (.fork 701 (.fork 700
    (.one 700 Edges.chunk00700) (.one 701 Edges.chunk00701)) (.fork 702 (.one 702 Edges.chunk00702) (.one 704
    Edges.chunk00704)))) (.fork 1152 (.fork 706 (.fork 705 (.one 705 Edges.chunk00705) (.one 706 Edges.chunk00706))
    (.fork 1151 (.one 1151 Edges.chunk01151) (.one 1152 Edges.chunk01152))) (.fork 1154 (.fork 1153 (.one 1153
    Edges.chunk01153) (.one 1154 Edges.chunk01154)) (.one 1155 Edges.chunk01155))))
  gauge := ChunkTree.get (.one 288 Gauges.chunk00288)
  start := ChunkTree.get (.fork 88 (.fork 87 (.fork 86 (.one 86 OutputStarts.chunk00086) (.one 87
    OutputStarts.chunk00087)) (.one 88 OutputStarts.chunk00088)) (.fork 143 (.one 143 OutputStarts.chunk00143)
    (.one 144 OutputStarts.chunk00144)))
  out := ChunkTree.get (.fork 9584 (.fork 9535 (.fork 9506 (.fork 9491 (.fork 9486 (.fork 9483 (.fork 9482
    (.fork 9481 (.one 9481 Outputs.chunk09481) (.one 9482 Outputs.chunk09482)) (.one 9483 Outputs.chunk09483))
    (.fork 9485 (.fork 9484 (.one 9484 Outputs.chunk09484) (.one 9485 Outputs.chunk09485)) (.one 9486
    Outputs.chunk09486))) (.fork 9489 (.fork 9488 (.fork 9487 (.one 9487 Outputs.chunk09487) (.one 9488
    Outputs.chunk09488)) (.one 9489 Outputs.chunk09489)) (.fork 9490 (.one 9490 Outputs.chunk09490) (.one 9491
    Outputs.chunk09491)))) (.fork 9501 (.fork 9494 (.fork 9493 (.fork 9492 (.one 9492 Outputs.chunk09492) (.one 9493
    Outputs.chunk09493)) (.one 9494 Outputs.chunk09494)) (.fork 9495 (.one 9495 Outputs.chunk09495) (.one 9501
    Outputs.chunk09501))) (.fork 9504 (.fork 9503 (.fork 9502 (.one 9502 Outputs.chunk09502) (.one 9503
    Outputs.chunk09503)) (.one 9504 Outputs.chunk09504)) (.fork 9505 (.one 9505 Outputs.chunk09505) (.one 9506
    Outputs.chunk09506))))) (.fork 9524 (.fork 9517 (.fork 9509 (.fork 9508 (.fork 9507 (.one 9507
    Outputs.chunk09507) (.one 9508 Outputs.chunk09508)) (.one 9509 Outputs.chunk09509)) (.fork 9516 (.one 9516
    Outputs.chunk09516) (.one 9517 Outputs.chunk09517))) (.fork 9521 (.fork 9520 (.fork 9519 (.one 9519
    Outputs.chunk09519) (.one 9520 Outputs.chunk09520)) (.one 9521 Outputs.chunk09521)) (.fork 9522 (.one 9522
    Outputs.chunk09522) (.one 9524 Outputs.chunk09524)))) (.fork 9529 (.fork 9527 (.fork 9526 (.fork 9525 (.one 9525
    Outputs.chunk09525) (.one 9526 Outputs.chunk09526)) (.one 9527 Outputs.chunk09527)) (.fork 9528 (.one 9528
    Outputs.chunk09528) (.one 9529 Outputs.chunk09529))) (.fork 9533 (.fork 9532 (.fork 9531 (.one 9531
    Outputs.chunk09531) (.one 9532 Outputs.chunk09532)) (.one 9533 Outputs.chunk09533)) (.fork 9534 (.one 9534
    Outputs.chunk09534) (.one 9535 Outputs.chunk09535)))))) (.fork 9561 (.fork 9550 (.fork 9543 (.fork 9538
    (.fork 9537 (.fork 9536 (.one 9536 Outputs.chunk09536) (.one 9537 Outputs.chunk09537)) (.one 9538
    Outputs.chunk09538)) (.fork 9542 (.fork 9541 (.one 9541 Outputs.chunk09541) (.one 9542 Outputs.chunk09542))
    (.one 9543 Outputs.chunk09543))) (.fork 9548 (.fork 9546 (.fork 9544 (.one 9544 Outputs.chunk09544) (.one 9546
    Outputs.chunk09546)) (.one 9548 Outputs.chunk09548)) (.fork 9549 (.one 9549 Outputs.chunk09549) (.one 9550
    Outputs.chunk09550)))) (.fork 9555 (.fork 9553 (.fork 9552 (.fork 9551 (.one 9551 Outputs.chunk09551) (.one 9552
    Outputs.chunk09552)) (.one 9553 Outputs.chunk09553)) (.fork 9554 (.one 9554 Outputs.chunk09554) (.one 9555
    Outputs.chunk09555))) (.fork 9558 (.fork 9557 (.fork 9556 (.one 9556 Outputs.chunk09556) (.one 9557
    Outputs.chunk09557)) (.one 9558 Outputs.chunk09558)) (.fork 9560 (.one 9560 Outputs.chunk09560) (.one 9561
    Outputs.chunk09561))))) (.fork 9572 (.fork 9567 (.fork 9565 (.fork 9564 (.fork 9563 (.one 9563
    Outputs.chunk09563) (.one 9564 Outputs.chunk09564)) (.one 9565 Outputs.chunk09565)) (.fork 9566 (.one 9566
    Outputs.chunk09566) (.one 9567 Outputs.chunk09567))) (.fork 9570 (.fork 9569 (.fork 9568 (.one 9568
    Outputs.chunk09568) (.one 9569 Outputs.chunk09569)) (.one 9570 Outputs.chunk09570)) (.fork 9571 (.one 9571
    Outputs.chunk09571) (.one 9572 Outputs.chunk09572)))) (.fork 9579 (.fork 9575 (.fork 9574 (.fork 9573 (.one 9573
    Outputs.chunk09573) (.one 9574 Outputs.chunk09574)) (.one 9575 Outputs.chunk09575)) (.fork 9578 (.one 9578
    Outputs.chunk09578) (.one 9579 Outputs.chunk09579))) (.fork 9582 (.fork 9581 (.fork 9580 (.one 9580
    Outputs.chunk09580) (.one 9581 Outputs.chunk09581)) (.one 9582 Outputs.chunk09582)) (.fork 9583 (.one 9583
    Outputs.chunk09583) (.one 9584 Outputs.chunk09584))))))) (.fork 13767 (.fork 9611 (.fork 9595 (.fork 9590
    (.fork 9587 (.fork 9586 (.fork 9585 (.one 9585 Outputs.chunk09585) (.one 9586 Outputs.chunk09586)) (.one 9587
    Outputs.chunk09587)) (.fork 9589 (.fork 9588 (.one 9588 Outputs.chunk09588) (.one 9589 Outputs.chunk09589))
    (.one 9590 Outputs.chunk09590))) (.fork 9593 (.fork 9592 (.fork 9591 (.one 9591 Outputs.chunk09591) (.one 9592
    Outputs.chunk09592)) (.one 9593 Outputs.chunk09593)) (.fork 9594 (.one 9594 Outputs.chunk09594) (.one 9595
    Outputs.chunk09595)))) (.fork 9600 (.fork 9598 (.fork 9597 (.fork 9596 (.one 9596 Outputs.chunk09596) (.one 9597
    Outputs.chunk09597)) (.one 9598 Outputs.chunk09598)) (.fork 9599 (.one 9599 Outputs.chunk09599) (.one 9600
    Outputs.chunk09600))) (.fork 9603 (.fork 9602 (.fork 9601 (.one 9601 Outputs.chunk09601) (.one 9602
    Outputs.chunk09602)) (.one 9603 Outputs.chunk09603)) (.fork 9610 (.one 9610 Outputs.chunk09610) (.one 9611
    Outputs.chunk09611))))) (.fork 9627 (.fork 9616 (.fork 9614 (.fork 9613 (.fork 9612 (.one 9612
    Outputs.chunk09612) (.one 9613 Outputs.chunk09613)) (.one 9614 Outputs.chunk09614)) (.fork 9615 (.one 9615
    Outputs.chunk09615) (.one 9616 Outputs.chunk09616))) (.fork 9625 (.fork 9618 (.fork 9617 (.one 9617
    Outputs.chunk09617) (.one 9618 Outputs.chunk09618)) (.one 9625 Outputs.chunk09625)) (.fork 9626 (.one 9626
    Outputs.chunk09626) (.one 9627 Outputs.chunk09627)))) (.fork 13762 (.fork 9631 (.fork 9630 (.fork 9628 (.one 9628
    Outputs.chunk09628) (.one 9630 Outputs.chunk09630)) (.one 9631 Outputs.chunk09631)) (.fork 13761 (.one 13761
    Outputs.chunk13761) (.one 13762 Outputs.chunk13762))) (.fork 13765 (.fork 13764 (.fork 13763 (.one 13763
    Outputs.chunk13763) (.one 13764 Outputs.chunk13764)) (.one 13765 Outputs.chunk13765)) (.fork 13766 (.one 13766
    Outputs.chunk13766) (.one 13767 Outputs.chunk13767)))))) (.fork 13787 (.fork 13777 (.fork 13772 (.fork 13770
    (.fork 13769 (.fork 13768 (.one 13768 Outputs.chunk13768) (.one 13769 Outputs.chunk13769)) (.one 13770
    Outputs.chunk13770)) (.fork 13771 (.one 13771 Outputs.chunk13771) (.one 13772 Outputs.chunk13772))) (.fork 13775
    (.fork 13774 (.fork 13773 (.one 13773 Outputs.chunk13773) (.one 13774 Outputs.chunk13774)) (.one 13775
    Outputs.chunk13775)) (.fork 13776 (.one 13776 Outputs.chunk13776) (.one 13777 Outputs.chunk13777)))) (.fork 13782
    (.fork 13780 (.fork 13779 (.fork 13778 (.one 13778 Outputs.chunk13778) (.one 13779 Outputs.chunk13779))
    (.one 13780 Outputs.chunk13780)) (.fork 13781 (.one 13781 Outputs.chunk13781) (.one 13782 Outputs.chunk13782)))
    (.fork 13785 (.fork 13784 (.fork 13783 (.one 13783 Outputs.chunk13783) (.one 13784 Outputs.chunk13784))
    (.one 13785 Outputs.chunk13785)) (.fork 13786 (.one 13786 Outputs.chunk13786) (.one 13787 Outputs.chunk13787)))))
    (.fork 13797 (.fork 13792 (.fork 13790 (.fork 13789 (.fork 13788 (.one 13788 Outputs.chunk13788) (.one 13789
    Outputs.chunk13789)) (.one 13790 Outputs.chunk13790)) (.fork 13791 (.one 13791 Outputs.chunk13791) (.one 13792
    Outputs.chunk13792))) (.fork 13795 (.fork 13794 (.fork 13793 (.one 13793 Outputs.chunk13793) (.one 13794
    Outputs.chunk13794)) (.one 13795 Outputs.chunk13795)) (.fork 13796 (.one 13796 Outputs.chunk13796) (.one 13797
    Outputs.chunk13797)))) (.fork 13802 (.fork 13800 (.fork 13799 (.fork 13798 (.one 13798 Outputs.chunk13798)
    (.one 13799 Outputs.chunk13799)) (.one 13800 Outputs.chunk13800)) (.fork 13801 (.one 13801 Outputs.chunk13801)
    (.one 13802 Outputs.chunk13802))) (.fork 13805 (.fork 13804 (.fork 13803 (.one 13803 Outputs.chunk13803)
    (.one 13804 Outputs.chunk13804)) (.one 13805 Outputs.chunk13805)) (.fork 13806 (.one 13806 Outputs.chunk13806)
    (.one 13807 Outputs.chunk13807))))))))
  cstart := ChunkTree.get (.fork 88 (.fork 87 (.one 87 CopyStarts.chunk00087) (.one 88 CopyStarts.chunk00088))
    (.fork 143 (.one 143 CopyStarts.chunk00143) (.one 144 CopyStarts.chunk00144)))
  copy := ChunkTree.get (.fork 668 (.fork 663 (.fork 660 (.fork 659 (.fork 658 (.one 658 Copies.chunk00658) (.one 659
    Copies.chunk00659)) (.one 660 Copies.chunk00660)) (.fork 662 (.fork 661 (.one 661 Copies.chunk00661) (.one 662
    Copies.chunk00662)) (.one 663 Copies.chunk00663))) (.fork 666 (.fork 665 (.fork 664 (.one 664 Copies.chunk00664)
    (.one 665 Copies.chunk00665)) (.one 666 Copies.chunk00666)) (.fork 667 (.one 667 Copies.chunk00667) (.one 668
    Copies.chunk00668)))) (.fork 949 (.fork 671 (.fork 670 (.fork 669 (.one 669 Copies.chunk00669) (.one 670
    Copies.chunk00670)) (.one 671 Copies.chunk00671)) (.fork 672 (.one 672 Copies.chunk00672) (.one 949
    Copies.chunk00949))) (.fork 952 (.fork 951 (.fork 950 (.one 950 Copies.chunk00950) (.one 951 Copies.chunk00951))
    (.one 952 Copies.chunk00952)) (.fork 953 (.one 953 Copies.chunk00953) (.one 954 Copies.chunk00954)))))
  label := ChunkTree.get (.fork 58 (.one 58 Labels.chunk00058) (.one 59 Labels.chunk00059))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 294912 to 294919. -/
theorem rows000 : run test 294912 8 = true := by decide +kernel
/-- Rows 294920 to 294927. -/
theorem rows001 : run test 294920 8 = true := by decide +kernel
/-- Rows 294928 to 294935. -/
theorem rows002 : run test 294928 8 = true := by decide +kernel
/-- Rows 294936 to 294943. -/
theorem rows003 : run test 294936 8 = true := by decide +kernel
/-- Rows 294944 to 294951. -/
theorem rows004 : run test 294944 8 = true := by decide +kernel
/-- Rows 294952 to 294959. -/
theorem rows005 : run test 294952 8 = true := by decide +kernel
/-- Rows 294960 to 294967. -/
theorem rows006 : run test 294960 8 = true := by decide +kernel
/-- Rows 294968 to 294975. -/
theorem rows007 : run test 294968 8 = true := by decide +kernel
/-- Rows 294976 to 294983. -/
theorem rows008 : run test 294976 8 = true := by decide +kernel
/-- Rows 294984 to 294991. -/
theorem rows009 : run test 294984 8 = true := by decide +kernel
/-- Rows 294992 to 294999. -/
theorem rows010 : run test 294992 8 = true := by decide +kernel
/-- Rows 295000 to 295007. -/
theorem rows011 : run test 295000 8 = true := by decide +kernel
/-- Rows 295008 to 295015. -/
theorem rows012 : run test 295008 8 = true := by decide +kernel
/-- Rows 295016 to 295023. -/
theorem rows013 : run test 295016 8 = true := by decide +kernel
/-- Rows 295024 to 295031. -/
theorem rows014 : run test 295024 8 = true := by decide +kernel
/-- Rows 295032 to 295039. -/
theorem rows015 : run test 295032 8 = true := by decide +kernel
/-- Rows 295040 to 295047. -/
theorem rows016 : run test 295040 8 = true := by decide +kernel
/-- Rows 295048 to 295055. -/
theorem rows017 : run test 295048 8 = true := by decide +kernel
/-- Rows 295056 to 295063. -/
theorem rows018 : run test 295056 8 = true := by decide +kernel
/-- Rows 295064 to 295071. -/
theorem rows019 : run test 295064 8 = true := by decide +kernel
/-- Rows 295072 to 295079. -/
theorem rows020 : run test 295072 8 = true := by decide +kernel
/-- Rows 295080 to 295087. -/
theorem rows021 : run test 295080 8 = true := by decide +kernel
/-- Rows 295088 to 295095. -/
theorem rows022 : run test 295088 8 = true := by decide +kernel
/-- Rows 295096 to 295103. -/
theorem rows023 : run test 295096 8 = true := by decide +kernel
/-- Rows 295104 to 295111. -/
theorem rows024 : run test 295104 8 = true := by decide +kernel
/-- Rows 295112 to 295119. -/
theorem rows025 : run test 295112 8 = true := by decide +kernel
/-- Rows 295120 to 295127. -/
theorem rows026 : run test 295120 8 = true := by decide +kernel
/-- Rows 295128 to 295135. -/
theorem rows027 : run test 295128 8 = true := by decide +kernel
/-- Rows 295136 to 295143. -/
theorem rows028 : run test 295136 8 = true := by decide +kernel
/-- Rows 295144 to 295151. -/
theorem rows029 : run test 295144 8 = true := by decide +kernel
/-- Rows 295152 to 295159. -/
theorem rows030 : run test 295152 8 = true := by decide +kernel
/-- Rows 295160 to 295167. -/
theorem rows031 : run test 295160 8 = true := by decide +kernel
/-- Rows 295168 to 295175. -/
theorem rows032 : run test 295168 8 = true := by decide +kernel
/-- Rows 295176 to 295183. -/
theorem rows033 : run test 295176 8 = true := by decide +kernel
/-- Rows 295184 to 295191. -/
theorem rows034 : run test 295184 8 = true := by decide +kernel
/-- Rows 295192 to 295199. -/
theorem rows035 : run test 295192 8 = true := by decide +kernel
/-- Rows 295200 to 295207. -/
theorem rows036 : run test 295200 8 = true := by decide +kernel
/-- Rows 295208 to 295215. -/
theorem rows037 : run test 295208 8 = true := by decide +kernel
/-- Rows 295216 to 295223. -/
theorem rows038 : run test 295216 8 = true := by decide +kernel
/-- Rows 295224 to 295231. -/
theorem rows039 : run test 295224 8 = true := by decide +kernel
/-- Rows 295232 to 295239. -/
theorem rows040 : run test 295232 8 = true := by decide +kernel
/-- Rows 295240 to 295247. -/
theorem rows041 : run test 295240 8 = true := by decide +kernel
/-- Rows 295248 to 295255. -/
theorem rows042 : run test 295248 8 = true := by decide +kernel
/-- Rows 295256 to 295263. -/
theorem rows043 : run test 295256 8 = true := by decide +kernel
/-- Rows 295264 to 295271. -/
theorem rows044 : run test 295264 8 = true := by decide +kernel
/-- Rows 295272 to 295279. -/
theorem rows045 : run test 295272 8 = true := by decide +kernel
/-- Rows 295280 to 295287. -/
theorem rows046 : run test 295280 8 = true := by decide +kernel
/-- Rows 295288 to 295295. -/
theorem rows047 : run test 295288 8 = true := by decide +kernel
/-- Rows 295296 to 295303. -/
theorem rows048 : run test 295296 8 = true := by decide +kernel
/-- Rows 295304 to 295311. -/
theorem rows049 : run test 295304 8 = true := by decide +kernel
/-- Rows 295312 to 295319. -/
theorem rows050 : run test 295312 8 = true := by decide +kernel
/-- Rows 295320 to 295327. -/
theorem rows051 : run test 295320 8 = true := by decide +kernel
/-- Rows 295328 to 295335. -/
theorem rows052 : run test 295328 8 = true := by decide +kernel
/-- Rows 295336 to 295343. -/
theorem rows053 : run test 295336 8 = true := by decide +kernel
/-- Rows 295344 to 295351. -/
theorem rows054 : run test 295344 8 = true := by decide +kernel
/-- Rows 295352 to 295359. -/
theorem rows055 : run test 295352 8 = true := by decide +kernel
/-- Rows 295360 to 295367. -/
theorem rows056 : run test 295360 8 = true := by decide +kernel
/-- Rows 295368 to 295375. -/
theorem rows057 : run test 295368 8 = true := by decide +kernel
/-- Rows 295376 to 295383. -/
theorem rows058 : run test 295376 8 = true := by decide +kernel
/-- Rows 295384 to 295391. -/
theorem rows059 : run test 295384 8 = true := by decide +kernel
/-- Rows 295392 to 295399. -/
theorem rows060 : run test 295392 8 = true := by decide +kernel
/-- Rows 295400 to 295407. -/
theorem rows061 : run test 295400 8 = true := by decide +kernel
/-- Rows 295408 to 295415. -/
theorem rows062 : run test 295408 8 = true := by decide +kernel
/-- Rows 295416 to 295423. -/
theorem rows063 : run test 295416 8 = true := by decide +kernel
/-- Rows 295424 to 295431. -/
theorem rows064 : run test 295424 8 = true := by decide +kernel
/-- Rows 295432 to 295439. -/
theorem rows065 : run test 295432 8 = true := by decide +kernel
/-- Rows 295440 to 295447. -/
theorem rows066 : run test 295440 8 = true := by decide +kernel
/-- Rows 295448 to 295455. -/
theorem rows067 : run test 295448 8 = true := by decide +kernel
/-- Rows 295456 to 295463. -/
theorem rows068 : run test 295456 8 = true := by decide +kernel
/-- Rows 295464 to 295471. -/
theorem rows069 : run test 295464 8 = true := by decide +kernel
/-- Rows 295472 to 295479. -/
theorem rows070 : run test 295472 8 = true := by decide +kernel
/-- Rows 295480 to 295487. -/
theorem rows071 : run test 295480 8 = true := by decide +kernel
/-- Rows 295488 to 295495. -/
theorem rows072 : run test 295488 8 = true := by decide +kernel
/-- Rows 295496 to 295503. -/
theorem rows073 : run test 295496 8 = true := by decide +kernel
/-- Rows 295504 to 295511. -/
theorem rows074 : run test 295504 8 = true := by decide +kernel
/-- Rows 295512 to 295519. -/
theorem rows075 : run test 295512 8 = true := by decide +kernel
/-- Rows 295520 to 295527. -/
theorem rows076 : run test 295520 8 = true := by decide +kernel
/-- Rows 295528 to 295535. -/
theorem rows077 : run test 295528 8 = true := by decide +kernel
/-- Rows 295536 to 295543. -/
theorem rows078 : run test 295536 8 = true := by decide +kernel
/-- Rows 295544 to 295551. -/
theorem rows079 : run test 295544 8 = true := by decide +kernel
/-- Rows 295552 to 295559. -/
theorem rows080 : run test 295552 8 = true := by decide +kernel
/-- Rows 295560 to 295567. -/
theorem rows081 : run test 295560 8 = true := by decide +kernel
/-- Rows 295568 to 295575. -/
theorem rows082 : run test 295568 8 = true := by decide +kernel
/-- Rows 295576 to 295583. -/
theorem rows083 : run test 295576 8 = true := by decide +kernel
/-- Rows 295584 to 295591. -/
theorem rows084 : run test 295584 8 = true := by decide +kernel
/-- Rows 295592 to 295599. -/
theorem rows085 : run test 295592 8 = true := by decide +kernel
/-- Rows 295600 to 295607. -/
theorem rows086 : run test 295600 8 = true := by decide +kernel
/-- Rows 295608 to 295615. -/
theorem rows087 : run test 295608 8 = true := by decide +kernel
/-- Rows 295616 to 295623. -/
theorem rows088 : run test 295616 8 = true := by decide +kernel
/-- Rows 295624 to 295631. -/
theorem rows089 : run test 295624 8 = true := by decide +kernel
/-- Rows 295632 to 295639. -/
theorem rows090 : run test 295632 8 = true := by decide +kernel
/-- Rows 295640 to 295647. -/
theorem rows091 : run test 295640 8 = true := by decide +kernel
/-- Rows 295648 to 295655. -/
theorem rows092 : run test 295648 8 = true := by decide +kernel
/-- Rows 295656 to 295663. -/
theorem rows093 : run test 295656 8 = true := by decide +kernel
/-- Rows 295664 to 295671. -/
theorem rows094 : run test 295664 8 = true := by decide +kernel
/-- Rows 295672 to 295679. -/
theorem rows095 : run test 295672 8 = true := by decide +kernel
/-- Rows 295680 to 295687. -/
theorem rows096 : run test 295680 8 = true := by decide +kernel
/-- Rows 295688 to 295695. -/
theorem rows097 : run test 295688 8 = true := by decide +kernel
/-- Rows 295696 to 295703. -/
theorem rows098 : run test 295696 8 = true := by decide +kernel
/-- Rows 295704 to 295711. -/
theorem rows099 : run test 295704 8 = true := by decide +kernel
/-- Rows 295712 to 295719. -/
theorem rows100 : run test 295712 8 = true := by decide +kernel
/-- Rows 295720 to 295727. -/
theorem rows101 : run test 295720 8 = true := by decide +kernel
/-- Rows 295728 to 295735. -/
theorem rows102 : run test 295728 8 = true := by decide +kernel
/-- Rows 295736 to 295743. -/
theorem rows103 : run test 295736 8 = true := by decide +kernel
/-- Rows 295744 to 295751. -/
theorem rows104 : run test 295744 8 = true := by decide +kernel
/-- Rows 295752 to 295759. -/
theorem rows105 : run test 295752 8 = true := by decide +kernel
/-- Rows 295760 to 295767. -/
theorem rows106 : run test 295760 8 = true := by decide +kernel
/-- Rows 295768 to 295775. -/
theorem rows107 : run test 295768 8 = true := by decide +kernel
/-- Rows 295776 to 295783. -/
theorem rows108 : run test 295776 8 = true := by decide +kernel
/-- Rows 295784 to 295791. -/
theorem rows109 : run test 295784 8 = true := by decide +kernel
/-- Rows 295792 to 295799. -/
theorem rows110 : run test 295792 8 = true := by decide +kernel
/-- Rows 295800 to 295807. -/
theorem rows111 : run test 295800 8 = true := by decide +kernel
/-- Rows 295808 to 295815. -/
theorem rows112 : run test 295808 8 = true := by decide +kernel
/-- Rows 295816 to 295823. -/
theorem rows113 : run test 295816 8 = true := by decide +kernel
/-- Rows 295824 to 295831. -/
theorem rows114 : run test 295824 8 = true := by decide +kernel
/-- Rows 295832 to 295839. -/
theorem rows115 : run test 295832 8 = true := by decide +kernel
/-- Rows 295840 to 295847. -/
theorem rows116 : run test 295840 8 = true := by decide +kernel
/-- Rows 295848 to 295855. -/
theorem rows117 : run test 295848 8 = true := by decide +kernel
/-- Rows 295856 to 295863. -/
theorem rows118 : run test 295856 8 = true := by decide +kernel
/-- Rows 295864 to 295871. -/
theorem rows119 : run test 295864 8 = true := by decide +kernel
/-- Rows 295872 to 295879. -/
theorem rows120 : run test 295872 8 = true := by decide +kernel
/-- Rows 295880 to 295887. -/
theorem rows121 : run test 295880 8 = true := by decide +kernel
/-- Rows 295888 to 295895. -/
theorem rows122 : run test 295888 8 = true := by decide +kernel
/-- Rows 295896 to 295903. -/
theorem rows123 : run test 295896 8 = true := by decide +kernel
/-- Rows 295904 to 295911. -/
theorem rows124 : run test 295904 8 = true := by decide +kernel
/-- Rows 295912 to 295919. -/
theorem rows125 : run test 295912 8 = true := by decide +kernel
/-- Rows 295920 to 295927. -/
theorem rows126 : run test 295920 8 = true := by decide +kernel
/-- Rows 295928 to 295935. -/
theorem rows127 : run test 295928 8 = true := by decide +kernel

/-- Rows 294912 to 295039 pass. -/
theorem upto0016 : Upto test 294912 128 :=
  Upto.nil (p := test) (a := 294912) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 294912 to 295167 pass. -/
theorem upto0032 : Upto test 294912 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 294912 to 295295 pass. -/
theorem upto0048 : Upto test 294912 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 294912 to 295423 pass. -/
theorem upto0064 : Upto test 294912 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 294912 to 295551 pass. -/
theorem upto0080 : Upto test 294912 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 294912 to 295679 pass. -/
theorem upto0096 : Upto test 294912 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 294912 to 295807 pass. -/
theorem upto0112 : Upto test 294912 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 294912 to 295935 pass. -/
theorem rows : Upto test 294912 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part288
