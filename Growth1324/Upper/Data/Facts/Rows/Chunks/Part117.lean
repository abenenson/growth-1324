import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part040
import Growth1324.Upper.Data.Rows.Outputs.Part069
import Growth1324.Upper.Data.Rows.Outputs.Part070
import Growth1324.Upper.Data.Rows.Outputs.Part083
import Growth1324.Upper.Data.Rows.Outputs.Part084
import Growth1324.Upper.Data.Rows.Outputs.Part085

/-! Rows 119808 to 120831 of the row test, window 117 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part117` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part117
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[293,294,295,402,403,464,465,466,467,468,469,470,471],[117],[36,50,58,
    59],[3128,3129,3134,3146,3147,3152,3158,3162,3163,3164,3165,3166,3167,3168,3169,3170,5449,5450,5454,5455,5458,
    5459,5464,5467,5468,5470,5471,5474,5477,5478,5479,5480,5481,5482,5483,5484,5485,6527,6528,6529,6530,6531,6533,
    6535,6536,6537,6538,6539,6540,6542,6543,6544,6545,6552,6553,6554,6555,6556,6557,6558,6559,6560,6561,6562,6563,
    6564,6565,6566,6567,6568,6569,6570,6571,6572,6573,6574,6575,6576,6577,6578,6579,6580,6581,6582,6583,6584,6585,
    6586,6587,6588,6589,6590,6591,6592,6593,6594,6595,6596,6597,6598,6599,6600,6601,6602,6603,6604,6605,6606,6607,
    6608,6609,6610,6611,6612,6613,6614,6615,6616,6617,6618,6619,6620,6621,6622,6623,6624,6625,6626,6627,6628,6629,
    6630,6631,6632,6633,6634,6635,6636,6637,6638,6639,6640,6641,6642,6643,6644,6645,6646,6647,6648,6649,6650,6651,
    6652,6653,6654,6655,6656,6657,6658,6659,6660,6661],[36,50,58,59],[251,254,255,262,263,265,266,267,269,270,449,451,
    453,455,456,457,458,459,460,529,530,532,533,534,535,536,537,538,539,540,542],[14,15],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 465 (.fork 402 (.fork 294 (.fork 293 (.one 293 Edges.chunk00293) (.one 294
    Edges.chunk00294)) (.fork 295 (.one 295 Edges.chunk00295) (.one 402 Edges.chunk00402))) (.fork 464 (.fork 403
    (.one 403 Edges.chunk00403) (.one 464 Edges.chunk00464)) (.one 465 Edges.chunk00465))) (.fork 468 (.fork 467
    (.fork 466 (.one 466 Edges.chunk00466) (.one 467 Edges.chunk00467)) (.one 468 Edges.chunk00468)) (.fork 470
    (.fork 469 (.one 469 Edges.chunk00469) (.one 470 Edges.chunk00470)) (.one 471 Edges.chunk00471))))
  gauge := ChunkTree.get (.one 117 Gauges.chunk00117)
  start := ChunkTree.get (.fork 50 (.fork 36 (.one 36 OutputStarts.chunk00036) (.one 50 OutputStarts.chunk00050))
    (.fork 58 (.one 58 OutputStarts.chunk00058) (.one 59 OutputStarts.chunk00059)))
  out := ChunkTree.get (.fork 6580 (.fork 6530 (.fork 5458 (.fork 3165 (.fork 3152 (.fork 3134 (.fork 3129
    (.fork 3128 (.one 3128 Outputs.chunk03128) (.one 3129 Outputs.chunk03129)) (.one 3134 Outputs.chunk03134))
    (.fork 3147 (.fork 3146 (.one 3146 Outputs.chunk03146) (.one 3147 Outputs.chunk03147)) (.one 3152
    Outputs.chunk03152))) (.fork 3163 (.fork 3162 (.fork 3158 (.one 3158 Outputs.chunk03158) (.one 3162
    Outputs.chunk03162)) (.one 3163 Outputs.chunk03163)) (.fork 3164 (.one 3164 Outputs.chunk03164) (.one 3165
    Outputs.chunk03165)))) (.fork 3170 (.fork 3168 (.fork 3167 (.fork 3166 (.one 3166 Outputs.chunk03166) (.one 3167
    Outputs.chunk03167)) (.one 3168 Outputs.chunk03168)) (.fork 3169 (.one 3169 Outputs.chunk03169) (.one 3170
    Outputs.chunk03170))) (.fork 5454 (.fork 5450 (.fork 5449 (.one 5449 Outputs.chunk05449) (.one 5450
    Outputs.chunk05450)) (.one 5454 Outputs.chunk05454)) (.fork 5455 (.one 5455 Outputs.chunk05455) (.one 5458
    Outputs.chunk05458))))) (.fork 5479 (.fork 5470 (.fork 5467 (.fork 5464 (.fork 5459 (.one 5459
    Outputs.chunk05459) (.one 5464 Outputs.chunk05464)) (.one 5467 Outputs.chunk05467)) (.fork 5468 (.one 5468
    Outputs.chunk05468) (.one 5470 Outputs.chunk05470))) (.fork 5477 (.fork 5474 (.fork 5471 (.one 5471
    Outputs.chunk05471) (.one 5474 Outputs.chunk05474)) (.one 5477 Outputs.chunk05477)) (.fork 5478 (.one 5478
    Outputs.chunk05478) (.one 5479 Outputs.chunk05479)))) (.fork 5484 (.fork 5482 (.fork 5481 (.fork 5480 (.one 5480
    Outputs.chunk05480) (.one 5481 Outputs.chunk05481)) (.one 5482 Outputs.chunk05482)) (.fork 5483 (.one 5483
    Outputs.chunk05483) (.one 5484 Outputs.chunk05484))) (.fork 6528 (.fork 6527 (.fork 5485 (.one 5485
    Outputs.chunk05485) (.one 6527 Outputs.chunk06527)) (.one 6528 Outputs.chunk06528)) (.fork 6529 (.one 6529
    Outputs.chunk06529) (.one 6530 Outputs.chunk06530)))))) (.fork 6560 (.fork 6544 (.fork 6538 (.fork 6535
    (.fork 6533 (.fork 6531 (.one 6531 Outputs.chunk06531) (.one 6533 Outputs.chunk06533)) (.one 6535
    Outputs.chunk06535)) (.fork 6537 (.fork 6536 (.one 6536 Outputs.chunk06536) (.one 6537 Outputs.chunk06537))
    (.one 6538 Outputs.chunk06538))) (.fork 6542 (.fork 6540 (.fork 6539 (.one 6539 Outputs.chunk06539) (.one 6540
    Outputs.chunk06540)) (.one 6542 Outputs.chunk06542)) (.fork 6543 (.one 6543 Outputs.chunk06543) (.one 6544
    Outputs.chunk06544)))) (.fork 6555 (.fork 6553 (.fork 6552 (.fork 6545 (.one 6545 Outputs.chunk06545) (.one 6552
    Outputs.chunk06552)) (.one 6553 Outputs.chunk06553)) (.fork 6554 (.one 6554 Outputs.chunk06554) (.one 6555
    Outputs.chunk06555))) (.fork 6558 (.fork 6557 (.fork 6556 (.one 6556 Outputs.chunk06556) (.one 6557
    Outputs.chunk06557)) (.one 6558 Outputs.chunk06558)) (.fork 6559 (.one 6559 Outputs.chunk06559) (.one 6560
    Outputs.chunk06560))))) (.fork 6570 (.fork 6565 (.fork 6563 (.fork 6562 (.fork 6561 (.one 6561
    Outputs.chunk06561) (.one 6562 Outputs.chunk06562)) (.one 6563 Outputs.chunk06563)) (.fork 6564 (.one 6564
    Outputs.chunk06564) (.one 6565 Outputs.chunk06565))) (.fork 6568 (.fork 6567 (.fork 6566 (.one 6566
    Outputs.chunk06566) (.one 6567 Outputs.chunk06567)) (.one 6568 Outputs.chunk06568)) (.fork 6569 (.one 6569
    Outputs.chunk06569) (.one 6570 Outputs.chunk06570)))) (.fork 6575 (.fork 6573 (.fork 6572 (.fork 6571 (.one 6571
    Outputs.chunk06571) (.one 6572 Outputs.chunk06572)) (.one 6573 Outputs.chunk06573)) (.fork 6574 (.one 6574
    Outputs.chunk06574) (.one 6575 Outputs.chunk06575))) (.fork 6578 (.fork 6577 (.fork 6576 (.one 6576
    Outputs.chunk06576) (.one 6577 Outputs.chunk06577)) (.one 6578 Outputs.chunk06578)) (.fork 6579 (.one 6579
    Outputs.chunk06579) (.one 6580 Outputs.chunk06580))))))) (.fork 6621 (.fork 6601 (.fork 6591 (.fork 6586
    (.fork 6583 (.fork 6582 (.fork 6581 (.one 6581 Outputs.chunk06581) (.one 6582 Outputs.chunk06582)) (.one 6583
    Outputs.chunk06583)) (.fork 6585 (.fork 6584 (.one 6584 Outputs.chunk06584) (.one 6585 Outputs.chunk06585))
    (.one 6586 Outputs.chunk06586))) (.fork 6589 (.fork 6588 (.fork 6587 (.one 6587 Outputs.chunk06587) (.one 6588
    Outputs.chunk06588)) (.one 6589 Outputs.chunk06589)) (.fork 6590 (.one 6590 Outputs.chunk06590) (.one 6591
    Outputs.chunk06591)))) (.fork 6596 (.fork 6594 (.fork 6593 (.fork 6592 (.one 6592 Outputs.chunk06592) (.one 6593
    Outputs.chunk06593)) (.one 6594 Outputs.chunk06594)) (.fork 6595 (.one 6595 Outputs.chunk06595) (.one 6596
    Outputs.chunk06596))) (.fork 6599 (.fork 6598 (.fork 6597 (.one 6597 Outputs.chunk06597) (.one 6598
    Outputs.chunk06598)) (.one 6599 Outputs.chunk06599)) (.fork 6600 (.one 6600 Outputs.chunk06600) (.one 6601
    Outputs.chunk06601))))) (.fork 6611 (.fork 6606 (.fork 6604 (.fork 6603 (.fork 6602 (.one 6602
    Outputs.chunk06602) (.one 6603 Outputs.chunk06603)) (.one 6604 Outputs.chunk06604)) (.fork 6605 (.one 6605
    Outputs.chunk06605) (.one 6606 Outputs.chunk06606))) (.fork 6609 (.fork 6608 (.fork 6607 (.one 6607
    Outputs.chunk06607) (.one 6608 Outputs.chunk06608)) (.one 6609 Outputs.chunk06609)) (.fork 6610 (.one 6610
    Outputs.chunk06610) (.one 6611 Outputs.chunk06611)))) (.fork 6616 (.fork 6614 (.fork 6613 (.fork 6612 (.one 6612
    Outputs.chunk06612) (.one 6613 Outputs.chunk06613)) (.one 6614 Outputs.chunk06614)) (.fork 6615 (.one 6615
    Outputs.chunk06615) (.one 6616 Outputs.chunk06616))) (.fork 6619 (.fork 6618 (.fork 6617 (.one 6617
    Outputs.chunk06617) (.one 6618 Outputs.chunk06618)) (.one 6619 Outputs.chunk06619)) (.fork 6620 (.one 6620
    Outputs.chunk06620) (.one 6621 Outputs.chunk06621)))))) (.fork 6641 (.fork 6631 (.fork 6626 (.fork 6624
    (.fork 6623 (.fork 6622 (.one 6622 Outputs.chunk06622) (.one 6623 Outputs.chunk06623)) (.one 6624
    Outputs.chunk06624)) (.fork 6625 (.one 6625 Outputs.chunk06625) (.one 6626 Outputs.chunk06626))) (.fork 6629
    (.fork 6628 (.fork 6627 (.one 6627 Outputs.chunk06627) (.one 6628 Outputs.chunk06628)) (.one 6629
    Outputs.chunk06629)) (.fork 6630 (.one 6630 Outputs.chunk06630) (.one 6631 Outputs.chunk06631)))) (.fork 6636
    (.fork 6634 (.fork 6633 (.fork 6632 (.one 6632 Outputs.chunk06632) (.one 6633 Outputs.chunk06633)) (.one 6634
    Outputs.chunk06634)) (.fork 6635 (.one 6635 Outputs.chunk06635) (.one 6636 Outputs.chunk06636))) (.fork 6639
    (.fork 6638 (.fork 6637 (.one 6637 Outputs.chunk06637) (.one 6638 Outputs.chunk06638)) (.one 6639
    Outputs.chunk06639)) (.fork 6640 (.one 6640 Outputs.chunk06640) (.one 6641 Outputs.chunk06641))))) (.fork 6651
    (.fork 6646 (.fork 6644 (.fork 6643 (.fork 6642 (.one 6642 Outputs.chunk06642) (.one 6643 Outputs.chunk06643))
    (.one 6644 Outputs.chunk06644)) (.fork 6645 (.one 6645 Outputs.chunk06645) (.one 6646 Outputs.chunk06646)))
    (.fork 6649 (.fork 6648 (.fork 6647 (.one 6647 Outputs.chunk06647) (.one 6648 Outputs.chunk06648)) (.one 6649
    Outputs.chunk06649)) (.fork 6650 (.one 6650 Outputs.chunk06650) (.one 6651 Outputs.chunk06651)))) (.fork 6656
    (.fork 6654 (.fork 6653 (.fork 6652 (.one 6652 Outputs.chunk06652) (.one 6653 Outputs.chunk06653)) (.one 6654
    Outputs.chunk06654)) (.fork 6655 (.one 6655 Outputs.chunk06655) (.one 6656 Outputs.chunk06656))) (.fork 6659
    (.fork 6658 (.fork 6657 (.one 6657 Outputs.chunk06657) (.one 6658 Outputs.chunk06658)) (.one 6659
    Outputs.chunk06659)) (.fork 6660 (.one 6660 Outputs.chunk06660) (.one 6661 Outputs.chunk06661))))))))
  cstart := ChunkTree.get (.fork 50 (.fork 36 (.one 36 CopyStarts.chunk00036) (.one 50 CopyStarts.chunk00050))
    (.fork 58 (.one 58 CopyStarts.chunk00058) (.one 59 CopyStarts.chunk00059)))
  copy := ChunkTree.get (.fork 457 (.fork 267 (.fork 262 (.fork 254 (.fork 251 (.one 251 Copies.chunk00251) (.one 254
    Copies.chunk00254)) (.fork 255 (.one 255 Copies.chunk00255) (.one 262 Copies.chunk00262))) (.fork 265 (.fork 263
    (.one 263 Copies.chunk00263) (.one 265 Copies.chunk00265)) (.fork 266 (.one 266 Copies.chunk00266) (.one 267
    Copies.chunk00267)))) (.fork 451 (.fork 270 (.fork 269 (.one 269 Copies.chunk00269) (.one 270 Copies.chunk00270))
    (.fork 449 (.one 449 Copies.chunk00449) (.one 451 Copies.chunk00451))) (.fork 455 (.fork 453 (.one 453
    Copies.chunk00453) (.one 455 Copies.chunk00455)) (.fork 456 (.one 456 Copies.chunk00456) (.one 457
    Copies.chunk00457))))) (.fork 534 (.fork 529 (.fork 459 (.fork 458 (.one 458 Copies.chunk00458) (.one 459
    Copies.chunk00459)) (.fork 460 (.one 460 Copies.chunk00460) (.one 529 Copies.chunk00529))) (.fork 532 (.fork 530
    (.one 530 Copies.chunk00530) (.one 532 Copies.chunk00532)) (.fork 533 (.one 533 Copies.chunk00533) (.one 534
    Copies.chunk00534)))) (.fork 538 (.fork 536 (.fork 535 (.one 535 Copies.chunk00535) (.one 536 Copies.chunk00536))
    (.fork 537 (.one 537 Copies.chunk00537) (.one 538 Copies.chunk00538))) (.fork 540 (.fork 539 (.one 539
    Copies.chunk00539) (.one 540 Copies.chunk00540)) (.one 542 Copies.chunk00542)))))
  label := ChunkTree.get (.fork 14 (.one 14 Labels.chunk00014) (.one 15 Labels.chunk00015))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 119808 to 119815. -/
theorem rows000 : run test 119808 8 = true := by decide +kernel
/-- Rows 119816 to 119823. -/
theorem rows001 : run test 119816 8 = true := by decide +kernel
/-- Rows 119824 to 119831. -/
theorem rows002 : run test 119824 8 = true := by decide +kernel
/-- Rows 119832 to 119839. -/
theorem rows003 : run test 119832 8 = true := by decide +kernel
/-- Rows 119840 to 119847. -/
theorem rows004 : run test 119840 8 = true := by decide +kernel
/-- Rows 119848 to 119855. -/
theorem rows005 : run test 119848 8 = true := by decide +kernel
/-- Rows 119856 to 119863. -/
theorem rows006 : run test 119856 8 = true := by decide +kernel
/-- Rows 119864 to 119871. -/
theorem rows007 : run test 119864 8 = true := by decide +kernel
/-- Rows 119872 to 119879. -/
theorem rows008 : run test 119872 8 = true := by decide +kernel
/-- Rows 119880 to 119887. -/
theorem rows009 : run test 119880 8 = true := by decide +kernel
/-- Rows 119888 to 119895. -/
theorem rows010 : run test 119888 8 = true := by decide +kernel
/-- Rows 119896 to 119903. -/
theorem rows011 : run test 119896 8 = true := by decide +kernel
/-- Rows 119904 to 119911. -/
theorem rows012 : run test 119904 8 = true := by decide +kernel
/-- Rows 119912 to 119919. -/
theorem rows013 : run test 119912 8 = true := by decide +kernel
/-- Rows 119920 to 119927. -/
theorem rows014 : run test 119920 8 = true := by decide +kernel
/-- Rows 119928 to 119935. -/
theorem rows015 : run test 119928 8 = true := by decide +kernel
/-- Rows 119936 to 119943. -/
theorem rows016 : run test 119936 8 = true := by decide +kernel
/-- Rows 119944 to 119951. -/
theorem rows017 : run test 119944 8 = true := by decide +kernel
/-- Rows 119952 to 119959. -/
theorem rows018 : run test 119952 8 = true := by decide +kernel
/-- Rows 119960 to 119967. -/
theorem rows019 : run test 119960 8 = true := by decide +kernel
/-- Rows 119968 to 119975. -/
theorem rows020 : run test 119968 8 = true := by decide +kernel
/-- Rows 119976 to 119983. -/
theorem rows021 : run test 119976 8 = true := by decide +kernel
/-- Rows 119984 to 119991. -/
theorem rows022 : run test 119984 8 = true := by decide +kernel
/-- Rows 119992 to 119999. -/
theorem rows023 : run test 119992 8 = true := by decide +kernel
/-- Rows 120000 to 120007. -/
theorem rows024 : run test 120000 8 = true := by decide +kernel
/-- Rows 120008 to 120015. -/
theorem rows025 : run test 120008 8 = true := by decide +kernel
/-- Rows 120016 to 120023. -/
theorem rows026 : run test 120016 8 = true := by decide +kernel
/-- Rows 120024 to 120031. -/
theorem rows027 : run test 120024 8 = true := by decide +kernel
/-- Rows 120032 to 120039. -/
theorem rows028 : run test 120032 8 = true := by decide +kernel
/-- Rows 120040 to 120047. -/
theorem rows029 : run test 120040 8 = true := by decide +kernel
/-- Rows 120048 to 120055. -/
theorem rows030 : run test 120048 8 = true := by decide +kernel
/-- Rows 120056 to 120063. -/
theorem rows031 : run test 120056 8 = true := by decide +kernel
/-- Rows 120064 to 120071. -/
theorem rows032 : run test 120064 8 = true := by decide +kernel
/-- Rows 120072 to 120079. -/
theorem rows033 : run test 120072 8 = true := by decide +kernel
/-- Rows 120080 to 120087. -/
theorem rows034 : run test 120080 8 = true := by decide +kernel
/-- Rows 120088 to 120095. -/
theorem rows035 : run test 120088 8 = true := by decide +kernel
/-- Rows 120096 to 120103. -/
theorem rows036 : run test 120096 8 = true := by decide +kernel
/-- Rows 120104 to 120111. -/
theorem rows037 : run test 120104 8 = true := by decide +kernel
/-- Rows 120112 to 120119. -/
theorem rows038 : run test 120112 8 = true := by decide +kernel
/-- Rows 120120 to 120127. -/
theorem rows039 : run test 120120 8 = true := by decide +kernel
/-- Rows 120128 to 120135. -/
theorem rows040 : run test 120128 8 = true := by decide +kernel
/-- Rows 120136 to 120143. -/
theorem rows041 : run test 120136 8 = true := by decide +kernel
/-- Rows 120144 to 120151. -/
theorem rows042 : run test 120144 8 = true := by decide +kernel
/-- Rows 120152 to 120159. -/
theorem rows043 : run test 120152 8 = true := by decide +kernel
/-- Rows 120160 to 120167. -/
theorem rows044 : run test 120160 8 = true := by decide +kernel
/-- Rows 120168 to 120175. -/
theorem rows045 : run test 120168 8 = true := by decide +kernel
/-- Rows 120176 to 120183. -/
theorem rows046 : run test 120176 8 = true := by decide +kernel
/-- Rows 120184 to 120191. -/
theorem rows047 : run test 120184 8 = true := by decide +kernel
/-- Rows 120192 to 120199. -/
theorem rows048 : run test 120192 8 = true := by decide +kernel
/-- Rows 120200 to 120207. -/
theorem rows049 : run test 120200 8 = true := by decide +kernel
/-- Rows 120208 to 120215. -/
theorem rows050 : run test 120208 8 = true := by decide +kernel
/-- Rows 120216 to 120223. -/
theorem rows051 : run test 120216 8 = true := by decide +kernel
/-- Rows 120224 to 120231. -/
theorem rows052 : run test 120224 8 = true := by decide +kernel
/-- Rows 120232 to 120239. -/
theorem rows053 : run test 120232 8 = true := by decide +kernel
/-- Rows 120240 to 120247. -/
theorem rows054 : run test 120240 8 = true := by decide +kernel
/-- Rows 120248 to 120255. -/
theorem rows055 : run test 120248 8 = true := by decide +kernel
/-- Rows 120256 to 120263. -/
theorem rows056 : run test 120256 8 = true := by decide +kernel
/-- Rows 120264 to 120271. -/
theorem rows057 : run test 120264 8 = true := by decide +kernel
/-- Rows 120272 to 120279. -/
theorem rows058 : run test 120272 8 = true := by decide +kernel
/-- Rows 120280 to 120287. -/
theorem rows059 : run test 120280 8 = true := by decide +kernel
/-- Rows 120288 to 120295. -/
theorem rows060 : run test 120288 8 = true := by decide +kernel
/-- Rows 120296 to 120303. -/
theorem rows061 : run test 120296 8 = true := by decide +kernel
/-- Rows 120304 to 120311. -/
theorem rows062 : run test 120304 8 = true := by decide +kernel
/-- Rows 120312 to 120319. -/
theorem rows063 : run test 120312 8 = true := by decide +kernel
/-- Rows 120320 to 120327. -/
theorem rows064 : run test 120320 8 = true := by decide +kernel
/-- Rows 120328 to 120335. -/
theorem rows065 : run test 120328 8 = true := by decide +kernel
/-- Rows 120336 to 120343. -/
theorem rows066 : run test 120336 8 = true := by decide +kernel
/-- Rows 120344 to 120351. -/
theorem rows067 : run test 120344 8 = true := by decide +kernel
/-- Rows 120352 to 120359. -/
theorem rows068 : run test 120352 8 = true := by decide +kernel
/-- Rows 120360 to 120367. -/
theorem rows069 : run test 120360 8 = true := by decide +kernel
/-- Rows 120368 to 120375. -/
theorem rows070 : run test 120368 8 = true := by decide +kernel
/-- Rows 120376 to 120383. -/
theorem rows071 : run test 120376 8 = true := by decide +kernel
/-- Rows 120384 to 120391. -/
theorem rows072 : run test 120384 8 = true := by decide +kernel
/-- Rows 120392 to 120399. -/
theorem rows073 : run test 120392 8 = true := by decide +kernel
/-- Rows 120400 to 120407. -/
theorem rows074 : run test 120400 8 = true := by decide +kernel
/-- Rows 120408 to 120415. -/
theorem rows075 : run test 120408 8 = true := by decide +kernel
/-- Rows 120416 to 120423. -/
theorem rows076 : run test 120416 8 = true := by decide +kernel
/-- Rows 120424 to 120431. -/
theorem rows077 : run test 120424 8 = true := by decide +kernel
/-- Rows 120432 to 120439. -/
theorem rows078 : run test 120432 8 = true := by decide +kernel
/-- Rows 120440 to 120447. -/
theorem rows079 : run test 120440 8 = true := by decide +kernel
/-- Rows 120448 to 120455. -/
theorem rows080 : run test 120448 8 = true := by decide +kernel
/-- Rows 120456 to 120463. -/
theorem rows081 : run test 120456 8 = true := by decide +kernel
/-- Rows 120464 to 120471. -/
theorem rows082 : run test 120464 8 = true := by decide +kernel
/-- Rows 120472 to 120479. -/
theorem rows083 : run test 120472 8 = true := by decide +kernel
/-- Rows 120480 to 120487. -/
theorem rows084 : run test 120480 8 = true := by decide +kernel
/-- Rows 120488 to 120495. -/
theorem rows085 : run test 120488 8 = true := by decide +kernel
/-- Rows 120496 to 120503. -/
theorem rows086 : run test 120496 8 = true := by decide +kernel
/-- Rows 120504 to 120511. -/
theorem rows087 : run test 120504 8 = true := by decide +kernel
/-- Rows 120512 to 120519. -/
theorem rows088 : run test 120512 8 = true := by decide +kernel
/-- Rows 120520 to 120527. -/
theorem rows089 : run test 120520 8 = true := by decide +kernel
/-- Rows 120528 to 120535. -/
theorem rows090 : run test 120528 8 = true := by decide +kernel
/-- Rows 120536 to 120543. -/
theorem rows091 : run test 120536 8 = true := by decide +kernel
/-- Rows 120544 to 120551. -/
theorem rows092 : run test 120544 8 = true := by decide +kernel
/-- Rows 120552 to 120559. -/
theorem rows093 : run test 120552 8 = true := by decide +kernel
/-- Rows 120560 to 120567. -/
theorem rows094 : run test 120560 8 = true := by decide +kernel
/-- Rows 120568 to 120575. -/
theorem rows095 : run test 120568 8 = true := by decide +kernel
/-- Rows 120576 to 120583. -/
theorem rows096 : run test 120576 8 = true := by decide +kernel
/-- Rows 120584 to 120591. -/
theorem rows097 : run test 120584 8 = true := by decide +kernel
/-- Rows 120592 to 120599. -/
theorem rows098 : run test 120592 8 = true := by decide +kernel
/-- Rows 120600 to 120607. -/
theorem rows099 : run test 120600 8 = true := by decide +kernel
/-- Rows 120608 to 120615. -/
theorem rows100 : run test 120608 8 = true := by decide +kernel
/-- Rows 120616 to 120623. -/
theorem rows101 : run test 120616 8 = true := by decide +kernel
/-- Rows 120624 to 120631. -/
theorem rows102 : run test 120624 8 = true := by decide +kernel
/-- Rows 120632 to 120639. -/
theorem rows103 : run test 120632 8 = true := by decide +kernel
/-- Rows 120640 to 120647. -/
theorem rows104 : run test 120640 8 = true := by decide +kernel
/-- Rows 120648 to 120655. -/
theorem rows105 : run test 120648 8 = true := by decide +kernel
/-- Rows 120656 to 120663. -/
theorem rows106 : run test 120656 8 = true := by decide +kernel
/-- Rows 120664 to 120671. -/
theorem rows107 : run test 120664 8 = true := by decide +kernel
/-- Rows 120672 to 120679. -/
theorem rows108 : run test 120672 8 = true := by decide +kernel
/-- Rows 120680 to 120687. -/
theorem rows109 : run test 120680 8 = true := by decide +kernel
/-- Rows 120688 to 120695. -/
theorem rows110 : run test 120688 8 = true := by decide +kernel
/-- Rows 120696 to 120703. -/
theorem rows111 : run test 120696 8 = true := by decide +kernel
/-- Rows 120704 to 120711. -/
theorem rows112 : run test 120704 8 = true := by decide +kernel
/-- Rows 120712 to 120719. -/
theorem rows113 : run test 120712 8 = true := by decide +kernel
/-- Rows 120720 to 120727. -/
theorem rows114 : run test 120720 8 = true := by decide +kernel
/-- Rows 120728 to 120735. -/
theorem rows115 : run test 120728 8 = true := by decide +kernel
/-- Rows 120736 to 120743. -/
theorem rows116 : run test 120736 8 = true := by decide +kernel
/-- Rows 120744 to 120751. -/
theorem rows117 : run test 120744 8 = true := by decide +kernel
/-- Rows 120752 to 120759. -/
theorem rows118 : run test 120752 8 = true := by decide +kernel
/-- Rows 120760 to 120767. -/
theorem rows119 : run test 120760 8 = true := by decide +kernel
/-- Rows 120768 to 120775. -/
theorem rows120 : run test 120768 8 = true := by decide +kernel
/-- Rows 120776 to 120783. -/
theorem rows121 : run test 120776 8 = true := by decide +kernel
/-- Rows 120784 to 120791. -/
theorem rows122 : run test 120784 8 = true := by decide +kernel
/-- Rows 120792 to 120799. -/
theorem rows123 : run test 120792 8 = true := by decide +kernel
/-- Rows 120800 to 120807. -/
theorem rows124 : run test 120800 8 = true := by decide +kernel
/-- Rows 120808 to 120815. -/
theorem rows125 : run test 120808 8 = true := by decide +kernel
/-- Rows 120816 to 120823. -/
theorem rows126 : run test 120816 8 = true := by decide +kernel
/-- Rows 120824 to 120831. -/
theorem rows127 : run test 120824 8 = true := by decide +kernel

/-- Rows 119808 to 119935 pass. -/
theorem upto0016 : Upto test 119808 128 :=
  Upto.nil (p := test) (a := 119808) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 119808 to 120063 pass. -/
theorem upto0032 : Upto test 119808 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 119808 to 120191 pass. -/
theorem upto0048 : Upto test 119808 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 119808 to 120319 pass. -/
theorem upto0064 : Upto test 119808 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 119808 to 120447 pass. -/
theorem upto0080 : Upto test 119808 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 119808 to 120575 pass. -/
theorem upto0096 : Upto test 119808 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 119808 to 120703 pass. -/
theorem upto0112 : Upto test 119808 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 119808 to 120831 pass. -/
theorem rows : Upto test 119808 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part117
