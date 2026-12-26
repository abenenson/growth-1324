import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Records.Part014
import Growth1324.Upper.Data.Copies.Records.Part015
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part015
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part102
import Growth1324.Upper.Data.Rows.Outputs.Part197
import Growth1324.Upper.Data.Rows.Outputs.Part198
import Growth1324.Upper.Data.Rows.Outputs.Part203

/-! Rows 377856 to 378879 of the row test, window 369 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part369` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part369
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[469,470,472,473,475,476,479,481,495,498,499,500,502,503,505,507,521,
    524,525,527,529,543,545,547,561,611,613,618,619,620,621,623,624,626,627,629,636,637,639,674,675,687,688,689,1398,
    1399,1400,1401,1402,1403,1476,1477,1478,1479],[369],[68,174,175,184,185],[8009,15432,15433,15434,15435,15436,
    15437,15438,15439,15440,15441,15442,15443,15444,15445,15446,15447,15448,15449,15450,15451,15452,15453,15456,15457,
    15458,15459,15460,15461,15462,15887,15888,15889,15890,15891,15892,15893,15894,15895,15896,15897,15898,15899,15900,
    15901,15902,15903,15904,15905,15906,15907,15908,15909,15910,15911],[58,59,60,61,62,63,65,66,67,68,70,76,77,78,79,
    84,85,86,174,184,185],[539,540,541,542,543,544,545,546,547,548,549,550,551,552,554,555,556,558,559,560,561,562,
    563,564,565,566,568,569,571,572,573,574,576,578,579,580,581,582,584,586,587,588,591,592,593,594,596,597,598,599,
    600,601,602,603,604,605,606,607,608,610,618,619,620,621,627,629,630,631,633,635,636,637,638,639,640,641,643,644,
    645,1120,1148,1149,1150,1151,1152],[68,69,70,71,72,73,74,75],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 613 (.fork 503 (.fork 479 (.fork 473 (.fork 470 (.fork 469 (.one 469 Edges.chunk00469)
    (.one 470 Edges.chunk00470)) (.fork 472 (.one 472 Edges.chunk00472) (.one 473 Edges.chunk00473))) (.fork 476
    (.fork 475 (.one 475 Edges.chunk00475) (.one 476 Edges.chunk00476)) (.one 479 Edges.chunk00479))) (.fork 499
    (.fork 495 (.fork 481 (.one 481 Edges.chunk00481) (.one 495 Edges.chunk00495)) (.fork 498 (.one 498
    Edges.chunk00498) (.one 499 Edges.chunk00499))) (.fork 502 (.fork 500 (.one 500 Edges.chunk00500) (.one 502
    Edges.chunk00502)) (.one 503 Edges.chunk00503)))) (.fork 529 (.fork 524 (.fork 507 (.fork 505 (.one 505
    Edges.chunk00505) (.one 507 Edges.chunk00507)) (.fork 521 (.one 521 Edges.chunk00521) (.one 524
    Edges.chunk00524))) (.fork 527 (.fork 525 (.one 525 Edges.chunk00525) (.one 527 Edges.chunk00527)) (.one 529
    Edges.chunk00529))) (.fork 547 (.fork 545 (.fork 543 (.one 543 Edges.chunk00543) (.one 545 Edges.chunk00545))
    (.one 547 Edges.chunk00547)) (.fork 611 (.fork 561 (.one 561 Edges.chunk00561) (.one 611 Edges.chunk00611))
    (.one 613 Edges.chunk00613))))) (.fork 675 (.fork 626 (.fork 621 (.fork 619 (.fork 618 (.one 618
    Edges.chunk00618) (.one 619 Edges.chunk00619)) (.fork 620 (.one 620 Edges.chunk00620) (.one 621
    Edges.chunk00621))) (.fork 624 (.fork 623 (.one 623 Edges.chunk00623) (.one 624 Edges.chunk00624)) (.one 626
    Edges.chunk00626))) (.fork 637 (.fork 629 (.fork 627 (.one 627 Edges.chunk00627) (.one 629 Edges.chunk00629))
    (.fork 636 (.one 636 Edges.chunk00636) (.one 637 Edges.chunk00637))) (.fork 674 (.fork 639 (.one 639
    Edges.chunk00639) (.one 674 Edges.chunk00674)) (.one 675 Edges.chunk00675)))) (.fork 1401 (.fork 1398 (.fork 688
    (.fork 687 (.one 687 Edges.chunk00687) (.one 688 Edges.chunk00688)) (.fork 689 (.one 689 Edges.chunk00689)
    (.one 1398 Edges.chunk01398))) (.fork 1400 (.fork 1399 (.one 1399 Edges.chunk01399) (.one 1400 Edges.chunk01400))
    (.one 1401 Edges.chunk01401))) (.fork 1476 (.fork 1403 (.fork 1402 (.one 1402 Edges.chunk01402) (.one 1403
    Edges.chunk01403)) (.one 1476 Edges.chunk01476)) (.fork 1478 (.fork 1477 (.one 1477 Edges.chunk01477) (.one 1478
    Edges.chunk01478)) (.one 1479 Edges.chunk01479))))))
  gauge := ChunkTree.get (.one 369 Gauges.chunk00369)
  start := ChunkTree.get (.fork 175 (.fork 174 (.fork 68 (.one 68 OutputStarts.chunk00068) (.one 174
    OutputStarts.chunk00174)) (.one 175 OutputStarts.chunk00175)) (.fork 184 (.one 184 OutputStarts.chunk00184)
    (.one 185 OutputStarts.chunk00185)))
  out := ChunkTree.get (.fork 15460 (.fork 15444 (.fork 15437 (.fork 15434 (.fork 15432 (.fork 8009 (.one 8009
    Outputs.chunk08009) (.one 15432 Outputs.chunk15432)) (.fork 15433 (.one 15433 Outputs.chunk15433) (.one 15434
    Outputs.chunk15434))) (.fork 15436 (.fork 15435 (.one 15435 Outputs.chunk15435) (.one 15436 Outputs.chunk15436))
    (.one 15437 Outputs.chunk15437))) (.fork 15441 (.fork 15439 (.fork 15438 (.one 15438 Outputs.chunk15438)
    (.one 15439 Outputs.chunk15439)) (.fork 15440 (.one 15440 Outputs.chunk15440) (.one 15441 Outputs.chunk15441)))
    (.fork 15443 (.fork 15442 (.one 15442 Outputs.chunk15442) (.one 15443 Outputs.chunk15443)) (.one 15444
    Outputs.chunk15444)))) (.fork 15451 (.fork 15448 (.fork 15446 (.fork 15445 (.one 15445 Outputs.chunk15445)
    (.one 15446 Outputs.chunk15446)) (.fork 15447 (.one 15447 Outputs.chunk15447) (.one 15448 Outputs.chunk15448)))
    (.fork 15450 (.fork 15449 (.one 15449 Outputs.chunk15449) (.one 15450 Outputs.chunk15450)) (.one 15451
    Outputs.chunk15451))) (.fork 15457 (.fork 15453 (.fork 15452 (.one 15452 Outputs.chunk15452) (.one 15453
    Outputs.chunk15453)) (.fork 15456 (.one 15456 Outputs.chunk15456) (.one 15457 Outputs.chunk15457))) (.fork 15459
    (.fork 15458 (.one 15458 Outputs.chunk15458) (.one 15459 Outputs.chunk15459)) (.one 15460 Outputs.chunk15460)))))
    (.fork 15898 (.fork 15891 (.fork 15888 (.fork 15462 (.fork 15461 (.one 15461 Outputs.chunk15461) (.one 15462
    Outputs.chunk15462)) (.fork 15887 (.one 15887 Outputs.chunk15887) (.one 15888 Outputs.chunk15888))) (.fork 15890
    (.fork 15889 (.one 15889 Outputs.chunk15889) (.one 15890 Outputs.chunk15890)) (.one 15891 Outputs.chunk15891)))
    (.fork 15895 (.fork 15893 (.fork 15892 (.one 15892 Outputs.chunk15892) (.one 15893 Outputs.chunk15893))
    (.fork 15894 (.one 15894 Outputs.chunk15894) (.one 15895 Outputs.chunk15895))) (.fork 15897 (.fork 15896
    (.one 15896 Outputs.chunk15896) (.one 15897 Outputs.chunk15897)) (.one 15898 Outputs.chunk15898)))) (.fork 15905
    (.fork 15902 (.fork 15900 (.fork 15899 (.one 15899 Outputs.chunk15899) (.one 15900 Outputs.chunk15900))
    (.fork 15901 (.one 15901 Outputs.chunk15901) (.one 15902 Outputs.chunk15902))) (.fork 15904 (.fork 15903
    (.one 15903 Outputs.chunk15903) (.one 15904 Outputs.chunk15904)) (.one 15905 Outputs.chunk15905))) (.fork 15908
    (.fork 15907 (.fork 15906 (.one 15906 Outputs.chunk15906) (.one 15907 Outputs.chunk15907)) (.one 15908
    Outputs.chunk15908)) (.fork 15910 (.fork 15909 (.one 15909 Outputs.chunk15909) (.one 15910 Outputs.chunk15910))
    (.one 15911 Outputs.chunk15911))))))
  cstart := ChunkTree.get (.fork 70 (.fork 63 (.fork 60 (.fork 59 (.fork 58 (.one 58 CopyStarts.chunk00058) (.one 59
    CopyStarts.chunk00059)) (.one 60 CopyStarts.chunk00060)) (.fork 62 (.fork 61 (.one 61 CopyStarts.chunk00061)
    (.one 62 CopyStarts.chunk00062)) (.one 63 CopyStarts.chunk00063))) (.fork 67 (.fork 66 (.fork 65 (.one 65
    CopyStarts.chunk00065) (.one 66 CopyStarts.chunk00066)) (.one 67 CopyStarts.chunk00067)) (.fork 68 (.one 68
    CopyStarts.chunk00068) (.one 70 CopyStarts.chunk00070)))) (.fork 84 (.fork 78 (.fork 77 (.fork 76 (.one 76
    CopyStarts.chunk00076) (.one 77 CopyStarts.chunk00077)) (.one 78 CopyStarts.chunk00078)) (.fork 79 (.one 79
    CopyStarts.chunk00079) (.one 84 CopyStarts.chunk00084))) (.fork 174 (.fork 86 (.fork 85 (.one 85
    CopyStarts.chunk00085) (.one 86 CopyStarts.chunk00086)) (.one 174 CopyStarts.chunk00174)) (.fork 184 (.one 184
    CopyStarts.chunk00184) (.one 185 CopyStarts.chunk00185)))))
  copy := ChunkTree.get (.fork 591 (.fork 562 (.fork 549 (.fork 544 (.fork 541 (.fork 540 (.fork 539 (.one 539
    Copies.chunk00539) (.one 540 Copies.chunk00540)) (.one 541 Copies.chunk00541)) (.fork 543 (.fork 542 (.one 542
    Copies.chunk00542) (.one 543 Copies.chunk00543)) (.one 544 Copies.chunk00544))) (.fork 547 (.fork 546 (.fork 545
    (.one 545 Copies.chunk00545) (.one 546 Copies.chunk00546)) (.one 547 Copies.chunk00547)) (.fork 548 (.one 548
    Copies.chunk00548) (.one 549 Copies.chunk00549)))) (.fork 556 (.fork 552 (.fork 551 (.fork 550 (.one 550
    Copies.chunk00550) (.one 551 Copies.chunk00551)) (.one 552 Copies.chunk00552)) (.fork 555 (.fork 554 (.one 554
    Copies.chunk00554) (.one 555 Copies.chunk00555)) (.one 556 Copies.chunk00556))) (.fork 560 (.fork 559 (.fork 558
    (.one 558 Copies.chunk00558) (.one 559 Copies.chunk00559)) (.one 560 Copies.chunk00560)) (.fork 561 (.one 561
    Copies.chunk00561) (.one 562 Copies.chunk00562))))) (.fork 576 (.fork 569 (.fork 565 (.fork 564 (.fork 563
    (.one 563 Copies.chunk00563) (.one 564 Copies.chunk00564)) (.one 565 Copies.chunk00565)) (.fork 568 (.fork 566
    (.one 566 Copies.chunk00566) (.one 568 Copies.chunk00568)) (.one 569 Copies.chunk00569))) (.fork 573 (.fork 572
    (.fork 571 (.one 571 Copies.chunk00571) (.one 572 Copies.chunk00572)) (.one 573 Copies.chunk00573)) (.fork 574
    (.one 574 Copies.chunk00574) (.one 576 Copies.chunk00576)))) (.fork 582 (.fork 580 (.fork 579 (.fork 578
    (.one 578 Copies.chunk00578) (.one 579 Copies.chunk00579)) (.one 580 Copies.chunk00580)) (.fork 581 (.one 581
    Copies.chunk00581) (.one 582 Copies.chunk00582))) (.fork 587 (.fork 586 (.fork 584 (.one 584 Copies.chunk00584)
    (.one 586 Copies.chunk00586)) (.one 587 Copies.chunk00587)) (.fork 588 (.one 588 Copies.chunk00588) (.one 591
    Copies.chunk00591)))))) (.fork 621 (.fork 603 (.fork 598 (.fork 594 (.fork 593 (.fork 592 (.one 592
    Copies.chunk00592) (.one 593 Copies.chunk00593)) (.one 594 Copies.chunk00594)) (.fork 597 (.fork 596 (.one 596
    Copies.chunk00596) (.one 597 Copies.chunk00597)) (.one 598 Copies.chunk00598))) (.fork 601 (.fork 600 (.fork 599
    (.one 599 Copies.chunk00599) (.one 600 Copies.chunk00600)) (.one 601 Copies.chunk00601)) (.fork 602 (.one 602
    Copies.chunk00602) (.one 603 Copies.chunk00603)))) (.fork 608 (.fork 606 (.fork 605 (.fork 604 (.one 604
    Copies.chunk00604) (.one 605 Copies.chunk00605)) (.one 606 Copies.chunk00606)) (.fork 607 (.one 607
    Copies.chunk00607) (.one 608 Copies.chunk00608))) (.fork 619 (.fork 618 (.fork 610 (.one 610 Copies.chunk00610)
    (.one 618 Copies.chunk00618)) (.one 619 Copies.chunk00619)) (.fork 620 (.one 620 Copies.chunk00620) (.one 621
    Copies.chunk00621))))) (.fork 640 (.fork 635 (.fork 630 (.fork 629 (.fork 627 (.one 627 Copies.chunk00627)
    (.one 629 Copies.chunk00629)) (.one 630 Copies.chunk00630)) (.fork 633 (.fork 631 (.one 631 Copies.chunk00631)
    (.one 633 Copies.chunk00633)) (.one 635 Copies.chunk00635))) (.fork 638 (.fork 637 (.fork 636 (.one 636
    Copies.chunk00636) (.one 637 Copies.chunk00637)) (.one 638 Copies.chunk00638)) (.fork 639 (.one 639
    Copies.chunk00639) (.one 640 Copies.chunk00640)))) (.fork 1120 (.fork 644 (.fork 643 (.fork 641 (.one 641
    Copies.chunk00641) (.one 643 Copies.chunk00643)) (.one 644 Copies.chunk00644)) (.fork 645 (.one 645
    Copies.chunk00645) (.one 1120 Copies.chunk01120))) (.fork 1150 (.fork 1149 (.fork 1148 (.one 1148
    Copies.chunk01148) (.one 1149 Copies.chunk01149)) (.one 1150 Copies.chunk01150)) (.fork 1151 (.one 1151
    Copies.chunk01151) (.one 1152 Copies.chunk01152)))))))
  label := ChunkTree.get (.fork 71 (.fork 69 (.fork 68 (.one 68 Labels.chunk00068) (.one 69 Labels.chunk00069))
    (.fork 70 (.one 70 Labels.chunk00070) (.one 71 Labels.chunk00071))) (.fork 73 (.fork 72 (.one 72
    Labels.chunk00072) (.one 73 Labels.chunk00073)) (.fork 74 (.one 74 Labels.chunk00074) (.one 75
    Labels.chunk00075))))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 377856 to 377863. -/
theorem rows000 : run test 377856 8 = true := by decide +kernel
/-- Rows 377864 to 377871. -/
theorem rows001 : run test 377864 8 = true := by decide +kernel
/-- Rows 377872 to 377879. -/
theorem rows002 : run test 377872 8 = true := by decide +kernel
/-- Rows 377880 to 377887. -/
theorem rows003 : run test 377880 8 = true := by decide +kernel
/-- Rows 377888 to 377895. -/
theorem rows004 : run test 377888 8 = true := by decide +kernel
/-- Rows 377896 to 377903. -/
theorem rows005 : run test 377896 8 = true := by decide +kernel
/-- Rows 377904 to 377911. -/
theorem rows006 : run test 377904 8 = true := by decide +kernel
/-- Rows 377912 to 377919. -/
theorem rows007 : run test 377912 8 = true := by decide +kernel
/-- Rows 377920 to 377927. -/
theorem rows008 : run test 377920 8 = true := by decide +kernel
/-- Rows 377928 to 377935. -/
theorem rows009 : run test 377928 8 = true := by decide +kernel
/-- Rows 377936 to 377943. -/
theorem rows010 : run test 377936 8 = true := by decide +kernel
/-- Rows 377944 to 377951. -/
theorem rows011 : run test 377944 8 = true := by decide +kernel
/-- Rows 377952 to 377959. -/
theorem rows012 : run test 377952 8 = true := by decide +kernel
/-- Rows 377960 to 377967. -/
theorem rows013 : run test 377960 8 = true := by decide +kernel
/-- Rows 377968 to 377975. -/
theorem rows014 : run test 377968 8 = true := by decide +kernel
/-- Rows 377976 to 377983. -/
theorem rows015 : run test 377976 8 = true := by decide +kernel
/-- Rows 377984 to 377991. -/
theorem rows016 : run test 377984 8 = true := by decide +kernel
/-- Rows 377992 to 377999. -/
theorem rows017 : run test 377992 8 = true := by decide +kernel
/-- Rows 378000 to 378007. -/
theorem rows018 : run test 378000 8 = true := by decide +kernel
/-- Rows 378008 to 378015. -/
theorem rows019 : run test 378008 8 = true := by decide +kernel
/-- Rows 378016 to 378023. -/
theorem rows020 : run test 378016 8 = true := by decide +kernel
/-- Rows 378024 to 378031. -/
theorem rows021 : run test 378024 8 = true := by decide +kernel
/-- Rows 378032 to 378039. -/
theorem rows022 : run test 378032 8 = true := by decide +kernel
/-- Rows 378040 to 378047. -/
theorem rows023 : run test 378040 8 = true := by decide +kernel
/-- Rows 378048 to 378055. -/
theorem rows024 : run test 378048 8 = true := by decide +kernel
/-- Rows 378056 to 378063. -/
theorem rows025 : run test 378056 8 = true := by decide +kernel
/-- Rows 378064 to 378071. -/
theorem rows026 : run test 378064 8 = true := by decide +kernel
/-- Rows 378072 to 378079. -/
theorem rows027 : run test 378072 8 = true := by decide +kernel
/-- Rows 378080 to 378087. -/
theorem rows028 : run test 378080 8 = true := by decide +kernel
/-- Rows 378088 to 378095. -/
theorem rows029 : run test 378088 8 = true := by decide +kernel
/-- Rows 378096 to 378103. -/
theorem rows030 : run test 378096 8 = true := by decide +kernel
/-- Rows 378104 to 378111. -/
theorem rows031 : run test 378104 8 = true := by decide +kernel
/-- Rows 378112 to 378119. -/
theorem rows032 : run test 378112 8 = true := by decide +kernel
/-- Rows 378120 to 378127. -/
theorem rows033 : run test 378120 8 = true := by decide +kernel
/-- Rows 378128 to 378135. -/
theorem rows034 : run test 378128 8 = true := by decide +kernel
/-- Rows 378136 to 378143. -/
theorem rows035 : run test 378136 8 = true := by decide +kernel
/-- Rows 378144 to 378151. -/
theorem rows036 : run test 378144 8 = true := by decide +kernel
/-- Rows 378152 to 378159. -/
theorem rows037 : run test 378152 8 = true := by decide +kernel
/-- Rows 378160 to 378167. -/
theorem rows038 : run test 378160 8 = true := by decide +kernel
/-- Rows 378168 to 378175. -/
theorem rows039 : run test 378168 8 = true := by decide +kernel
/-- Rows 378176 to 378183. -/
theorem rows040 : run test 378176 8 = true := by decide +kernel
/-- Rows 378184 to 378191. -/
theorem rows041 : run test 378184 8 = true := by decide +kernel
/-- Rows 378192 to 378199. -/
theorem rows042 : run test 378192 8 = true := by decide +kernel
/-- Rows 378200 to 378207. -/
theorem rows043 : run test 378200 8 = true := by decide +kernel
/-- Rows 378208 to 378215. -/
theorem rows044 : run test 378208 8 = true := by decide +kernel
/-- Rows 378216 to 378223. -/
theorem rows045 : run test 378216 8 = true := by decide +kernel
/-- Rows 378224 to 378231. -/
theorem rows046 : run test 378224 8 = true := by decide +kernel
/-- Rows 378232 to 378239. -/
theorem rows047 : run test 378232 8 = true := by decide +kernel
/-- Rows 378240 to 378247. -/
theorem rows048 : run test 378240 8 = true := by decide +kernel
/-- Rows 378248 to 378255. -/
theorem rows049 : run test 378248 8 = true := by decide +kernel
/-- Rows 378256 to 378263. -/
theorem rows050 : run test 378256 8 = true := by decide +kernel
/-- Rows 378264 to 378271. -/
theorem rows051 : run test 378264 8 = true := by decide +kernel
/-- Rows 378272 to 378279. -/
theorem rows052 : run test 378272 8 = true := by decide +kernel
/-- Rows 378280 to 378287. -/
theorem rows053 : run test 378280 8 = true := by decide +kernel
/-- Rows 378288 to 378295. -/
theorem rows054 : run test 378288 8 = true := by decide +kernel
/-- Rows 378296 to 378303. -/
theorem rows055 : run test 378296 8 = true := by decide +kernel
/-- Rows 378304 to 378311. -/
theorem rows056 : run test 378304 8 = true := by decide +kernel
/-- Rows 378312 to 378319. -/
theorem rows057 : run test 378312 8 = true := by decide +kernel
/-- Rows 378320 to 378327. -/
theorem rows058 : run test 378320 8 = true := by decide +kernel
/-- Rows 378328 to 378335. -/
theorem rows059 : run test 378328 8 = true := by decide +kernel
/-- Rows 378336 to 378343. -/
theorem rows060 : run test 378336 8 = true := by decide +kernel
/-- Rows 378344 to 378351. -/
theorem rows061 : run test 378344 8 = true := by decide +kernel
/-- Rows 378352 to 378359. -/
theorem rows062 : run test 378352 8 = true := by decide +kernel
/-- Rows 378360 to 378367. -/
theorem rows063 : run test 378360 8 = true := by decide +kernel
/-- Rows 378368 to 378375. -/
theorem rows064 : run test 378368 8 = true := by decide +kernel
/-- Rows 378376 to 378383. -/
theorem rows065 : run test 378376 8 = true := by decide +kernel
/-- Rows 378384 to 378391. -/
theorem rows066 : run test 378384 8 = true := by decide +kernel
/-- Rows 378392 to 378399. -/
theorem rows067 : run test 378392 8 = true := by decide +kernel
/-- Rows 378400 to 378407. -/
theorem rows068 : run test 378400 8 = true := by decide +kernel
/-- Rows 378408 to 378415. -/
theorem rows069 : run test 378408 8 = true := by decide +kernel
/-- Rows 378416 to 378423. -/
theorem rows070 : run test 378416 8 = true := by decide +kernel
/-- Rows 378424 to 378431. -/
theorem rows071 : run test 378424 8 = true := by decide +kernel
/-- Rows 378432 to 378439. -/
theorem rows072 : run test 378432 8 = true := by decide +kernel
/-- Rows 378440 to 378447. -/
theorem rows073 : run test 378440 8 = true := by decide +kernel
/-- Rows 378448 to 378455. -/
theorem rows074 : run test 378448 8 = true := by decide +kernel
/-- Rows 378456 to 378463. -/
theorem rows075 : run test 378456 8 = true := by decide +kernel
/-- Rows 378464 to 378471. -/
theorem rows076 : run test 378464 8 = true := by decide +kernel
/-- Rows 378472 to 378479. -/
theorem rows077 : run test 378472 8 = true := by decide +kernel
/-- Rows 378480 to 378487. -/
theorem rows078 : run test 378480 8 = true := by decide +kernel
/-- Rows 378488 to 378495. -/
theorem rows079 : run test 378488 8 = true := by decide +kernel
/-- Rows 378496 to 378503. -/
theorem rows080 : run test 378496 8 = true := by decide +kernel
/-- Rows 378504 to 378511. -/
theorem rows081 : run test 378504 8 = true := by decide +kernel
/-- Rows 378512 to 378519. -/
theorem rows082 : run test 378512 8 = true := by decide +kernel
/-- Rows 378520 to 378527. -/
theorem rows083 : run test 378520 8 = true := by decide +kernel
/-- Rows 378528 to 378535. -/
theorem rows084 : run test 378528 8 = true := by decide +kernel
/-- Rows 378536 to 378543. -/
theorem rows085 : run test 378536 8 = true := by decide +kernel
/-- Rows 378544 to 378551. -/
theorem rows086 : run test 378544 8 = true := by decide +kernel
/-- Rows 378552 to 378559. -/
theorem rows087 : run test 378552 8 = true := by decide +kernel
/-- Rows 378560 to 378567. -/
theorem rows088 : run test 378560 8 = true := by decide +kernel
/-- Rows 378568 to 378575. -/
theorem rows089 : run test 378568 8 = true := by decide +kernel
/-- Rows 378576 to 378583. -/
theorem rows090 : run test 378576 8 = true := by decide +kernel
/-- Rows 378584 to 378591. -/
theorem rows091 : run test 378584 8 = true := by decide +kernel
/-- Rows 378592 to 378599. -/
theorem rows092 : run test 378592 8 = true := by decide +kernel
/-- Rows 378600 to 378607. -/
theorem rows093 : run test 378600 8 = true := by decide +kernel
/-- Rows 378608 to 378615. -/
theorem rows094 : run test 378608 8 = true := by decide +kernel
/-- Rows 378616 to 378623. -/
theorem rows095 : run test 378616 8 = true := by decide +kernel
/-- Rows 378624 to 378631. -/
theorem rows096 : run test 378624 8 = true := by decide +kernel
/-- Rows 378632 to 378639. -/
theorem rows097 : run test 378632 8 = true := by decide +kernel
/-- Rows 378640 to 378647. -/
theorem rows098 : run test 378640 8 = true := by decide +kernel
/-- Rows 378648 to 378655. -/
theorem rows099 : run test 378648 8 = true := by decide +kernel
/-- Rows 378656 to 378663. -/
theorem rows100 : run test 378656 8 = true := by decide +kernel
/-- Rows 378664 to 378671. -/
theorem rows101 : run test 378664 8 = true := by decide +kernel
/-- Rows 378672 to 378679. -/
theorem rows102 : run test 378672 8 = true := by decide +kernel
/-- Rows 378680 to 378687. -/
theorem rows103 : run test 378680 8 = true := by decide +kernel
/-- Rows 378688 to 378695. -/
theorem rows104 : run test 378688 8 = true := by decide +kernel
/-- Rows 378696 to 378703. -/
theorem rows105 : run test 378696 8 = true := by decide +kernel
/-- Rows 378704 to 378711. -/
theorem rows106 : run test 378704 8 = true := by decide +kernel
/-- Rows 378712 to 378719. -/
theorem rows107 : run test 378712 8 = true := by decide +kernel
/-- Rows 378720 to 378727. -/
theorem rows108 : run test 378720 8 = true := by decide +kernel
/-- Rows 378728 to 378735. -/
theorem rows109 : run test 378728 8 = true := by decide +kernel
/-- Rows 378736 to 378743. -/
theorem rows110 : run test 378736 8 = true := by decide +kernel
/-- Rows 378744 to 378751. -/
theorem rows111 : run test 378744 8 = true := by decide +kernel
/-- Rows 378752 to 378759. -/
theorem rows112 : run test 378752 8 = true := by decide +kernel
/-- Rows 378760 to 378767. -/
theorem rows113 : run test 378760 8 = true := by decide +kernel
/-- Rows 378768 to 378775. -/
theorem rows114 : run test 378768 8 = true := by decide +kernel
/-- Rows 378776 to 378783. -/
theorem rows115 : run test 378776 8 = true := by decide +kernel
/-- Rows 378784 to 378791. -/
theorem rows116 : run test 378784 8 = true := by decide +kernel
/-- Rows 378792 to 378799. -/
theorem rows117 : run test 378792 8 = true := by decide +kernel
/-- Rows 378800 to 378807. -/
theorem rows118 : run test 378800 8 = true := by decide +kernel
/-- Rows 378808 to 378815. -/
theorem rows119 : run test 378808 8 = true := by decide +kernel
/-- Rows 378816 to 378823. -/
theorem rows120 : run test 378816 8 = true := by decide +kernel
/-- Rows 378824 to 378831. -/
theorem rows121 : run test 378824 8 = true := by decide +kernel
/-- Rows 378832 to 378839. -/
theorem rows122 : run test 378832 8 = true := by decide +kernel
/-- Rows 378840 to 378847. -/
theorem rows123 : run test 378840 8 = true := by decide +kernel
/-- Rows 378848 to 378855. -/
theorem rows124 : run test 378848 8 = true := by decide +kernel
/-- Rows 378856 to 378863. -/
theorem rows125 : run test 378856 8 = true := by decide +kernel
/-- Rows 378864 to 378871. -/
theorem rows126 : run test 378864 8 = true := by decide +kernel
/-- Rows 378872 to 378879. -/
theorem rows127 : run test 378872 8 = true := by decide +kernel

/-- Rows 377856 to 377983 pass. -/
theorem upto0016 : Upto test 377856 128 :=
  Upto.nil (p := test) (a := 377856) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 377856 to 378111 pass. -/
theorem upto0032 : Upto test 377856 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 377856 to 378239 pass. -/
theorem upto0048 : Upto test 377856 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 377856 to 378367 pass. -/
theorem upto0064 : Upto test 377856 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 377856 to 378495 pass. -/
theorem upto0080 : Upto test 377856 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 377856 to 378623 pass. -/
theorem upto0096 : Upto test 377856 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 377856 to 378751 pass. -/
theorem upto0112 : Upto test 377856 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 377856 to 378879 pass. -/
theorem rows : Upto test 377856 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part369
