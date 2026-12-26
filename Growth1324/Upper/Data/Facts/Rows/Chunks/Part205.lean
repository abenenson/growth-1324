import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part133
import Growth1324.Upper.Data.Rows.Outputs.Part134
import Growth1324.Upper.Data.Rows.Outputs.Part135
import Growth1324.Upper.Data.Rows.Outputs.Part136
import Growth1324.Upper.Data.Rows.Outputs.Part139

/-! Rows 209920 to 210943 of the row test, window 205 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part205` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part205
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[769,771,772,773,776,777,778,779,780,782,786,789,790,818,819,820,821,
    822,823],[205],[96,97,98,102,103],[10417,10418,10419,10420,10421,10422,10423,10424,10431,10432,10433,10434,10435,
    10436,10437,10444,10445,10446,10447,10448,10449,10450,10451,10474,10475,10476,10477,10478,10479,10480,10481,10482,
    10483,10484,10485,10486,10487,10488,10489,10490,10491,10492,10493,10494,10495,10496,10497,10498,10499,10500,10501,
    10502,10503,10504,10505,10506,10507,10508,10509,10510,10511,10512,10519,10520,10521,10522,10523,10524,10525,10526,
    10527,10528,10529,10530,10531,10532,10533,10534,10535,10536,10537,10538,10539,10540,10541,10542,10543,10544,10545,
    10546,10547,10548,10549,10550,10551,10557,10558,10559,10560,10561,10562,10563,10564,10565,10566,10567,10568,10569,
    10570,10571,10572,10592,10593,10594,10595,10596,10597,10612,10613,10614,10615,10616,10617,10618,10619,10620,10621,
    10622,10623,10624,10625,10626,10627,10628,10843,10845,10847,10852,10853,10854,10855,10856,10857,10858,10859,10860,
    10861,10862,10863,10864,10865,10866,10867,10868,10869,10870,10871,10872,10873,10874,10875,10876],[96,97,98,102,
    103],[738,740,741,742,743,744,745,746,747,748],[33,34],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 782 (.fork 776 (.fork 772 (.fork 771 (.fork 769 (.one 769 Edges.chunk00769) (.one 771
    Edges.chunk00771)) (.one 772 Edges.chunk00772)) (.fork 773 (.one 773 Edges.chunk00773) (.one 776
    Edges.chunk00776))) (.fork 779 (.fork 778 (.fork 777 (.one 777 Edges.chunk00777) (.one 778 Edges.chunk00778))
    (.one 779 Edges.chunk00779)) (.fork 780 (.one 780 Edges.chunk00780) (.one 782 Edges.chunk00782)))) (.fork 819
    (.fork 790 (.fork 789 (.fork 786 (.one 786 Edges.chunk00786) (.one 789 Edges.chunk00789)) (.one 790
    Edges.chunk00790)) (.fork 818 (.one 818 Edges.chunk00818) (.one 819 Edges.chunk00819))) (.fork 821 (.fork 820
    (.one 820 Edges.chunk00820) (.one 821 Edges.chunk00821)) (.fork 822 (.one 822 Edges.chunk00822) (.one 823
    Edges.chunk00823)))))
  gauge := ChunkTree.get (.one 205 Gauges.chunk00205)
  start := ChunkTree.get (.fork 98 (.fork 97 (.fork 96 (.one 96 OutputStarts.chunk00096) (.one 97
    OutputStarts.chunk00097)) (.one 98 OutputStarts.chunk00098)) (.fork 102 (.one 102 OutputStarts.chunk00102)
    (.one 103 OutputStarts.chunk00103)))
  out := ChunkTree.get (.fork 10537 (.fork 10491 (.fork 10449 (.fork 10433 (.fork 10422 (.fork 10419 (.fork 10418
    (.fork 10417 (.one 10417 Outputs.chunk10417) (.one 10418 Outputs.chunk10418)) (.one 10419 Outputs.chunk10419))
    (.fork 10421 (.fork 10420 (.one 10420 Outputs.chunk10420) (.one 10421 Outputs.chunk10421)) (.one 10422
    Outputs.chunk10422))) (.fork 10431 (.fork 10424 (.fork 10423 (.one 10423 Outputs.chunk10423) (.one 10424
    Outputs.chunk10424)) (.one 10431 Outputs.chunk10431)) (.fork 10432 (.one 10432 Outputs.chunk10432) (.one 10433
    Outputs.chunk10433)))) (.fork 10444 (.fork 10436 (.fork 10435 (.fork 10434 (.one 10434 Outputs.chunk10434)
    (.one 10435 Outputs.chunk10435)) (.one 10436 Outputs.chunk10436)) (.fork 10437 (.one 10437 Outputs.chunk10437)
    (.one 10444 Outputs.chunk10444))) (.fork 10447 (.fork 10446 (.fork 10445 (.one 10445 Outputs.chunk10445)
    (.one 10446 Outputs.chunk10446)) (.one 10447 Outputs.chunk10447)) (.fork 10448 (.one 10448 Outputs.chunk10448)
    (.one 10449 Outputs.chunk10449))))) (.fork 10481 (.fork 10476 (.fork 10474 (.fork 10451 (.fork 10450 (.one 10450
    Outputs.chunk10450) (.one 10451 Outputs.chunk10451)) (.one 10474 Outputs.chunk10474)) (.fork 10475 (.one 10475
    Outputs.chunk10475) (.one 10476 Outputs.chunk10476))) (.fork 10479 (.fork 10478 (.fork 10477 (.one 10477
    Outputs.chunk10477) (.one 10478 Outputs.chunk10478)) (.one 10479 Outputs.chunk10479)) (.fork 10480 (.one 10480
    Outputs.chunk10480) (.one 10481 Outputs.chunk10481)))) (.fork 10486 (.fork 10484 (.fork 10483 (.fork 10482
    (.one 10482 Outputs.chunk10482) (.one 10483 Outputs.chunk10483)) (.one 10484 Outputs.chunk10484)) (.fork 10485
    (.one 10485 Outputs.chunk10485) (.one 10486 Outputs.chunk10486))) (.fork 10489 (.fork 10488 (.fork 10487
    (.one 10487 Outputs.chunk10487) (.one 10488 Outputs.chunk10488)) (.one 10489 Outputs.chunk10489)) (.fork 10490
    (.one 10490 Outputs.chunk10490) (.one 10491 Outputs.chunk10491)))))) (.fork 10511 (.fork 10501 (.fork 10496
    (.fork 10494 (.fork 10493 (.fork 10492 (.one 10492 Outputs.chunk10492) (.one 10493 Outputs.chunk10493))
    (.one 10494 Outputs.chunk10494)) (.fork 10495 (.one 10495 Outputs.chunk10495) (.one 10496 Outputs.chunk10496)))
    (.fork 10499 (.fork 10498 (.fork 10497 (.one 10497 Outputs.chunk10497) (.one 10498 Outputs.chunk10498))
    (.one 10499 Outputs.chunk10499)) (.fork 10500 (.one 10500 Outputs.chunk10500) (.one 10501 Outputs.chunk10501))))
    (.fork 10506 (.fork 10504 (.fork 10503 (.fork 10502 (.one 10502 Outputs.chunk10502) (.one 10503
    Outputs.chunk10503)) (.one 10504 Outputs.chunk10504)) (.fork 10505 (.one 10505 Outputs.chunk10505) (.one 10506
    Outputs.chunk10506))) (.fork 10509 (.fork 10508 (.fork 10507 (.one 10507 Outputs.chunk10507) (.one 10508
    Outputs.chunk10508)) (.one 10509 Outputs.chunk10509)) (.fork 10510 (.one 10510 Outputs.chunk10510) (.one 10511
    Outputs.chunk10511))))) (.fork 10527 (.fork 10522 (.fork 10520 (.fork 10519 (.fork 10512 (.one 10512
    Outputs.chunk10512) (.one 10519 Outputs.chunk10519)) (.one 10520 Outputs.chunk10520)) (.fork 10521 (.one 10521
    Outputs.chunk10521) (.one 10522 Outputs.chunk10522))) (.fork 10525 (.fork 10524 (.fork 10523 (.one 10523
    Outputs.chunk10523) (.one 10524 Outputs.chunk10524)) (.one 10525 Outputs.chunk10525)) (.fork 10526 (.one 10526
    Outputs.chunk10526) (.one 10527 Outputs.chunk10527)))) (.fork 10532 (.fork 10530 (.fork 10529 (.fork 10528
    (.one 10528 Outputs.chunk10528) (.one 10529 Outputs.chunk10529)) (.one 10530 Outputs.chunk10530)) (.fork 10531
    (.one 10531 Outputs.chunk10531) (.one 10532 Outputs.chunk10532))) (.fork 10535 (.fork 10534 (.fork 10533
    (.one 10533 Outputs.chunk10533) (.one 10534 Outputs.chunk10534)) (.one 10535 Outputs.chunk10535)) (.fork 10536
    (.one 10536 Outputs.chunk10536) (.one 10537 Outputs.chunk10537))))))) (.fork 10616 (.fork 10563 (.fork 10548
    (.fork 10543 (.fork 10540 (.fork 10539 (.fork 10538 (.one 10538 Outputs.chunk10538) (.one 10539
    Outputs.chunk10539)) (.one 10540 Outputs.chunk10540)) (.fork 10542 (.fork 10541 (.one 10541 Outputs.chunk10541)
    (.one 10542 Outputs.chunk10542)) (.one 10543 Outputs.chunk10543))) (.fork 10546 (.fork 10545 (.fork 10544
    (.one 10544 Outputs.chunk10544) (.one 10545 Outputs.chunk10545)) (.one 10546 Outputs.chunk10546)) (.fork 10547
    (.one 10547 Outputs.chunk10547) (.one 10548 Outputs.chunk10548)))) (.fork 10558 (.fork 10551 (.fork 10550
    (.fork 10549 (.one 10549 Outputs.chunk10549) (.one 10550 Outputs.chunk10550)) (.one 10551 Outputs.chunk10551))
    (.fork 10557 (.one 10557 Outputs.chunk10557) (.one 10558 Outputs.chunk10558))) (.fork 10561 (.fork 10560
    (.fork 10559 (.one 10559 Outputs.chunk10559) (.one 10560 Outputs.chunk10560)) (.one 10561 Outputs.chunk10561))
    (.fork 10562 (.one 10562 Outputs.chunk10562) (.one 10563 Outputs.chunk10563))))) (.fork 10592 (.fork 10568
    (.fork 10566 (.fork 10565 (.fork 10564 (.one 10564 Outputs.chunk10564) (.one 10565 Outputs.chunk10565))
    (.one 10566 Outputs.chunk10566)) (.fork 10567 (.one 10567 Outputs.chunk10567) (.one 10568 Outputs.chunk10568)))
    (.fork 10571 (.fork 10570 (.fork 10569 (.one 10569 Outputs.chunk10569) (.one 10570 Outputs.chunk10570))
    (.one 10571 Outputs.chunk10571)) (.fork 10572 (.one 10572 Outputs.chunk10572) (.one 10592 Outputs.chunk10592))))
    (.fork 10597 (.fork 10595 (.fork 10594 (.fork 10593 (.one 10593 Outputs.chunk10593) (.one 10594
    Outputs.chunk10594)) (.one 10595 Outputs.chunk10595)) (.fork 10596 (.one 10596 Outputs.chunk10596) (.one 10597
    Outputs.chunk10597))) (.fork 10614 (.fork 10613 (.fork 10612 (.one 10612 Outputs.chunk10612) (.one 10613
    Outputs.chunk10613)) (.one 10614 Outputs.chunk10614)) (.fork 10615 (.one 10615 Outputs.chunk10615) (.one 10616
    Outputs.chunk10616)))))) (.fork 10856 (.fork 10626 (.fork 10621 (.fork 10619 (.fork 10618 (.fork 10617
    (.one 10617 Outputs.chunk10617) (.one 10618 Outputs.chunk10618)) (.one 10619 Outputs.chunk10619)) (.fork 10620
    (.one 10620 Outputs.chunk10620) (.one 10621 Outputs.chunk10621))) (.fork 10624 (.fork 10623 (.fork 10622
    (.one 10622 Outputs.chunk10622) (.one 10623 Outputs.chunk10623)) (.one 10624 Outputs.chunk10624)) (.fork 10625
    (.one 10625 Outputs.chunk10625) (.one 10626 Outputs.chunk10626)))) (.fork 10847 (.fork 10843 (.fork 10628
    (.fork 10627 (.one 10627 Outputs.chunk10627) (.one 10628 Outputs.chunk10628)) (.one 10843 Outputs.chunk10843))
    (.fork 10845 (.one 10845 Outputs.chunk10845) (.one 10847 Outputs.chunk10847))) (.fork 10854 (.fork 10853
    (.fork 10852 (.one 10852 Outputs.chunk10852) (.one 10853 Outputs.chunk10853)) (.one 10854 Outputs.chunk10854))
    (.fork 10855 (.one 10855 Outputs.chunk10855) (.one 10856 Outputs.chunk10856))))) (.fork 10866 (.fork 10861
    (.fork 10859 (.fork 10858 (.fork 10857 (.one 10857 Outputs.chunk10857) (.one 10858 Outputs.chunk10858))
    (.one 10859 Outputs.chunk10859)) (.fork 10860 (.one 10860 Outputs.chunk10860) (.one 10861 Outputs.chunk10861)))
    (.fork 10864 (.fork 10863 (.fork 10862 (.one 10862 Outputs.chunk10862) (.one 10863 Outputs.chunk10863))
    (.one 10864 Outputs.chunk10864)) (.fork 10865 (.one 10865 Outputs.chunk10865) (.one 10866 Outputs.chunk10866))))
    (.fork 10871 (.fork 10869 (.fork 10868 (.fork 10867 (.one 10867 Outputs.chunk10867) (.one 10868
    Outputs.chunk10868)) (.one 10869 Outputs.chunk10869)) (.fork 10870 (.one 10870 Outputs.chunk10870) (.one 10871
    Outputs.chunk10871))) (.fork 10874 (.fork 10873 (.fork 10872 (.one 10872 Outputs.chunk10872) (.one 10873
    Outputs.chunk10873)) (.one 10874 Outputs.chunk10874)) (.fork 10875 (.one 10875 Outputs.chunk10875) (.one 10876
    Outputs.chunk10876))))))))
  cstart := ChunkTree.get (.fork 98 (.fork 97 (.fork 96 (.one 96 CopyStarts.chunk00096) (.one 97
    CopyStarts.chunk00097)) (.one 98 CopyStarts.chunk00098)) (.fork 102 (.one 102 CopyStarts.chunk00102) (.one 103
    CopyStarts.chunk00103)))
  copy := ChunkTree.get (.fork 743 (.fork 741 (.fork 740 (.fork 738 (.one 738 Copies.chunk00738) (.one 740
    Copies.chunk00740)) (.one 741 Copies.chunk00741)) (.fork 742 (.one 742 Copies.chunk00742) (.one 743
    Copies.chunk00743))) (.fork 746 (.fork 745 (.fork 744 (.one 744 Copies.chunk00744) (.one 745 Copies.chunk00745))
    (.one 746 Copies.chunk00746)) (.fork 747 (.one 747 Copies.chunk00747) (.one 748 Copies.chunk00748))))
  label := ChunkTree.get (.fork 33 (.one 33 Labels.chunk00033) (.one 34 Labels.chunk00034))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 209920 to 209927. -/
theorem rows000 : run test 209920 8 = true := by decide +kernel
/-- Rows 209928 to 209935. -/
theorem rows001 : run test 209928 8 = true := by decide +kernel
/-- Rows 209936 to 209943. -/
theorem rows002 : run test 209936 8 = true := by decide +kernel
/-- Rows 209944 to 209951. -/
theorem rows003 : run test 209944 8 = true := by decide +kernel
/-- Rows 209952 to 209959. -/
theorem rows004 : run test 209952 8 = true := by decide +kernel
/-- Rows 209960 to 209967. -/
theorem rows005 : run test 209960 8 = true := by decide +kernel
/-- Rows 209968 to 209975. -/
theorem rows006 : run test 209968 8 = true := by decide +kernel
/-- Rows 209976 to 209983. -/
theorem rows007 : run test 209976 8 = true := by decide +kernel
/-- Rows 209984 to 209991. -/
theorem rows008 : run test 209984 8 = true := by decide +kernel
/-- Rows 209992 to 209999. -/
theorem rows009 : run test 209992 8 = true := by decide +kernel
/-- Rows 210000 to 210007. -/
theorem rows010 : run test 210000 8 = true := by decide +kernel
/-- Rows 210008 to 210015. -/
theorem rows011 : run test 210008 8 = true := by decide +kernel
/-- Rows 210016 to 210023. -/
theorem rows012 : run test 210016 8 = true := by decide +kernel
/-- Rows 210024 to 210031. -/
theorem rows013 : run test 210024 8 = true := by decide +kernel
/-- Rows 210032 to 210039. -/
theorem rows014 : run test 210032 8 = true := by decide +kernel
/-- Rows 210040 to 210047. -/
theorem rows015 : run test 210040 8 = true := by decide +kernel
/-- Rows 210048 to 210055. -/
theorem rows016 : run test 210048 8 = true := by decide +kernel
/-- Rows 210056 to 210063. -/
theorem rows017 : run test 210056 8 = true := by decide +kernel
/-- Rows 210064 to 210071. -/
theorem rows018 : run test 210064 8 = true := by decide +kernel
/-- Rows 210072 to 210079. -/
theorem rows019 : run test 210072 8 = true := by decide +kernel
/-- Rows 210080 to 210087. -/
theorem rows020 : run test 210080 8 = true := by decide +kernel
/-- Rows 210088 to 210095. -/
theorem rows021 : run test 210088 8 = true := by decide +kernel
/-- Rows 210096 to 210103. -/
theorem rows022 : run test 210096 8 = true := by decide +kernel
/-- Rows 210104 to 210111. -/
theorem rows023 : run test 210104 8 = true := by decide +kernel
/-- Rows 210112 to 210119. -/
theorem rows024 : run test 210112 8 = true := by decide +kernel
/-- Rows 210120 to 210127. -/
theorem rows025 : run test 210120 8 = true := by decide +kernel
/-- Rows 210128 to 210135. -/
theorem rows026 : run test 210128 8 = true := by decide +kernel
/-- Rows 210136 to 210143. -/
theorem rows027 : run test 210136 8 = true := by decide +kernel
/-- Rows 210144 to 210151. -/
theorem rows028 : run test 210144 8 = true := by decide +kernel
/-- Rows 210152 to 210159. -/
theorem rows029 : run test 210152 8 = true := by decide +kernel
/-- Rows 210160 to 210167. -/
theorem rows030 : run test 210160 8 = true := by decide +kernel
/-- Rows 210168 to 210175. -/
theorem rows031 : run test 210168 8 = true := by decide +kernel
/-- Rows 210176 to 210183. -/
theorem rows032 : run test 210176 8 = true := by decide +kernel
/-- Rows 210184 to 210191. -/
theorem rows033 : run test 210184 8 = true := by decide +kernel
/-- Rows 210192 to 210199. -/
theorem rows034 : run test 210192 8 = true := by decide +kernel
/-- Rows 210200 to 210207. -/
theorem rows035 : run test 210200 8 = true := by decide +kernel
/-- Rows 210208 to 210215. -/
theorem rows036 : run test 210208 8 = true := by decide +kernel
/-- Rows 210216 to 210223. -/
theorem rows037 : run test 210216 8 = true := by decide +kernel
/-- Rows 210224 to 210231. -/
theorem rows038 : run test 210224 8 = true := by decide +kernel
/-- Rows 210232 to 210239. -/
theorem rows039 : run test 210232 8 = true := by decide +kernel
/-- Rows 210240 to 210247. -/
theorem rows040 : run test 210240 8 = true := by decide +kernel
/-- Rows 210248 to 210255. -/
theorem rows041 : run test 210248 8 = true := by decide +kernel
/-- Rows 210256 to 210263. -/
theorem rows042 : run test 210256 8 = true := by decide +kernel
/-- Rows 210264 to 210271. -/
theorem rows043 : run test 210264 8 = true := by decide +kernel
/-- Rows 210272 to 210279. -/
theorem rows044 : run test 210272 8 = true := by decide +kernel
/-- Rows 210280 to 210287. -/
theorem rows045 : run test 210280 8 = true := by decide +kernel
/-- Rows 210288 to 210295. -/
theorem rows046 : run test 210288 8 = true := by decide +kernel
/-- Rows 210296 to 210303. -/
theorem rows047 : run test 210296 8 = true := by decide +kernel
/-- Rows 210304 to 210311. -/
theorem rows048 : run test 210304 8 = true := by decide +kernel
/-- Rows 210312 to 210319. -/
theorem rows049 : run test 210312 8 = true := by decide +kernel
/-- Rows 210320 to 210327. -/
theorem rows050 : run test 210320 8 = true := by decide +kernel
/-- Rows 210328 to 210335. -/
theorem rows051 : run test 210328 8 = true := by decide +kernel
/-- Rows 210336 to 210343. -/
theorem rows052 : run test 210336 8 = true := by decide +kernel
/-- Rows 210344 to 210351. -/
theorem rows053 : run test 210344 8 = true := by decide +kernel
/-- Rows 210352 to 210359. -/
theorem rows054 : run test 210352 8 = true := by decide +kernel
/-- Rows 210360 to 210367. -/
theorem rows055 : run test 210360 8 = true := by decide +kernel
/-- Rows 210368 to 210375. -/
theorem rows056 : run test 210368 8 = true := by decide +kernel
/-- Rows 210376 to 210383. -/
theorem rows057 : run test 210376 8 = true := by decide +kernel
/-- Rows 210384 to 210391. -/
theorem rows058 : run test 210384 8 = true := by decide +kernel
/-- Rows 210392 to 210399. -/
theorem rows059 : run test 210392 8 = true := by decide +kernel
/-- Rows 210400 to 210407. -/
theorem rows060 : run test 210400 8 = true := by decide +kernel
/-- Rows 210408 to 210415. -/
theorem rows061 : run test 210408 8 = true := by decide +kernel
/-- Rows 210416 to 210423. -/
theorem rows062 : run test 210416 8 = true := by decide +kernel
/-- Rows 210424 to 210431. -/
theorem rows063 : run test 210424 8 = true := by decide +kernel
/-- Rows 210432 to 210439. -/
theorem rows064 : run test 210432 8 = true := by decide +kernel
/-- Rows 210440 to 210447. -/
theorem rows065 : run test 210440 8 = true := by decide +kernel
/-- Rows 210448 to 210455. -/
theorem rows066 : run test 210448 8 = true := by decide +kernel
/-- Rows 210456 to 210463. -/
theorem rows067 : run test 210456 8 = true := by decide +kernel
/-- Rows 210464 to 210471. -/
theorem rows068 : run test 210464 8 = true := by decide +kernel
/-- Rows 210472 to 210479. -/
theorem rows069 : run test 210472 8 = true := by decide +kernel
/-- Rows 210480 to 210487. -/
theorem rows070 : run test 210480 8 = true := by decide +kernel
/-- Rows 210488 to 210495. -/
theorem rows071 : run test 210488 8 = true := by decide +kernel
/-- Rows 210496 to 210503. -/
theorem rows072 : run test 210496 8 = true := by decide +kernel
/-- Rows 210504 to 210511. -/
theorem rows073 : run test 210504 8 = true := by decide +kernel
/-- Rows 210512 to 210519. -/
theorem rows074 : run test 210512 8 = true := by decide +kernel
/-- Rows 210520 to 210527. -/
theorem rows075 : run test 210520 8 = true := by decide +kernel
/-- Rows 210528 to 210535. -/
theorem rows076 : run test 210528 8 = true := by decide +kernel
/-- Rows 210536 to 210543. -/
theorem rows077 : run test 210536 8 = true := by decide +kernel
/-- Rows 210544 to 210551. -/
theorem rows078 : run test 210544 8 = true := by decide +kernel
/-- Rows 210552 to 210559. -/
theorem rows079 : run test 210552 8 = true := by decide +kernel
/-- Rows 210560 to 210567. -/
theorem rows080 : run test 210560 8 = true := by decide +kernel
/-- Rows 210568 to 210575. -/
theorem rows081 : run test 210568 8 = true := by decide +kernel
/-- Rows 210576 to 210583. -/
theorem rows082 : run test 210576 8 = true := by decide +kernel
/-- Rows 210584 to 210591. -/
theorem rows083 : run test 210584 8 = true := by decide +kernel
/-- Rows 210592 to 210599. -/
theorem rows084 : run test 210592 8 = true := by decide +kernel
/-- Rows 210600 to 210607. -/
theorem rows085 : run test 210600 8 = true := by decide +kernel
/-- Rows 210608 to 210615. -/
theorem rows086 : run test 210608 8 = true := by decide +kernel
/-- Rows 210616 to 210623. -/
theorem rows087 : run test 210616 8 = true := by decide +kernel
/-- Rows 210624 to 210631. -/
theorem rows088 : run test 210624 8 = true := by decide +kernel
/-- Rows 210632 to 210639. -/
theorem rows089 : run test 210632 8 = true := by decide +kernel
/-- Rows 210640 to 210647. -/
theorem rows090 : run test 210640 8 = true := by decide +kernel
/-- Rows 210648 to 210655. -/
theorem rows091 : run test 210648 8 = true := by decide +kernel
/-- Rows 210656 to 210663. -/
theorem rows092 : run test 210656 8 = true := by decide +kernel
/-- Rows 210664 to 210671. -/
theorem rows093 : run test 210664 8 = true := by decide +kernel
/-- Rows 210672 to 210679. -/
theorem rows094 : run test 210672 8 = true := by decide +kernel
/-- Rows 210680 to 210687. -/
theorem rows095 : run test 210680 8 = true := by decide +kernel
/-- Rows 210688 to 210695. -/
theorem rows096 : run test 210688 8 = true := by decide +kernel
/-- Rows 210696 to 210703. -/
theorem rows097 : run test 210696 8 = true := by decide +kernel
/-- Rows 210704 to 210711. -/
theorem rows098 : run test 210704 8 = true := by decide +kernel
/-- Rows 210712 to 210719. -/
theorem rows099 : run test 210712 8 = true := by decide +kernel
/-- Rows 210720 to 210727. -/
theorem rows100 : run test 210720 8 = true := by decide +kernel
/-- Rows 210728 to 210735. -/
theorem rows101 : run test 210728 8 = true := by decide +kernel
/-- Rows 210736 to 210743. -/
theorem rows102 : run test 210736 8 = true := by decide +kernel
/-- Rows 210744 to 210751. -/
theorem rows103 : run test 210744 8 = true := by decide +kernel
/-- Rows 210752 to 210759. -/
theorem rows104 : run test 210752 8 = true := by decide +kernel
/-- Rows 210760 to 210767. -/
theorem rows105 : run test 210760 8 = true := by decide +kernel
/-- Rows 210768 to 210775. -/
theorem rows106 : run test 210768 8 = true := by decide +kernel
/-- Rows 210776 to 210783. -/
theorem rows107 : run test 210776 8 = true := by decide +kernel
/-- Rows 210784 to 210791. -/
theorem rows108 : run test 210784 8 = true := by decide +kernel
/-- Rows 210792 to 210799. -/
theorem rows109 : run test 210792 8 = true := by decide +kernel
/-- Rows 210800 to 210807. -/
theorem rows110 : run test 210800 8 = true := by decide +kernel
/-- Rows 210808 to 210815. -/
theorem rows111 : run test 210808 8 = true := by decide +kernel
/-- Rows 210816 to 210823. -/
theorem rows112 : run test 210816 8 = true := by decide +kernel
/-- Rows 210824 to 210831. -/
theorem rows113 : run test 210824 8 = true := by decide +kernel
/-- Rows 210832 to 210839. -/
theorem rows114 : run test 210832 8 = true := by decide +kernel
/-- Rows 210840 to 210847. -/
theorem rows115 : run test 210840 8 = true := by decide +kernel
/-- Rows 210848 to 210855. -/
theorem rows116 : run test 210848 8 = true := by decide +kernel
/-- Rows 210856 to 210863. -/
theorem rows117 : run test 210856 8 = true := by decide +kernel
/-- Rows 210864 to 210871. -/
theorem rows118 : run test 210864 8 = true := by decide +kernel
/-- Rows 210872 to 210879. -/
theorem rows119 : run test 210872 8 = true := by decide +kernel
/-- Rows 210880 to 210887. -/
theorem rows120 : run test 210880 8 = true := by decide +kernel
/-- Rows 210888 to 210895. -/
theorem rows121 : run test 210888 8 = true := by decide +kernel
/-- Rows 210896 to 210903. -/
theorem rows122 : run test 210896 8 = true := by decide +kernel
/-- Rows 210904 to 210911. -/
theorem rows123 : run test 210904 8 = true := by decide +kernel
/-- Rows 210912 to 210919. -/
theorem rows124 : run test 210912 8 = true := by decide +kernel
/-- Rows 210920 to 210927. -/
theorem rows125 : run test 210920 8 = true := by decide +kernel
/-- Rows 210928 to 210935. -/
theorem rows126 : run test 210928 8 = true := by decide +kernel
/-- Rows 210936 to 210943. -/
theorem rows127 : run test 210936 8 = true := by decide +kernel

/-- Rows 209920 to 210047 pass. -/
theorem upto0016 : Upto test 209920 128 :=
  Upto.nil (p := test) (a := 209920) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 209920 to 210175 pass. -/
theorem upto0032 : Upto test 209920 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 209920 to 210303 pass. -/
theorem upto0048 : Upto test 209920 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 209920 to 210431 pass. -/
theorem upto0064 : Upto test 209920 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 209920 to 210559 pass. -/
theorem upto0080 : Upto test 209920 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 209920 to 210687 pass. -/
theorem upto0096 : Upto test 209920 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 209920 to 210815 pass. -/
theorem upto0112 : Upto test 209920 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 209920 to 210943 pass. -/
theorem rows : Upto test 209920 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part205
