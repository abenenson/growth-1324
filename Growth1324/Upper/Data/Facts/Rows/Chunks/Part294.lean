import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part133
import Growth1324.Upper.Data.Rows.Outputs.Part134
import Growth1324.Upper.Data.Rows.Outputs.Part135
import Growth1324.Upper.Data.Rows.Outputs.Part136
import Growth1324.Upper.Data.Rows.Outputs.Part177
import Growth1324.Upper.Data.Rows.Outputs.Part178
import Growth1324.Upper.Data.Rows.Outputs.Part179

/-! Rows 301056 to 302079 of the row test, window 294 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part294` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part294
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[769,771,772,773,776,777,778,779,780,782,786,789,790,1164,1165,1166,
    1167,1174,1175,1176,1177,1178,1179],[294],[96,97,98,145,146,147],[10417,10418,10419,10420,10421,10422,10423,10424,
    10431,10432,10433,10434,10435,10436,10437,10444,10445,10446,10447,10448,10449,10450,10451,10474,10475,10476,10477,
    10478,10479,10480,10481,10482,10483,10484,10485,10486,10487,10488,10489,10490,10491,10492,10493,10494,10495,10496,
    10497,10498,10499,10500,10501,10502,10503,10504,10505,10506,10507,10508,10509,10510,10511,10512,10519,10520,10521,
    10522,10523,10524,10525,10526,10527,10528,10529,10530,10531,10532,10533,10534,10535,10536,10537,10538,10539,10540,
    10541,10542,10543,10544,10545,10546,10547,10548,10549,10550,10551,10557,10558,10559,10560,10561,10562,10563,10564,
    10565,10566,10567,10568,10569,10570,10571,10572,10592,10593,10594,10595,10596,10597,10612,10613,10614,10615,10616,
    10617,10618,10619,10620,10621,10622,10623,10624,10625,10626,10627,10628,13880,13881,13882,13883,13884,13888,13889,
    13890,13891,13892,13893,13894,13895,13896,13897,13898,13899,13900,13901,13902,13903,13907,13909,13910,13911,13961,
    13963,13965,13970,13971,13972,13973,13974,13975,13976,13977,13978,13979,13980,13981,13982,13983,13984,13985,13986,
    13987,13988,13989,13990,13991,13992,13993,13994],[97,98,145,147],[740,741,742,743,744,745,746,747,748,963,964,965,
    966,967,968],[62,63],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 789 (.fork 777 (.fork 772 (.fork 771 (.fork 769 (.one 769 Edges.chunk00769) (.one 771
    Edges.chunk00771)) (.one 772 Edges.chunk00772)) (.fork 776 (.fork 773 (.one 773 Edges.chunk00773) (.one 776
    Edges.chunk00776)) (.one 777 Edges.chunk00777))) (.fork 780 (.fork 779 (.fork 778 (.one 778 Edges.chunk00778)
    (.one 779 Edges.chunk00779)) (.one 780 Edges.chunk00780)) (.fork 786 (.fork 782 (.one 782 Edges.chunk00782)
    (.one 786 Edges.chunk00786)) (.one 789 Edges.chunk00789)))) (.fork 1174 (.fork 1165 (.fork 1164 (.fork 790
    (.one 790 Edges.chunk00790) (.one 1164 Edges.chunk01164)) (.one 1165 Edges.chunk01165)) (.fork 1167 (.fork 1166
    (.one 1166 Edges.chunk01166) (.one 1167 Edges.chunk01167)) (.one 1174 Edges.chunk01174))) (.fork 1177 (.fork 1176
    (.fork 1175 (.one 1175 Edges.chunk01175) (.one 1176 Edges.chunk01176)) (.one 1177 Edges.chunk01177)) (.fork 1178
    (.one 1178 Edges.chunk01178) (.one 1179 Edges.chunk01179)))))
  gauge := ChunkTree.get (.one 294 Gauges.chunk00294)
  start := ChunkTree.get (.fork 98 (.fork 97 (.fork 96 (.one 96 OutputStarts.chunk00096) (.one 97
    OutputStarts.chunk00097)) (.one 98 OutputStarts.chunk00098)) (.fork 146 (.fork 145 (.one 145
    OutputStarts.chunk00145) (.one 146 OutputStarts.chunk00146)) (.one 147 OutputStarts.chunk00147)))
  out := ChunkTree.get (.fork 10550 (.fork 10497 (.fork 10474 (.fork 10434 (.fork 10422 (.fork 10419 (.fork 10418
    (.fork 10417 (.one 10417 Outputs.chunk10417) (.one 10418 Outputs.chunk10418)) (.one 10419 Outputs.chunk10419))
    (.fork 10421 (.fork 10420 (.one 10420 Outputs.chunk10420) (.one 10421 Outputs.chunk10421)) (.one 10422
    Outputs.chunk10422))) (.fork 10431 (.fork 10424 (.fork 10423 (.one 10423 Outputs.chunk10423) (.one 10424
    Outputs.chunk10424)) (.one 10431 Outputs.chunk10431)) (.fork 10433 (.fork 10432 (.one 10432 Outputs.chunk10432)
    (.one 10433 Outputs.chunk10433)) (.one 10434 Outputs.chunk10434)))) (.fork 10446 (.fork 10437 (.fork 10436
    (.fork 10435 (.one 10435 Outputs.chunk10435) (.one 10436 Outputs.chunk10436)) (.one 10437 Outputs.chunk10437))
    (.fork 10445 (.fork 10444 (.one 10444 Outputs.chunk10444) (.one 10445 Outputs.chunk10445)) (.one 10446
    Outputs.chunk10446))) (.fork 10449 (.fork 10448 (.fork 10447 (.one 10447 Outputs.chunk10447) (.one 10448
    Outputs.chunk10448)) (.one 10449 Outputs.chunk10449)) (.fork 10451 (.fork 10450 (.one 10450 Outputs.chunk10450)
    (.one 10451 Outputs.chunk10451)) (.one 10474 Outputs.chunk10474))))) (.fork 10486 (.fork 10480 (.fork 10477
    (.fork 10476 (.fork 10475 (.one 10475 Outputs.chunk10475) (.one 10476 Outputs.chunk10476)) (.one 10477
    Outputs.chunk10477)) (.fork 10479 (.fork 10478 (.one 10478 Outputs.chunk10478) (.one 10479 Outputs.chunk10479))
    (.one 10480 Outputs.chunk10480))) (.fork 10483 (.fork 10482 (.fork 10481 (.one 10481 Outputs.chunk10481)
    (.one 10482 Outputs.chunk10482)) (.one 10483 Outputs.chunk10483)) (.fork 10485 (.fork 10484 (.one 10484
    Outputs.chunk10484) (.one 10485 Outputs.chunk10485)) (.one 10486 Outputs.chunk10486)))) (.fork 10492 (.fork 10489
    (.fork 10488 (.fork 10487 (.one 10487 Outputs.chunk10487) (.one 10488 Outputs.chunk10488)) (.one 10489
    Outputs.chunk10489)) (.fork 10491 (.fork 10490 (.one 10490 Outputs.chunk10490) (.one 10491 Outputs.chunk10491))
    (.one 10492 Outputs.chunk10492))) (.fork 10495 (.fork 10494 (.fork 10493 (.one 10493 Outputs.chunk10493)
    (.one 10494 Outputs.chunk10494)) (.one 10495 Outputs.chunk10495)) (.fork 10496 (.one 10496 Outputs.chunk10496)
    (.one 10497 Outputs.chunk10497)))))) (.fork 10527 (.fork 10509 (.fork 10503 (.fork 10500 (.fork 10499
    (.fork 10498 (.one 10498 Outputs.chunk10498) (.one 10499 Outputs.chunk10499)) (.one 10500 Outputs.chunk10500))
    (.fork 10502 (.fork 10501 (.one 10501 Outputs.chunk10501) (.one 10502 Outputs.chunk10502)) (.one 10503
    Outputs.chunk10503))) (.fork 10506 (.fork 10505 (.fork 10504 (.one 10504 Outputs.chunk10504) (.one 10505
    Outputs.chunk10505)) (.one 10506 Outputs.chunk10506)) (.fork 10508 (.fork 10507 (.one 10507 Outputs.chunk10507)
    (.one 10508 Outputs.chunk10508)) (.one 10509 Outputs.chunk10509)))) (.fork 10521 (.fork 10512 (.fork 10511
    (.fork 10510 (.one 10510 Outputs.chunk10510) (.one 10511 Outputs.chunk10511)) (.one 10512 Outputs.chunk10512))
    (.fork 10520 (.fork 10519 (.one 10519 Outputs.chunk10519) (.one 10520 Outputs.chunk10520)) (.one 10521
    Outputs.chunk10521))) (.fork 10524 (.fork 10523 (.fork 10522 (.one 10522 Outputs.chunk10522) (.one 10523
    Outputs.chunk10523)) (.one 10524 Outputs.chunk10524)) (.fork 10526 (.fork 10525 (.one 10525 Outputs.chunk10525)
    (.one 10526 Outputs.chunk10526)) (.one 10527 Outputs.chunk10527))))) (.fork 10539 (.fork 10533 (.fork 10530
    (.fork 10529 (.fork 10528 (.one 10528 Outputs.chunk10528) (.one 10529 Outputs.chunk10529)) (.one 10530
    Outputs.chunk10530)) (.fork 10532 (.fork 10531 (.one 10531 Outputs.chunk10531) (.one 10532 Outputs.chunk10532))
    (.one 10533 Outputs.chunk10533))) (.fork 10536 (.fork 10535 (.fork 10534 (.one 10534 Outputs.chunk10534)
    (.one 10535 Outputs.chunk10535)) (.one 10536 Outputs.chunk10536)) (.fork 10538 (.fork 10537 (.one 10537
    Outputs.chunk10537) (.one 10538 Outputs.chunk10538)) (.one 10539 Outputs.chunk10539)))) (.fork 10545 (.fork 10542
    (.fork 10541 (.fork 10540 (.one 10540 Outputs.chunk10540) (.one 10541 Outputs.chunk10541)) (.one 10542
    Outputs.chunk10542)) (.fork 10544 (.fork 10543 (.one 10543 Outputs.chunk10543) (.one 10544 Outputs.chunk10544))
    (.one 10545 Outputs.chunk10545))) (.fork 10548 (.fork 10547 (.fork 10546 (.one 10546 Outputs.chunk10546)
    (.one 10547 Outputs.chunk10547)) (.one 10548 Outputs.chunk10548)) (.fork 10549 (.one 10549 Outputs.chunk10549)
    (.one 10550 Outputs.chunk10550))))))) (.fork 13889 (.fork 10612 (.fork 10567 (.fork 10561 (.fork 10558
    (.fork 10557 (.fork 10551 (.one 10551 Outputs.chunk10551) (.one 10557 Outputs.chunk10557)) (.one 10558
    Outputs.chunk10558)) (.fork 10560 (.fork 10559 (.one 10559 Outputs.chunk10559) (.one 10560 Outputs.chunk10560))
    (.one 10561 Outputs.chunk10561))) (.fork 10564 (.fork 10563 (.fork 10562 (.one 10562 Outputs.chunk10562)
    (.one 10563 Outputs.chunk10563)) (.one 10564 Outputs.chunk10564)) (.fork 10566 (.fork 10565 (.one 10565
    Outputs.chunk10565) (.one 10566 Outputs.chunk10566)) (.one 10567 Outputs.chunk10567)))) (.fork 10592 (.fork 10570
    (.fork 10569 (.fork 10568 (.one 10568 Outputs.chunk10568) (.one 10569 Outputs.chunk10569)) (.one 10570
    Outputs.chunk10570)) (.fork 10572 (.fork 10571 (.one 10571 Outputs.chunk10571) (.one 10572 Outputs.chunk10572))
    (.one 10592 Outputs.chunk10592))) (.fork 10595 (.fork 10594 (.fork 10593 (.one 10593 Outputs.chunk10593)
    (.one 10594 Outputs.chunk10594)) (.one 10595 Outputs.chunk10595)) (.fork 10597 (.fork 10596 (.one 10596
    Outputs.chunk10596) (.one 10597 Outputs.chunk10597)) (.one 10612 Outputs.chunk10612))))) (.fork 10624
    (.fork 10618 (.fork 10615 (.fork 10614 (.fork 10613 (.one 10613 Outputs.chunk10613) (.one 10614
    Outputs.chunk10614)) (.one 10615 Outputs.chunk10615)) (.fork 10617 (.fork 10616 (.one 10616 Outputs.chunk10616)
    (.one 10617 Outputs.chunk10617)) (.one 10618 Outputs.chunk10618))) (.fork 10621 (.fork 10620 (.fork 10619
    (.one 10619 Outputs.chunk10619) (.one 10620 Outputs.chunk10620)) (.one 10621 Outputs.chunk10621)) (.fork 10623
    (.fork 10622 (.one 10622 Outputs.chunk10622) (.one 10623 Outputs.chunk10623)) (.one 10624 Outputs.chunk10624))))
    (.fork 13881 (.fork 10627 (.fork 10626 (.fork 10625 (.one 10625 Outputs.chunk10625) (.one 10626
    Outputs.chunk10626)) (.one 10627 Outputs.chunk10627)) (.fork 13880 (.fork 10628 (.one 10628 Outputs.chunk10628)
    (.one 13880 Outputs.chunk13880)) (.one 13881 Outputs.chunk13881))) (.fork 13884 (.fork 13883 (.fork 13882
    (.one 13882 Outputs.chunk13882) (.one 13883 Outputs.chunk13883)) (.one 13884 Outputs.chunk13884)) (.fork 13888
    (.one 13888 Outputs.chunk13888) (.one 13889 Outputs.chunk13889)))))) (.fork 13971 (.fork 13901 (.fork 13895
    (.fork 13892 (.fork 13891 (.fork 13890 (.one 13890 Outputs.chunk13890) (.one 13891 Outputs.chunk13891))
    (.one 13892 Outputs.chunk13892)) (.fork 13894 (.fork 13893 (.one 13893 Outputs.chunk13893) (.one 13894
    Outputs.chunk13894)) (.one 13895 Outputs.chunk13895))) (.fork 13898 (.fork 13897 (.fork 13896 (.one 13896
    Outputs.chunk13896) (.one 13897 Outputs.chunk13897)) (.one 13898 Outputs.chunk13898)) (.fork 13900 (.fork 13899
    (.one 13899 Outputs.chunk13899) (.one 13900 Outputs.chunk13900)) (.one 13901 Outputs.chunk13901)))) (.fork 13911
    (.fork 13907 (.fork 13903 (.fork 13902 (.one 13902 Outputs.chunk13902) (.one 13903 Outputs.chunk13903))
    (.one 13907 Outputs.chunk13907)) (.fork 13910 (.fork 13909 (.one 13909 Outputs.chunk13909) (.one 13910
    Outputs.chunk13910)) (.one 13911 Outputs.chunk13911))) (.fork 13965 (.fork 13963 (.fork 13961 (.one 13961
    Outputs.chunk13961) (.one 13963 Outputs.chunk13963)) (.one 13965 Outputs.chunk13965)) (.fork 13970 (.one 13970
    Outputs.chunk13970) (.one 13971 Outputs.chunk13971))))) (.fork 13983 (.fork 13977 (.fork 13974 (.fork 13973
    (.fork 13972 (.one 13972 Outputs.chunk13972) (.one 13973 Outputs.chunk13973)) (.one 13974 Outputs.chunk13974))
    (.fork 13976 (.fork 13975 (.one 13975 Outputs.chunk13975) (.one 13976 Outputs.chunk13976)) (.one 13977
    Outputs.chunk13977))) (.fork 13980 (.fork 13979 (.fork 13978 (.one 13978 Outputs.chunk13978) (.one 13979
    Outputs.chunk13979)) (.one 13980 Outputs.chunk13980)) (.fork 13982 (.fork 13981 (.one 13981 Outputs.chunk13981)
    (.one 13982 Outputs.chunk13982)) (.one 13983 Outputs.chunk13983)))) (.fork 13989 (.fork 13986 (.fork 13985
    (.fork 13984 (.one 13984 Outputs.chunk13984) (.one 13985 Outputs.chunk13985)) (.one 13986 Outputs.chunk13986))
    (.fork 13988 (.fork 13987 (.one 13987 Outputs.chunk13987) (.one 13988 Outputs.chunk13988)) (.one 13989
    Outputs.chunk13989))) (.fork 13992 (.fork 13991 (.fork 13990 (.one 13990 Outputs.chunk13990) (.one 13991
    Outputs.chunk13991)) (.one 13992 Outputs.chunk13992)) (.fork 13993 (.one 13993 Outputs.chunk13993) (.one 13994
    Outputs.chunk13994))))))))
  cstart := ChunkTree.get (.fork 98 (.fork 97 (.one 97 CopyStarts.chunk00097) (.one 98 CopyStarts.chunk00098))
    (.fork 145 (.one 145 CopyStarts.chunk00145) (.one 147 CopyStarts.chunk00147)))
  copy := ChunkTree.get (.fork 747 (.fork 743 (.fork 741 (.fork 740 (.one 740 Copies.chunk00740) (.one 741
    Copies.chunk00741)) (.fork 742 (.one 742 Copies.chunk00742) (.one 743 Copies.chunk00743))) (.fork 745 (.fork 744
    (.one 744 Copies.chunk00744) (.one 745 Copies.chunk00745)) (.fork 746 (.one 746 Copies.chunk00746) (.one 747
    Copies.chunk00747)))) (.fork 965 (.fork 963 (.fork 748 (.one 748 Copies.chunk00748) (.one 963 Copies.chunk00963))
    (.fork 964 (.one 964 Copies.chunk00964) (.one 965 Copies.chunk00965))) (.fork 967 (.fork 966 (.one 966
    Copies.chunk00966) (.one 967 Copies.chunk00967)) (.one 968 Copies.chunk00968))))
  label := ChunkTree.get (.fork 62 (.one 62 Labels.chunk00062) (.one 63 Labels.chunk00063))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 301056 to 301063. -/
theorem rows000 : run test 301056 8 = true := by decide +kernel
/-- Rows 301064 to 301071. -/
theorem rows001 : run test 301064 8 = true := by decide +kernel
/-- Rows 301072 to 301079. -/
theorem rows002 : run test 301072 8 = true := by decide +kernel
/-- Rows 301080 to 301087. -/
theorem rows003 : run test 301080 8 = true := by decide +kernel
/-- Rows 301088 to 301095. -/
theorem rows004 : run test 301088 8 = true := by decide +kernel
/-- Rows 301096 to 301103. -/
theorem rows005 : run test 301096 8 = true := by decide +kernel
/-- Rows 301104 to 301111. -/
theorem rows006 : run test 301104 8 = true := by decide +kernel
/-- Rows 301112 to 301119. -/
theorem rows007 : run test 301112 8 = true := by decide +kernel
/-- Rows 301120 to 301127. -/
theorem rows008 : run test 301120 8 = true := by decide +kernel
/-- Rows 301128 to 301135. -/
theorem rows009 : run test 301128 8 = true := by decide +kernel
/-- Rows 301136 to 301143. -/
theorem rows010 : run test 301136 8 = true := by decide +kernel
/-- Rows 301144 to 301151. -/
theorem rows011 : run test 301144 8 = true := by decide +kernel
/-- Rows 301152 to 301159. -/
theorem rows012 : run test 301152 8 = true := by decide +kernel
/-- Rows 301160 to 301167. -/
theorem rows013 : run test 301160 8 = true := by decide +kernel
/-- Rows 301168 to 301175. -/
theorem rows014 : run test 301168 8 = true := by decide +kernel
/-- Rows 301176 to 301183. -/
theorem rows015 : run test 301176 8 = true := by decide +kernel
/-- Rows 301184 to 301191. -/
theorem rows016 : run test 301184 8 = true := by decide +kernel
/-- Rows 301192 to 301199. -/
theorem rows017 : run test 301192 8 = true := by decide +kernel
/-- Rows 301200 to 301207. -/
theorem rows018 : run test 301200 8 = true := by decide +kernel
/-- Rows 301208 to 301215. -/
theorem rows019 : run test 301208 8 = true := by decide +kernel
/-- Rows 301216 to 301223. -/
theorem rows020 : run test 301216 8 = true := by decide +kernel
/-- Rows 301224 to 301231. -/
theorem rows021 : run test 301224 8 = true := by decide +kernel
/-- Rows 301232 to 301239. -/
theorem rows022 : run test 301232 8 = true := by decide +kernel
/-- Rows 301240 to 301247. -/
theorem rows023 : run test 301240 8 = true := by decide +kernel
/-- Rows 301248 to 301255. -/
theorem rows024 : run test 301248 8 = true := by decide +kernel
/-- Rows 301256 to 301263. -/
theorem rows025 : run test 301256 8 = true := by decide +kernel
/-- Rows 301264 to 301271. -/
theorem rows026 : run test 301264 8 = true := by decide +kernel
/-- Rows 301272 to 301279. -/
theorem rows027 : run test 301272 8 = true := by decide +kernel
/-- Rows 301280 to 301287. -/
theorem rows028 : run test 301280 8 = true := by decide +kernel
/-- Rows 301288 to 301295. -/
theorem rows029 : run test 301288 8 = true := by decide +kernel
/-- Rows 301296 to 301303. -/
theorem rows030 : run test 301296 8 = true := by decide +kernel
/-- Rows 301304 to 301311. -/
theorem rows031 : run test 301304 8 = true := by decide +kernel
/-- Rows 301312 to 301319. -/
theorem rows032 : run test 301312 8 = true := by decide +kernel
/-- Rows 301320 to 301327. -/
theorem rows033 : run test 301320 8 = true := by decide +kernel
/-- Rows 301328 to 301335. -/
theorem rows034 : run test 301328 8 = true := by decide +kernel
/-- Rows 301336 to 301343. -/
theorem rows035 : run test 301336 8 = true := by decide +kernel
/-- Rows 301344 to 301351. -/
theorem rows036 : run test 301344 8 = true := by decide +kernel
/-- Rows 301352 to 301359. -/
theorem rows037 : run test 301352 8 = true := by decide +kernel
/-- Rows 301360 to 301367. -/
theorem rows038 : run test 301360 8 = true := by decide +kernel
/-- Rows 301368 to 301375. -/
theorem rows039 : run test 301368 8 = true := by decide +kernel
/-- Rows 301376 to 301383. -/
theorem rows040 : run test 301376 8 = true := by decide +kernel
/-- Rows 301384 to 301391. -/
theorem rows041 : run test 301384 8 = true := by decide +kernel
/-- Rows 301392 to 301399. -/
theorem rows042 : run test 301392 8 = true := by decide +kernel
/-- Rows 301400 to 301407. -/
theorem rows043 : run test 301400 8 = true := by decide +kernel
/-- Rows 301408 to 301415. -/
theorem rows044 : run test 301408 8 = true := by decide +kernel
/-- Rows 301416 to 301423. -/
theorem rows045 : run test 301416 8 = true := by decide +kernel
/-- Rows 301424 to 301431. -/
theorem rows046 : run test 301424 8 = true := by decide +kernel
/-- Rows 301432 to 301439. -/
theorem rows047 : run test 301432 8 = true := by decide +kernel
/-- Rows 301440 to 301447. -/
theorem rows048 : run test 301440 8 = true := by decide +kernel
/-- Rows 301448 to 301455. -/
theorem rows049 : run test 301448 8 = true := by decide +kernel
/-- Rows 301456 to 301463. -/
theorem rows050 : run test 301456 8 = true := by decide +kernel
/-- Rows 301464 to 301471. -/
theorem rows051 : run test 301464 8 = true := by decide +kernel
/-- Rows 301472 to 301479. -/
theorem rows052 : run test 301472 8 = true := by decide +kernel
/-- Rows 301480 to 301487. -/
theorem rows053 : run test 301480 8 = true := by decide +kernel
/-- Rows 301488 to 301495. -/
theorem rows054 : run test 301488 8 = true := by decide +kernel
/-- Rows 301496 to 301503. -/
theorem rows055 : run test 301496 8 = true := by decide +kernel
/-- Rows 301504 to 301511. -/
theorem rows056 : run test 301504 8 = true := by decide +kernel
/-- Rows 301512 to 301519. -/
theorem rows057 : run test 301512 8 = true := by decide +kernel
/-- Rows 301520 to 301527. -/
theorem rows058 : run test 301520 8 = true := by decide +kernel
/-- Rows 301528 to 301535. -/
theorem rows059 : run test 301528 8 = true := by decide +kernel
/-- Rows 301536 to 301543. -/
theorem rows060 : run test 301536 8 = true := by decide +kernel
/-- Rows 301544 to 301551. -/
theorem rows061 : run test 301544 8 = true := by decide +kernel
/-- Rows 301552 to 301559. -/
theorem rows062 : run test 301552 8 = true := by decide +kernel
/-- Rows 301560 to 301567. -/
theorem rows063 : run test 301560 8 = true := by decide +kernel
/-- Rows 301568 to 301575. -/
theorem rows064 : run test 301568 8 = true := by decide +kernel
/-- Rows 301576 to 301583. -/
theorem rows065 : run test 301576 8 = true := by decide +kernel
/-- Rows 301584 to 301591. -/
theorem rows066 : run test 301584 8 = true := by decide +kernel
/-- Rows 301592 to 301599. -/
theorem rows067 : run test 301592 8 = true := by decide +kernel
/-- Rows 301600 to 301607. -/
theorem rows068 : run test 301600 8 = true := by decide +kernel
/-- Rows 301608 to 301615. -/
theorem rows069 : run test 301608 8 = true := by decide +kernel
/-- Rows 301616 to 301623. -/
theorem rows070 : run test 301616 8 = true := by decide +kernel
/-- Rows 301624 to 301631. -/
theorem rows071 : run test 301624 8 = true := by decide +kernel
/-- Rows 301632 to 301639. -/
theorem rows072 : run test 301632 8 = true := by decide +kernel
/-- Rows 301640 to 301647. -/
theorem rows073 : run test 301640 8 = true := by decide +kernel
/-- Rows 301648 to 301655. -/
theorem rows074 : run test 301648 8 = true := by decide +kernel
/-- Rows 301656 to 301663. -/
theorem rows075 : run test 301656 8 = true := by decide +kernel
/-- Rows 301664 to 301671. -/
theorem rows076 : run test 301664 8 = true := by decide +kernel
/-- Rows 301672 to 301679. -/
theorem rows077 : run test 301672 8 = true := by decide +kernel
/-- Rows 301680 to 301687. -/
theorem rows078 : run test 301680 8 = true := by decide +kernel
/-- Rows 301688 to 301695. -/
theorem rows079 : run test 301688 8 = true := by decide +kernel
/-- Rows 301696 to 301703. -/
theorem rows080 : run test 301696 8 = true := by decide +kernel
/-- Rows 301704 to 301711. -/
theorem rows081 : run test 301704 8 = true := by decide +kernel
/-- Rows 301712 to 301719. -/
theorem rows082 : run test 301712 8 = true := by decide +kernel
/-- Rows 301720 to 301727. -/
theorem rows083 : run test 301720 8 = true := by decide +kernel
/-- Rows 301728 to 301735. -/
theorem rows084 : run test 301728 8 = true := by decide +kernel
/-- Rows 301736 to 301743. -/
theorem rows085 : run test 301736 8 = true := by decide +kernel
/-- Rows 301744 to 301751. -/
theorem rows086 : run test 301744 8 = true := by decide +kernel
/-- Rows 301752 to 301759. -/
theorem rows087 : run test 301752 8 = true := by decide +kernel
/-- Rows 301760 to 301767. -/
theorem rows088 : run test 301760 8 = true := by decide +kernel
/-- Rows 301768 to 301775. -/
theorem rows089 : run test 301768 8 = true := by decide +kernel
/-- Rows 301776 to 301783. -/
theorem rows090 : run test 301776 8 = true := by decide +kernel
/-- Rows 301784 to 301791. -/
theorem rows091 : run test 301784 8 = true := by decide +kernel
/-- Rows 301792 to 301799. -/
theorem rows092 : run test 301792 8 = true := by decide +kernel
/-- Rows 301800 to 301807. -/
theorem rows093 : run test 301800 8 = true := by decide +kernel
/-- Rows 301808 to 301815. -/
theorem rows094 : run test 301808 8 = true := by decide +kernel
/-- Rows 301816 to 301823. -/
theorem rows095 : run test 301816 8 = true := by decide +kernel
/-- Rows 301824 to 301831. -/
theorem rows096 : run test 301824 8 = true := by decide +kernel
/-- Rows 301832 to 301839. -/
theorem rows097 : run test 301832 8 = true := by decide +kernel
/-- Rows 301840 to 301847. -/
theorem rows098 : run test 301840 8 = true := by decide +kernel
/-- Rows 301848 to 301855. -/
theorem rows099 : run test 301848 8 = true := by decide +kernel
/-- Rows 301856 to 301863. -/
theorem rows100 : run test 301856 8 = true := by decide +kernel
/-- Rows 301864 to 301871. -/
theorem rows101 : run test 301864 8 = true := by decide +kernel
/-- Rows 301872 to 301879. -/
theorem rows102 : run test 301872 8 = true := by decide +kernel
/-- Rows 301880 to 301887. -/
theorem rows103 : run test 301880 8 = true := by decide +kernel
/-- Rows 301888 to 301895. -/
theorem rows104 : run test 301888 8 = true := by decide +kernel
/-- Rows 301896 to 301903. -/
theorem rows105 : run test 301896 8 = true := by decide +kernel
/-- Rows 301904 to 301911. -/
theorem rows106 : run test 301904 8 = true := by decide +kernel
/-- Rows 301912 to 301919. -/
theorem rows107 : run test 301912 8 = true := by decide +kernel
/-- Rows 301920 to 301927. -/
theorem rows108 : run test 301920 8 = true := by decide +kernel
/-- Rows 301928 to 301935. -/
theorem rows109 : run test 301928 8 = true := by decide +kernel
/-- Rows 301936 to 301943. -/
theorem rows110 : run test 301936 8 = true := by decide +kernel
/-- Rows 301944 to 301951. -/
theorem rows111 : run test 301944 8 = true := by decide +kernel
/-- Rows 301952 to 301959. -/
theorem rows112 : run test 301952 8 = true := by decide +kernel
/-- Rows 301960 to 301967. -/
theorem rows113 : run test 301960 8 = true := by decide +kernel
/-- Rows 301968 to 301975. -/
theorem rows114 : run test 301968 8 = true := by decide +kernel
/-- Rows 301976 to 301983. -/
theorem rows115 : run test 301976 8 = true := by decide +kernel
/-- Rows 301984 to 301991. -/
theorem rows116 : run test 301984 8 = true := by decide +kernel
/-- Rows 301992 to 301999. -/
theorem rows117 : run test 301992 8 = true := by decide +kernel
/-- Rows 302000 to 302007. -/
theorem rows118 : run test 302000 8 = true := by decide +kernel
/-- Rows 302008 to 302015. -/
theorem rows119 : run test 302008 8 = true := by decide +kernel
/-- Rows 302016 to 302023. -/
theorem rows120 : run test 302016 8 = true := by decide +kernel
/-- Rows 302024 to 302031. -/
theorem rows121 : run test 302024 8 = true := by decide +kernel
/-- Rows 302032 to 302039. -/
theorem rows122 : run test 302032 8 = true := by decide +kernel
/-- Rows 302040 to 302047. -/
theorem rows123 : run test 302040 8 = true := by decide +kernel
/-- Rows 302048 to 302055. -/
theorem rows124 : run test 302048 8 = true := by decide +kernel
/-- Rows 302056 to 302063. -/
theorem rows125 : run test 302056 8 = true := by decide +kernel
/-- Rows 302064 to 302071. -/
theorem rows126 : run test 302064 8 = true := by decide +kernel
/-- Rows 302072 to 302079. -/
theorem rows127 : run test 302072 8 = true := by decide +kernel

/-- Rows 301056 to 301183 pass. -/
theorem upto0016 : Upto test 301056 128 :=
  Upto.nil (p := test) (a := 301056) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 301056 to 301311 pass. -/
theorem upto0032 : Upto test 301056 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 301056 to 301439 pass. -/
theorem upto0048 : Upto test 301056 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 301056 to 301567 pass. -/
theorem upto0064 : Upto test 301056 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 301056 to 301695 pass. -/
theorem upto0080 : Upto test 301056 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 301056 to 301823 pass. -/
theorem upto0096 : Upto test 301056 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 301056 to 301951 pass. -/
theorem upto0112 : Upto test 301056 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 301056 to 302079 pass. -/
theorem rows : Upto test 301056 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part294
