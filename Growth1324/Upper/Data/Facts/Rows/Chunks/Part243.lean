import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part085
import Growth1324.Upper.Data.Rows.Outputs.Part132
import Growth1324.Upper.Data.Rows.Outputs.Part151
import Growth1324.Upper.Data.Rows.Outputs.Part158

/-! Rows 248832 to 249855 of the row test, window 243 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part243` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part243
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[472,473,763,764,909,971,972,973,974,975],[243],[59,95,113,121,122],
    [6672,6673,6674,6675,6676,6677,6678,6679,6680,6682,6683,6684,6685,6686,6687,6688,6689,6691,6692,6693,10333,10334,
    10335,10336,10337,10338,10339,10340,10341,10342,10343,10344,10345,10346,10347,10348,10349,10350,10351,11799,11800,
    11801,11802,11803,11804,11805,11806,11807,11808,11809,11810,11811,11812,11813,11814,11815,11816,12363,12364,12365,
    12366,12367,12368,12369,12370,12371,12372,12373,12374,12375,12376,12377,12378,12379,12380,12381,12382,12383,12384,
    12385,12386,12387,12388,12389,12390,12391,12392,12393,12394,12395,12396,12397],[59,95,121,122],[544,545,546,547,
    733,734],[40],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 909 (.fork 763 (.fork 473 (.fork 472 (.one 472 Edges.chunk00472) (.one 473
    Edges.chunk00473)) (.one 763 Edges.chunk00763)) (.fork 764 (.one 764 Edges.chunk00764) (.one 909
    Edges.chunk00909))) (.fork 973 (.fork 972 (.fork 971 (.one 971 Edges.chunk00971) (.one 972 Edges.chunk00972))
    (.one 973 Edges.chunk00973)) (.fork 974 (.one 974 Edges.chunk00974) (.one 975 Edges.chunk00975))))
  gauge := ChunkTree.get (.one 243 Gauges.chunk00243)
  start := ChunkTree.get (.fork 113 (.fork 95 (.fork 59 (.one 59 OutputStarts.chunk00059) (.one 95
    OutputStarts.chunk00095)) (.one 113 OutputStarts.chunk00113)) (.fork 121 (.one 121 OutputStarts.chunk00121)
    (.one 122 OutputStarts.chunk00122)))
  out := ChunkTree.get (.fork 11805 (.fork 10335 (.fork 6684 (.fork 6677 (.fork 6674 (.fork 6673 (.fork 6672
    (.one 6672 Outputs.chunk06672) (.one 6673 Outputs.chunk06673)) (.one 6674 Outputs.chunk06674)) (.fork 6676
    (.fork 6675 (.one 6675 Outputs.chunk06675) (.one 6676 Outputs.chunk06676)) (.one 6677 Outputs.chunk06677)))
    (.fork 6680 (.fork 6679 (.fork 6678 (.one 6678 Outputs.chunk06678) (.one 6679 Outputs.chunk06679)) (.one 6680
    Outputs.chunk06680)) (.fork 6683 (.fork 6682 (.one 6682 Outputs.chunk06682) (.one 6683 Outputs.chunk06683))
    (.one 6684 Outputs.chunk06684)))) (.fork 6691 (.fork 6687 (.fork 6686 (.fork 6685 (.one 6685 Outputs.chunk06685)
    (.one 6686 Outputs.chunk06686)) (.one 6687 Outputs.chunk06687)) (.fork 6689 (.fork 6688 (.one 6688
    Outputs.chunk06688) (.one 6689 Outputs.chunk06689)) (.one 6691 Outputs.chunk06691))) (.fork 10333 (.fork 6693
    (.fork 6692 (.one 6692 Outputs.chunk06692) (.one 6693 Outputs.chunk06693)) (.one 10333 Outputs.chunk10333))
    (.fork 10334 (.one 10334 Outputs.chunk10334) (.one 10335 Outputs.chunk10335))))) (.fork 10347 (.fork 10341
    (.fork 10338 (.fork 10337 (.fork 10336 (.one 10336 Outputs.chunk10336) (.one 10337 Outputs.chunk10337))
    (.one 10338 Outputs.chunk10338)) (.fork 10340 (.fork 10339 (.one 10339 Outputs.chunk10339) (.one 10340
    Outputs.chunk10340)) (.one 10341 Outputs.chunk10341))) (.fork 10344 (.fork 10343 (.fork 10342 (.one 10342
    Outputs.chunk10342) (.one 10343 Outputs.chunk10343)) (.one 10344 Outputs.chunk10344)) (.fork 10346 (.fork 10345
    (.one 10345 Outputs.chunk10345) (.one 10346 Outputs.chunk10346)) (.one 10347 Outputs.chunk10347)))) (.fork 11800
    (.fork 10350 (.fork 10349 (.fork 10348 (.one 10348 Outputs.chunk10348) (.one 10349 Outputs.chunk10349))
    (.one 10350 Outputs.chunk10350)) (.fork 11799 (.fork 10351 (.one 10351 Outputs.chunk10351) (.one 11799
    Outputs.chunk11799)) (.one 11800 Outputs.chunk11800))) (.fork 11803 (.fork 11802 (.fork 11801 (.one 11801
    Outputs.chunk11801) (.one 11802 Outputs.chunk11802)) (.one 11803 Outputs.chunk11803)) (.fork 11804 (.one 11804
    Outputs.chunk11804) (.one 11805 Outputs.chunk11805)))))) (.fork 12374 (.fork 12363 (.fork 11811 (.fork 11808
    (.fork 11807 (.fork 11806 (.one 11806 Outputs.chunk11806) (.one 11807 Outputs.chunk11807)) (.one 11808
    Outputs.chunk11808)) (.fork 11810 (.fork 11809 (.one 11809 Outputs.chunk11809) (.one 11810 Outputs.chunk11810))
    (.one 11811 Outputs.chunk11811))) (.fork 11814 (.fork 11813 (.fork 11812 (.one 11812 Outputs.chunk11812)
    (.one 11813 Outputs.chunk11813)) (.one 11814 Outputs.chunk11814)) (.fork 11816 (.fork 11815 (.one 11815
    Outputs.chunk11815) (.one 11816 Outputs.chunk11816)) (.one 12363 Outputs.chunk12363)))) (.fork 12369 (.fork 12366
    (.fork 12365 (.fork 12364 (.one 12364 Outputs.chunk12364) (.one 12365 Outputs.chunk12365)) (.one 12366
    Outputs.chunk12366)) (.fork 12368 (.fork 12367 (.one 12367 Outputs.chunk12367) (.one 12368 Outputs.chunk12368))
    (.one 12369 Outputs.chunk12369))) (.fork 12372 (.fork 12371 (.fork 12370 (.one 12370 Outputs.chunk12370)
    (.one 12371 Outputs.chunk12371)) (.one 12372 Outputs.chunk12372)) (.fork 12373 (.one 12373 Outputs.chunk12373)
    (.one 12374 Outputs.chunk12374))))) (.fork 12386 (.fork 12380 (.fork 12377 (.fork 12376 (.fork 12375 (.one 12375
    Outputs.chunk12375) (.one 12376 Outputs.chunk12376)) (.one 12377 Outputs.chunk12377)) (.fork 12379 (.fork 12378
    (.one 12378 Outputs.chunk12378) (.one 12379 Outputs.chunk12379)) (.one 12380 Outputs.chunk12380))) (.fork 12383
    (.fork 12382 (.fork 12381 (.one 12381 Outputs.chunk12381) (.one 12382 Outputs.chunk12382)) (.one 12383
    Outputs.chunk12383)) (.fork 12385 (.fork 12384 (.one 12384 Outputs.chunk12384) (.one 12385 Outputs.chunk12385))
    (.one 12386 Outputs.chunk12386)))) (.fork 12392 (.fork 12389 (.fork 12388 (.fork 12387 (.one 12387
    Outputs.chunk12387) (.one 12388 Outputs.chunk12388)) (.one 12389 Outputs.chunk12389)) (.fork 12391 (.fork 12390
    (.one 12390 Outputs.chunk12390) (.one 12391 Outputs.chunk12391)) (.one 12392 Outputs.chunk12392))) (.fork 12395
    (.fork 12394 (.fork 12393 (.one 12393 Outputs.chunk12393) (.one 12394 Outputs.chunk12394)) (.one 12395
    Outputs.chunk12395)) (.fork 12396 (.one 12396 Outputs.chunk12396) (.one 12397 Outputs.chunk12397)))))))
  cstart := ChunkTree.get (.fork 95 (.fork 59 (.one 59 CopyStarts.chunk00059) (.one 95 CopyStarts.chunk00095))
    (.fork 121 (.one 121 CopyStarts.chunk00121) (.one 122 CopyStarts.chunk00122)))
  copy := ChunkTree.get (.fork 546 (.fork 545 (.fork 544 (.one 544 Copies.chunk00544) (.one 545 Copies.chunk00545))
    (.one 546 Copies.chunk00546)) (.fork 733 (.fork 547 (.one 547 Copies.chunk00547) (.one 733 Copies.chunk00733))
    (.one 734 Copies.chunk00734)))
  label := ChunkTree.get (.one 40 Labels.chunk00040)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 248832 to 248839. -/
theorem rows000 : run test 248832 8 = true := by decide +kernel
/-- Rows 248840 to 248847. -/
theorem rows001 : run test 248840 8 = true := by decide +kernel
/-- Rows 248848 to 248855. -/
theorem rows002 : run test 248848 8 = true := by decide +kernel
/-- Rows 248856 to 248863. -/
theorem rows003 : run test 248856 8 = true := by decide +kernel
/-- Rows 248864 to 248871. -/
theorem rows004 : run test 248864 8 = true := by decide +kernel
/-- Rows 248872 to 248879. -/
theorem rows005 : run test 248872 8 = true := by decide +kernel
/-- Rows 248880 to 248887. -/
theorem rows006 : run test 248880 8 = true := by decide +kernel
/-- Rows 248888 to 248895. -/
theorem rows007 : run test 248888 8 = true := by decide +kernel
/-- Rows 248896 to 248903. -/
theorem rows008 : run test 248896 8 = true := by decide +kernel
/-- Rows 248904 to 248911. -/
theorem rows009 : run test 248904 8 = true := by decide +kernel
/-- Rows 248912 to 248919. -/
theorem rows010 : run test 248912 8 = true := by decide +kernel
/-- Rows 248920 to 248927. -/
theorem rows011 : run test 248920 8 = true := by decide +kernel
/-- Rows 248928 to 248935. -/
theorem rows012 : run test 248928 8 = true := by decide +kernel
/-- Rows 248936 to 248943. -/
theorem rows013 : run test 248936 8 = true := by decide +kernel
/-- Rows 248944 to 248951. -/
theorem rows014 : run test 248944 8 = true := by decide +kernel
/-- Rows 248952 to 248959. -/
theorem rows015 : run test 248952 8 = true := by decide +kernel
/-- Rows 248960 to 248967. -/
theorem rows016 : run test 248960 8 = true := by decide +kernel
/-- Rows 248968 to 248975. -/
theorem rows017 : run test 248968 8 = true := by decide +kernel
/-- Rows 248976 to 248983. -/
theorem rows018 : run test 248976 8 = true := by decide +kernel
/-- Rows 248984 to 248991. -/
theorem rows019 : run test 248984 8 = true := by decide +kernel
/-- Rows 248992 to 248999. -/
theorem rows020 : run test 248992 8 = true := by decide +kernel
/-- Rows 249000 to 249007. -/
theorem rows021 : run test 249000 8 = true := by decide +kernel
/-- Rows 249008 to 249015. -/
theorem rows022 : run test 249008 8 = true := by decide +kernel
/-- Rows 249016 to 249023. -/
theorem rows023 : run test 249016 8 = true := by decide +kernel
/-- Rows 249024 to 249031. -/
theorem rows024 : run test 249024 8 = true := by decide +kernel
/-- Rows 249032 to 249039. -/
theorem rows025 : run test 249032 8 = true := by decide +kernel
/-- Rows 249040 to 249047. -/
theorem rows026 : run test 249040 8 = true := by decide +kernel
/-- Rows 249048 to 249055. -/
theorem rows027 : run test 249048 8 = true := by decide +kernel
/-- Rows 249056 to 249063. -/
theorem rows028 : run test 249056 8 = true := by decide +kernel
/-- Rows 249064 to 249071. -/
theorem rows029 : run test 249064 8 = true := by decide +kernel
/-- Rows 249072 to 249079. -/
theorem rows030 : run test 249072 8 = true := by decide +kernel
/-- Rows 249080 to 249087. -/
theorem rows031 : run test 249080 8 = true := by decide +kernel
/-- Rows 249088 to 249095. -/
theorem rows032 : run test 249088 8 = true := by decide +kernel
/-- Rows 249096 to 249103. -/
theorem rows033 : run test 249096 8 = true := by decide +kernel
/-- Rows 249104 to 249111. -/
theorem rows034 : run test 249104 8 = true := by decide +kernel
/-- Rows 249112 to 249119. -/
theorem rows035 : run test 249112 8 = true := by decide +kernel
/-- Rows 249120 to 249127. -/
theorem rows036 : run test 249120 8 = true := by decide +kernel
/-- Rows 249128 to 249135. -/
theorem rows037 : run test 249128 8 = true := by decide +kernel
/-- Rows 249136 to 249143. -/
theorem rows038 : run test 249136 8 = true := by decide +kernel
/-- Rows 249144 to 249151. -/
theorem rows039 : run test 249144 8 = true := by decide +kernel
/-- Rows 249152 to 249159. -/
theorem rows040 : run test 249152 8 = true := by decide +kernel
/-- Rows 249160 to 249167. -/
theorem rows041 : run test 249160 8 = true := by decide +kernel
/-- Rows 249168 to 249175. -/
theorem rows042 : run test 249168 8 = true := by decide +kernel
/-- Rows 249176 to 249183. -/
theorem rows043 : run test 249176 8 = true := by decide +kernel
/-- Rows 249184 to 249191. -/
theorem rows044 : run test 249184 8 = true := by decide +kernel
/-- Rows 249192 to 249199. -/
theorem rows045 : run test 249192 8 = true := by decide +kernel
/-- Rows 249200 to 249207. -/
theorem rows046 : run test 249200 8 = true := by decide +kernel
/-- Rows 249208 to 249215. -/
theorem rows047 : run test 249208 8 = true := by decide +kernel
/-- Rows 249216 to 249223. -/
theorem rows048 : run test 249216 8 = true := by decide +kernel
/-- Rows 249224 to 249231. -/
theorem rows049 : run test 249224 8 = true := by decide +kernel
/-- Rows 249232 to 249239. -/
theorem rows050 : run test 249232 8 = true := by decide +kernel
/-- Rows 249240 to 249247. -/
theorem rows051 : run test 249240 8 = true := by decide +kernel
/-- Rows 249248 to 249255. -/
theorem rows052 : run test 249248 8 = true := by decide +kernel
/-- Rows 249256 to 249263. -/
theorem rows053 : run test 249256 8 = true := by decide +kernel
/-- Rows 249264 to 249271. -/
theorem rows054 : run test 249264 8 = true := by decide +kernel
/-- Rows 249272 to 249279. -/
theorem rows055 : run test 249272 8 = true := by decide +kernel
/-- Rows 249280 to 249287. -/
theorem rows056 : run test 249280 8 = true := by decide +kernel
/-- Rows 249288 to 249295. -/
theorem rows057 : run test 249288 8 = true := by decide +kernel
/-- Rows 249296 to 249303. -/
theorem rows058 : run test 249296 8 = true := by decide +kernel
/-- Rows 249304 to 249311. -/
theorem rows059 : run test 249304 8 = true := by decide +kernel
/-- Rows 249312 to 249319. -/
theorem rows060 : run test 249312 8 = true := by decide +kernel
/-- Rows 249320 to 249327. -/
theorem rows061 : run test 249320 8 = true := by decide +kernel
/-- Rows 249328 to 249335. -/
theorem rows062 : run test 249328 8 = true := by decide +kernel
/-- Rows 249336 to 249343. -/
theorem rows063 : run test 249336 8 = true := by decide +kernel
/-- Rows 249344 to 249351. -/
theorem rows064 : run test 249344 8 = true := by decide +kernel
/-- Rows 249352 to 249359. -/
theorem rows065 : run test 249352 8 = true := by decide +kernel
/-- Rows 249360 to 249367. -/
theorem rows066 : run test 249360 8 = true := by decide +kernel
/-- Rows 249368 to 249375. -/
theorem rows067 : run test 249368 8 = true := by decide +kernel
/-- Rows 249376 to 249383. -/
theorem rows068 : run test 249376 8 = true := by decide +kernel
/-- Rows 249384 to 249391. -/
theorem rows069 : run test 249384 8 = true := by decide +kernel
/-- Rows 249392 to 249399. -/
theorem rows070 : run test 249392 8 = true := by decide +kernel
/-- Rows 249400 to 249407. -/
theorem rows071 : run test 249400 8 = true := by decide +kernel
/-- Rows 249408 to 249415. -/
theorem rows072 : run test 249408 8 = true := by decide +kernel
/-- Rows 249416 to 249423. -/
theorem rows073 : run test 249416 8 = true := by decide +kernel
/-- Rows 249424 to 249431. -/
theorem rows074 : run test 249424 8 = true := by decide +kernel
/-- Rows 249432 to 249439. -/
theorem rows075 : run test 249432 8 = true := by decide +kernel
/-- Rows 249440 to 249447. -/
theorem rows076 : run test 249440 8 = true := by decide +kernel
/-- Rows 249448 to 249455. -/
theorem rows077 : run test 249448 8 = true := by decide +kernel
/-- Rows 249456 to 249463. -/
theorem rows078 : run test 249456 8 = true := by decide +kernel
/-- Rows 249464 to 249471. -/
theorem rows079 : run test 249464 8 = true := by decide +kernel
/-- Rows 249472 to 249479. -/
theorem rows080 : run test 249472 8 = true := by decide +kernel
/-- Rows 249480 to 249487. -/
theorem rows081 : run test 249480 8 = true := by decide +kernel
/-- Rows 249488 to 249495. -/
theorem rows082 : run test 249488 8 = true := by decide +kernel
/-- Rows 249496 to 249503. -/
theorem rows083 : run test 249496 8 = true := by decide +kernel
/-- Rows 249504 to 249511. -/
theorem rows084 : run test 249504 8 = true := by decide +kernel
/-- Rows 249512 to 249519. -/
theorem rows085 : run test 249512 8 = true := by decide +kernel
/-- Rows 249520 to 249527. -/
theorem rows086 : run test 249520 8 = true := by decide +kernel
/-- Rows 249528 to 249535. -/
theorem rows087 : run test 249528 8 = true := by decide +kernel
/-- Rows 249536 to 249543. -/
theorem rows088 : run test 249536 8 = true := by decide +kernel
/-- Rows 249544 to 249551. -/
theorem rows089 : run test 249544 8 = true := by decide +kernel
/-- Rows 249552 to 249559. -/
theorem rows090 : run test 249552 8 = true := by decide +kernel
/-- Rows 249560 to 249567. -/
theorem rows091 : run test 249560 8 = true := by decide +kernel
/-- Rows 249568 to 249575. -/
theorem rows092 : run test 249568 8 = true := by decide +kernel
/-- Rows 249576 to 249583. -/
theorem rows093 : run test 249576 8 = true := by decide +kernel
/-- Rows 249584 to 249591. -/
theorem rows094 : run test 249584 8 = true := by decide +kernel
/-- Rows 249592 to 249599. -/
theorem rows095 : run test 249592 8 = true := by decide +kernel
/-- Rows 249600 to 249607. -/
theorem rows096 : run test 249600 8 = true := by decide +kernel
/-- Rows 249608 to 249615. -/
theorem rows097 : run test 249608 8 = true := by decide +kernel
/-- Rows 249616 to 249623. -/
theorem rows098 : run test 249616 8 = true := by decide +kernel
/-- Rows 249624 to 249631. -/
theorem rows099 : run test 249624 8 = true := by decide +kernel
/-- Rows 249632 to 249639. -/
theorem rows100 : run test 249632 8 = true := by decide +kernel
/-- Rows 249640 to 249647. -/
theorem rows101 : run test 249640 8 = true := by decide +kernel
/-- Rows 249648 to 249655. -/
theorem rows102 : run test 249648 8 = true := by decide +kernel
/-- Rows 249656 to 249663. -/
theorem rows103 : run test 249656 8 = true := by decide +kernel
/-- Rows 249664 to 249671. -/
theorem rows104 : run test 249664 8 = true := by decide +kernel
/-- Rows 249672 to 249679. -/
theorem rows105 : run test 249672 8 = true := by decide +kernel
/-- Rows 249680 to 249687. -/
theorem rows106 : run test 249680 8 = true := by decide +kernel
/-- Rows 249688 to 249695. -/
theorem rows107 : run test 249688 8 = true := by decide +kernel
/-- Rows 249696 to 249703. -/
theorem rows108 : run test 249696 8 = true := by decide +kernel
/-- Rows 249704 to 249711. -/
theorem rows109 : run test 249704 8 = true := by decide +kernel
/-- Rows 249712 to 249719. -/
theorem rows110 : run test 249712 8 = true := by decide +kernel
/-- Rows 249720 to 249727. -/
theorem rows111 : run test 249720 8 = true := by decide +kernel
/-- Rows 249728 to 249735. -/
theorem rows112 : run test 249728 8 = true := by decide +kernel
/-- Rows 249736 to 249743. -/
theorem rows113 : run test 249736 8 = true := by decide +kernel
/-- Rows 249744 to 249751. -/
theorem rows114 : run test 249744 8 = true := by decide +kernel
/-- Rows 249752 to 249759. -/
theorem rows115 : run test 249752 8 = true := by decide +kernel
/-- Rows 249760 to 249767. -/
theorem rows116 : run test 249760 8 = true := by decide +kernel
/-- Rows 249768 to 249775. -/
theorem rows117 : run test 249768 8 = true := by decide +kernel
/-- Rows 249776 to 249783. -/
theorem rows118 : run test 249776 8 = true := by decide +kernel
/-- Rows 249784 to 249791. -/
theorem rows119 : run test 249784 8 = true := by decide +kernel
/-- Rows 249792 to 249799. -/
theorem rows120 : run test 249792 8 = true := by decide +kernel
/-- Rows 249800 to 249807. -/
theorem rows121 : run test 249800 8 = true := by decide +kernel
/-- Rows 249808 to 249815. -/
theorem rows122 : run test 249808 8 = true := by decide +kernel
/-- Rows 249816 to 249823. -/
theorem rows123 : run test 249816 8 = true := by decide +kernel
/-- Rows 249824 to 249831. -/
theorem rows124 : run test 249824 8 = true := by decide +kernel
/-- Rows 249832 to 249839. -/
theorem rows125 : run test 249832 8 = true := by decide +kernel
/-- Rows 249840 to 249847. -/
theorem rows126 : run test 249840 8 = true := by decide +kernel
/-- Rows 249848 to 249855. -/
theorem rows127 : run test 249848 8 = true := by decide +kernel

/-- Rows 248832 to 248959 pass. -/
theorem upto0016 : Upto test 248832 128 :=
  Upto.nil (p := test) (a := 248832) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 248832 to 249087 pass. -/
theorem upto0032 : Upto test 248832 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 248832 to 249215 pass. -/
theorem upto0048 : Upto test 248832 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 248832 to 249343 pass. -/
theorem upto0064 : Upto test 248832 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 248832 to 249471 pass. -/
theorem upto0080 : Upto test 248832 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 248832 to 249599 pass. -/
theorem upto0096 : Upto test 248832 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 248832 to 249727 pass. -/
theorem upto0112 : Upto test 248832 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 248832 to 249855 pass. -/
theorem rows : Upto test 248832 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part243
