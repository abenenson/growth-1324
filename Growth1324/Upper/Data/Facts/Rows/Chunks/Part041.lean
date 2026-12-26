import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part001
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part001
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part004
import Growth1324.Upper.Data.Rows.Outputs.Part005
import Growth1324.Upper.Data.Rows.Outputs.Part018
import Growth1324.Upper.Data.Rows.Outputs.Part021
import Growth1324.Upper.Data.Rows.Outputs.Part022
import Growth1324.Upper.Data.Rows.Outputs.Part023
import Growth1324.Upper.Data.Rows.Outputs.Part033

/-! Rows 41984 to 43007 of the row test, window 41 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part041` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part041
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[11,12,44,45,52,53,55,56,162,163,164,165,166,167],[41],[1,5,6,7,20,
    21],[376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,1428,1429,1430,1431,1432,
    1433,1434,1435,1436,1437,1438,1439,1440,1441,1442,1443,1444,1445,1446,1689,1690,1692,1693,1694,1695,1696,1697,
    1698,1699,1700,1701,1702,1703,1704,1707,1790,1797,2601,2602,2603,2604,2605,2606,2607,2608,2609,2610,2611,2612,
    2613,2614,2615,2616,2617,2618,2619,2620,2621],[1,6,7,20,21],[101,191,192,193],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 55 (.fork 45 (.fork 12 (.fork 11 (.one 11 Edges.chunk00011) (.one 12
    Edges.chunk00012)) (.fork 44 (.one 44 Edges.chunk00044) (.one 45 Edges.chunk00045))) (.fork 53 (.fork 52 (.one 52
    Edges.chunk00052) (.one 53 Edges.chunk00053)) (.one 55 Edges.chunk00055))) (.fork 164 (.fork 162 (.fork 56
    (.one 56 Edges.chunk00056) (.one 162 Edges.chunk00162)) (.fork 163 (.one 163 Edges.chunk00163) (.one 164
    Edges.chunk00164))) (.fork 166 (.fork 165 (.one 165 Edges.chunk00165) (.one 166 Edges.chunk00166)) (.one 167
    Edges.chunk00167))))
  gauge := ChunkTree.get (.one 41 Gauges.chunk00041)
  start := ChunkTree.get (.fork 6 (.fork 5 (.fork 1 (.one 1 OutputStarts.chunk00001) (.one 5
    OutputStarts.chunk00005)) (.one 6 OutputStarts.chunk00006)) (.fork 20 (.fork 7 (.one 7 OutputStarts.chunk00007)
    (.one 20 OutputStarts.chunk00020)) (.one 21 OutputStarts.chunk00021)))
  out := ChunkTree.get (.fork 1446 (.fork 395 (.fork 385 (.fork 380 (.fork 378 (.fork 377 (.fork 376 (.one 376
    Outputs.chunk00376) (.one 377 Outputs.chunk00377)) (.one 378 Outputs.chunk00378)) (.fork 379 (.one 379
    Outputs.chunk00379) (.one 380 Outputs.chunk00380))) (.fork 383 (.fork 382 (.fork 381 (.one 381
    Outputs.chunk00381) (.one 382 Outputs.chunk00382)) (.one 383 Outputs.chunk00383)) (.fork 384 (.one 384
    Outputs.chunk00384) (.one 385 Outputs.chunk00385)))) (.fork 390 (.fork 388 (.fork 387 (.fork 386 (.one 386
    Outputs.chunk00386) (.one 387 Outputs.chunk00387)) (.one 388 Outputs.chunk00388)) (.fork 389 (.one 389
    Outputs.chunk00389) (.one 390 Outputs.chunk00390))) (.fork 393 (.fork 392 (.fork 391 (.one 391
    Outputs.chunk00391) (.one 392 Outputs.chunk00392)) (.one 393 Outputs.chunk00393)) (.fork 394 (.one 394
    Outputs.chunk00394) (.one 395 Outputs.chunk00395))))) (.fork 1437 (.fork 1432 (.fork 1430 (.fork 1429 (.fork 1428
    (.one 1428 Outputs.chunk01428) (.one 1429 Outputs.chunk01429)) (.one 1430 Outputs.chunk01430)) (.fork 1431
    (.one 1431 Outputs.chunk01431) (.one 1432 Outputs.chunk01432))) (.fork 1435 (.fork 1434 (.fork 1433 (.one 1433
    Outputs.chunk01433) (.one 1434 Outputs.chunk01434)) (.one 1435 Outputs.chunk01435)) (.fork 1436 (.one 1436
    Outputs.chunk01436) (.one 1437 Outputs.chunk01437)))) (.fork 1442 (.fork 1440 (.fork 1439 (.fork 1438 (.one 1438
    Outputs.chunk01438) (.one 1439 Outputs.chunk01439)) (.one 1440 Outputs.chunk01440)) (.fork 1441 (.one 1441
    Outputs.chunk01441) (.one 1442 Outputs.chunk01442))) (.fork 1444 (.fork 1443 (.one 1443 Outputs.chunk01443)
    (.one 1444 Outputs.chunk01444)) (.fork 1445 (.one 1445 Outputs.chunk01445) (.one 1446 Outputs.chunk01446))))))
    (.fork 2602 (.fork 1699 (.fork 1694 (.fork 1692 (.fork 1690 (.fork 1689 (.one 1689 Outputs.chunk01689) (.one 1690
    Outputs.chunk01690)) (.one 1692 Outputs.chunk01692)) (.fork 1693 (.one 1693 Outputs.chunk01693) (.one 1694
    Outputs.chunk01694))) (.fork 1697 (.fork 1696 (.fork 1695 (.one 1695 Outputs.chunk01695) (.one 1696
    Outputs.chunk01696)) (.one 1697 Outputs.chunk01697)) (.fork 1698 (.one 1698 Outputs.chunk01698) (.one 1699
    Outputs.chunk01699)))) (.fork 1704 (.fork 1702 (.fork 1701 (.fork 1700 (.one 1700 Outputs.chunk01700) (.one 1701
    Outputs.chunk01701)) (.one 1702 Outputs.chunk01702)) (.fork 1703 (.one 1703 Outputs.chunk01703) (.one 1704
    Outputs.chunk01704))) (.fork 1797 (.fork 1790 (.fork 1707 (.one 1707 Outputs.chunk01707) (.one 1790
    Outputs.chunk01790)) (.one 1797 Outputs.chunk01797)) (.fork 2601 (.one 2601 Outputs.chunk02601) (.one 2602
    Outputs.chunk02602))))) (.fork 2612 (.fork 2607 (.fork 2605 (.fork 2604 (.fork 2603 (.one 2603
    Outputs.chunk02603) (.one 2604 Outputs.chunk02604)) (.one 2605 Outputs.chunk02605)) (.fork 2606 (.one 2606
    Outputs.chunk02606) (.one 2607 Outputs.chunk02607))) (.fork 2610 (.fork 2609 (.fork 2608 (.one 2608
    Outputs.chunk02608) (.one 2609 Outputs.chunk02609)) (.one 2610 Outputs.chunk02610)) (.fork 2611 (.one 2611
    Outputs.chunk02611) (.one 2612 Outputs.chunk02612)))) (.fork 2617 (.fork 2615 (.fork 2614 (.fork 2613 (.one 2613
    Outputs.chunk02613) (.one 2614 Outputs.chunk02614)) (.one 2615 Outputs.chunk02615)) (.fork 2616 (.one 2616
    Outputs.chunk02616) (.one 2617 Outputs.chunk02617))) (.fork 2619 (.fork 2618 (.one 2618 Outputs.chunk02618)
    (.one 2619 Outputs.chunk02619)) (.fork 2620 (.one 2620 Outputs.chunk02620) (.one 2621 Outputs.chunk02621)))))))
  cstart := ChunkTree.get (.fork 7 (.fork 6 (.fork 1 (.one 1 CopyStarts.chunk00001) (.one 6 CopyStarts.chunk00006))
    (.one 7 CopyStarts.chunk00007)) (.fork 20 (.one 20 CopyStarts.chunk00020) (.one 21 CopyStarts.chunk00021)))
  copy := ChunkTree.get (.fork 191 (.fork 101 (.one 101 Copies.chunk00101) (.one 191 Copies.chunk00191)) (.fork 192
    (.one 192 Copies.chunk00192) (.one 193 Copies.chunk00193)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 41984 to 41991. -/
theorem rows000 : run test 41984 8 = true := by decide +kernel
/-- Rows 41992 to 41999. -/
theorem rows001 : run test 41992 8 = true := by decide +kernel
/-- Rows 42000 to 42007. -/
theorem rows002 : run test 42000 8 = true := by decide +kernel
/-- Rows 42008 to 42015. -/
theorem rows003 : run test 42008 8 = true := by decide +kernel
/-- Rows 42016 to 42023. -/
theorem rows004 : run test 42016 8 = true := by decide +kernel
/-- Rows 42024 to 42031. -/
theorem rows005 : run test 42024 8 = true := by decide +kernel
/-- Rows 42032 to 42039. -/
theorem rows006 : run test 42032 8 = true := by decide +kernel
/-- Rows 42040 to 42047. -/
theorem rows007 : run test 42040 8 = true := by decide +kernel
/-- Rows 42048 to 42055. -/
theorem rows008 : run test 42048 8 = true := by decide +kernel
/-- Rows 42056 to 42063. -/
theorem rows009 : run test 42056 8 = true := by decide +kernel
/-- Rows 42064 to 42071. -/
theorem rows010 : run test 42064 8 = true := by decide +kernel
/-- Rows 42072 to 42079. -/
theorem rows011 : run test 42072 8 = true := by decide +kernel
/-- Rows 42080 to 42087. -/
theorem rows012 : run test 42080 8 = true := by decide +kernel
/-- Rows 42088 to 42095. -/
theorem rows013 : run test 42088 8 = true := by decide +kernel
/-- Rows 42096 to 42103. -/
theorem rows014 : run test 42096 8 = true := by decide +kernel
/-- Rows 42104 to 42111. -/
theorem rows015 : run test 42104 8 = true := by decide +kernel
/-- Rows 42112 to 42119. -/
theorem rows016 : run test 42112 8 = true := by decide +kernel
/-- Rows 42120 to 42127. -/
theorem rows017 : run test 42120 8 = true := by decide +kernel
/-- Rows 42128 to 42135. -/
theorem rows018 : run test 42128 8 = true := by decide +kernel
/-- Rows 42136 to 42143. -/
theorem rows019 : run test 42136 8 = true := by decide +kernel
/-- Rows 42144 to 42151. -/
theorem rows020 : run test 42144 8 = true := by decide +kernel
/-- Rows 42152 to 42159. -/
theorem rows021 : run test 42152 8 = true := by decide +kernel
/-- Rows 42160 to 42167. -/
theorem rows022 : run test 42160 8 = true := by decide +kernel
/-- Rows 42168 to 42175. -/
theorem rows023 : run test 42168 8 = true := by decide +kernel
/-- Rows 42176 to 42183. -/
theorem rows024 : run test 42176 8 = true := by decide +kernel
/-- Rows 42184 to 42191. -/
theorem rows025 : run test 42184 8 = true := by decide +kernel
/-- Rows 42192 to 42199. -/
theorem rows026 : run test 42192 8 = true := by decide +kernel
/-- Rows 42200 to 42207. -/
theorem rows027 : run test 42200 8 = true := by decide +kernel
/-- Rows 42208 to 42215. -/
theorem rows028 : run test 42208 8 = true := by decide +kernel
/-- Rows 42216 to 42223. -/
theorem rows029 : run test 42216 8 = true := by decide +kernel
/-- Rows 42224 to 42231. -/
theorem rows030 : run test 42224 8 = true := by decide +kernel
/-- Rows 42232 to 42239. -/
theorem rows031 : run test 42232 8 = true := by decide +kernel
/-- Rows 42240 to 42247. -/
theorem rows032 : run test 42240 8 = true := by decide +kernel
/-- Rows 42248 to 42255. -/
theorem rows033 : run test 42248 8 = true := by decide +kernel
/-- Rows 42256 to 42263. -/
theorem rows034 : run test 42256 8 = true := by decide +kernel
/-- Rows 42264 to 42271. -/
theorem rows035 : run test 42264 8 = true := by decide +kernel
/-- Rows 42272 to 42279. -/
theorem rows036 : run test 42272 8 = true := by decide +kernel
/-- Rows 42280 to 42287. -/
theorem rows037 : run test 42280 8 = true := by decide +kernel
/-- Rows 42288 to 42295. -/
theorem rows038 : run test 42288 8 = true := by decide +kernel
/-- Rows 42296 to 42303. -/
theorem rows039 : run test 42296 8 = true := by decide +kernel
/-- Rows 42304 to 42311. -/
theorem rows040 : run test 42304 8 = true := by decide +kernel
/-- Rows 42312 to 42319. -/
theorem rows041 : run test 42312 8 = true := by decide +kernel
/-- Rows 42320 to 42327. -/
theorem rows042 : run test 42320 8 = true := by decide +kernel
/-- Rows 42328 to 42335. -/
theorem rows043 : run test 42328 8 = true := by decide +kernel
/-- Rows 42336 to 42343. -/
theorem rows044 : run test 42336 8 = true := by decide +kernel
/-- Rows 42344 to 42351. -/
theorem rows045 : run test 42344 8 = true := by decide +kernel
/-- Rows 42352 to 42359. -/
theorem rows046 : run test 42352 8 = true := by decide +kernel
/-- Rows 42360 to 42367. -/
theorem rows047 : run test 42360 8 = true := by decide +kernel
/-- Rows 42368 to 42375. -/
theorem rows048 : run test 42368 8 = true := by decide +kernel
/-- Rows 42376 to 42383. -/
theorem rows049 : run test 42376 8 = true := by decide +kernel
/-- Rows 42384 to 42391. -/
theorem rows050 : run test 42384 8 = true := by decide +kernel
/-- Rows 42392 to 42399. -/
theorem rows051 : run test 42392 8 = true := by decide +kernel
/-- Rows 42400 to 42407. -/
theorem rows052 : run test 42400 8 = true := by decide +kernel
/-- Rows 42408 to 42415. -/
theorem rows053 : run test 42408 8 = true := by decide +kernel
/-- Rows 42416 to 42423. -/
theorem rows054 : run test 42416 8 = true := by decide +kernel
/-- Rows 42424 to 42431. -/
theorem rows055 : run test 42424 8 = true := by decide +kernel
/-- Rows 42432 to 42439. -/
theorem rows056 : run test 42432 8 = true := by decide +kernel
/-- Rows 42440 to 42447. -/
theorem rows057 : run test 42440 8 = true := by decide +kernel
/-- Rows 42448 to 42455. -/
theorem rows058 : run test 42448 8 = true := by decide +kernel
/-- Rows 42456 to 42463. -/
theorem rows059 : run test 42456 8 = true := by decide +kernel
/-- Rows 42464 to 42471. -/
theorem rows060 : run test 42464 8 = true := by decide +kernel
/-- Rows 42472 to 42479. -/
theorem rows061 : run test 42472 8 = true := by decide +kernel
/-- Rows 42480 to 42487. -/
theorem rows062 : run test 42480 8 = true := by decide +kernel
/-- Rows 42488 to 42495. -/
theorem rows063 : run test 42488 8 = true := by decide +kernel
/-- Rows 42496 to 42503. -/
theorem rows064 : run test 42496 8 = true := by decide +kernel
/-- Rows 42504 to 42511. -/
theorem rows065 : run test 42504 8 = true := by decide +kernel
/-- Rows 42512 to 42519. -/
theorem rows066 : run test 42512 8 = true := by decide +kernel
/-- Rows 42520 to 42527. -/
theorem rows067 : run test 42520 8 = true := by decide +kernel
/-- Rows 42528 to 42535. -/
theorem rows068 : run test 42528 8 = true := by decide +kernel
/-- Rows 42536 to 42543. -/
theorem rows069 : run test 42536 8 = true := by decide +kernel
/-- Rows 42544 to 42551. -/
theorem rows070 : run test 42544 8 = true := by decide +kernel
/-- Rows 42552 to 42559. -/
theorem rows071 : run test 42552 8 = true := by decide +kernel
/-- Rows 42560 to 42567. -/
theorem rows072 : run test 42560 8 = true := by decide +kernel
/-- Rows 42568 to 42575. -/
theorem rows073 : run test 42568 8 = true := by decide +kernel
/-- Rows 42576 to 42583. -/
theorem rows074 : run test 42576 8 = true := by decide +kernel
/-- Rows 42584 to 42591. -/
theorem rows075 : run test 42584 8 = true := by decide +kernel
/-- Rows 42592 to 42599. -/
theorem rows076 : run test 42592 8 = true := by decide +kernel
/-- Rows 42600 to 42607. -/
theorem rows077 : run test 42600 8 = true := by decide +kernel
/-- Rows 42608 to 42615. -/
theorem rows078 : run test 42608 8 = true := by decide +kernel
/-- Rows 42616 to 42623. -/
theorem rows079 : run test 42616 8 = true := by decide +kernel
/-- Rows 42624 to 42631. -/
theorem rows080 : run test 42624 8 = true := by decide +kernel
/-- Rows 42632 to 42639. -/
theorem rows081 : run test 42632 8 = true := by decide +kernel
/-- Rows 42640 to 42647. -/
theorem rows082 : run test 42640 8 = true := by decide +kernel
/-- Rows 42648 to 42655. -/
theorem rows083 : run test 42648 8 = true := by decide +kernel
/-- Rows 42656 to 42663. -/
theorem rows084 : run test 42656 8 = true := by decide +kernel
/-- Rows 42664 to 42671. -/
theorem rows085 : run test 42664 8 = true := by decide +kernel
/-- Rows 42672 to 42679. -/
theorem rows086 : run test 42672 8 = true := by decide +kernel
/-- Rows 42680 to 42687. -/
theorem rows087 : run test 42680 8 = true := by decide +kernel
/-- Rows 42688 to 42695. -/
theorem rows088 : run test 42688 8 = true := by decide +kernel
/-- Rows 42696 to 42703. -/
theorem rows089 : run test 42696 8 = true := by decide +kernel
/-- Rows 42704 to 42711. -/
theorem rows090 : run test 42704 8 = true := by decide +kernel
/-- Rows 42712 to 42719. -/
theorem rows091 : run test 42712 8 = true := by decide +kernel
/-- Rows 42720 to 42727. -/
theorem rows092 : run test 42720 8 = true := by decide +kernel
/-- Rows 42728 to 42735. -/
theorem rows093 : run test 42728 8 = true := by decide +kernel
/-- Rows 42736 to 42743. -/
theorem rows094 : run test 42736 8 = true := by decide +kernel
/-- Rows 42744 to 42751. -/
theorem rows095 : run test 42744 8 = true := by decide +kernel
/-- Rows 42752 to 42759. -/
theorem rows096 : run test 42752 8 = true := by decide +kernel
/-- Rows 42760 to 42767. -/
theorem rows097 : run test 42760 8 = true := by decide +kernel
/-- Rows 42768 to 42775. -/
theorem rows098 : run test 42768 8 = true := by decide +kernel
/-- Rows 42776 to 42783. -/
theorem rows099 : run test 42776 8 = true := by decide +kernel
/-- Rows 42784 to 42791. -/
theorem rows100 : run test 42784 8 = true := by decide +kernel
/-- Rows 42792 to 42799. -/
theorem rows101 : run test 42792 8 = true := by decide +kernel
/-- Rows 42800 to 42807. -/
theorem rows102 : run test 42800 8 = true := by decide +kernel
/-- Rows 42808 to 42815. -/
theorem rows103 : run test 42808 8 = true := by decide +kernel
/-- Rows 42816 to 42823. -/
theorem rows104 : run test 42816 8 = true := by decide +kernel
/-- Rows 42824 to 42831. -/
theorem rows105 : run test 42824 8 = true := by decide +kernel
/-- Rows 42832 to 42839. -/
theorem rows106 : run test 42832 8 = true := by decide +kernel
/-- Rows 42840 to 42847. -/
theorem rows107 : run test 42840 8 = true := by decide +kernel
/-- Rows 42848 to 42855. -/
theorem rows108 : run test 42848 8 = true := by decide +kernel
/-- Rows 42856 to 42863. -/
theorem rows109 : run test 42856 8 = true := by decide +kernel
/-- Rows 42864 to 42871. -/
theorem rows110 : run test 42864 8 = true := by decide +kernel
/-- Rows 42872 to 42879. -/
theorem rows111 : run test 42872 8 = true := by decide +kernel
/-- Rows 42880 to 42887. -/
theorem rows112 : run test 42880 8 = true := by decide +kernel
/-- Rows 42888 to 42895. -/
theorem rows113 : run test 42888 8 = true := by decide +kernel
/-- Rows 42896 to 42903. -/
theorem rows114 : run test 42896 8 = true := by decide +kernel
/-- Rows 42904 to 42911. -/
theorem rows115 : run test 42904 8 = true := by decide +kernel
/-- Rows 42912 to 42919. -/
theorem rows116 : run test 42912 8 = true := by decide +kernel
/-- Rows 42920 to 42927. -/
theorem rows117 : run test 42920 8 = true := by decide +kernel
/-- Rows 42928 to 42935. -/
theorem rows118 : run test 42928 8 = true := by decide +kernel
/-- Rows 42936 to 42943. -/
theorem rows119 : run test 42936 8 = true := by decide +kernel
/-- Rows 42944 to 42951. -/
theorem rows120 : run test 42944 8 = true := by decide +kernel
/-- Rows 42952 to 42959. -/
theorem rows121 : run test 42952 8 = true := by decide +kernel
/-- Rows 42960 to 42967. -/
theorem rows122 : run test 42960 8 = true := by decide +kernel
/-- Rows 42968 to 42975. -/
theorem rows123 : run test 42968 8 = true := by decide +kernel
/-- Rows 42976 to 42983. -/
theorem rows124 : run test 42976 8 = true := by decide +kernel
/-- Rows 42984 to 42991. -/
theorem rows125 : run test 42984 8 = true := by decide +kernel
/-- Rows 42992 to 42999. -/
theorem rows126 : run test 42992 8 = true := by decide +kernel
/-- Rows 43000 to 43007. -/
theorem rows127 : run test 43000 8 = true := by decide +kernel

/-- Rows 41984 to 42111 pass. -/
theorem upto0016 : Upto test 41984 128 :=
  Upto.nil (p := test) (a := 41984) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 41984 to 42239 pass. -/
theorem upto0032 : Upto test 41984 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 41984 to 42367 pass. -/
theorem upto0048 : Upto test 41984 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 41984 to 42495 pass. -/
theorem upto0064 : Upto test 41984 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 41984 to 42623 pass. -/
theorem upto0080 : Upto test 41984 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 41984 to 42751 pass. -/
theorem upto0096 : Upto test 41984 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 41984 to 42879 pass. -/
theorem upto0112 : Upto test 41984 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 41984 to 43007 pass. -/
theorem rows : Upto test 41984 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part041
