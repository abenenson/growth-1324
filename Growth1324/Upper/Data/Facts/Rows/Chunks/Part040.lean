import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part001
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part004
import Growth1324.Upper.Data.Rows.Outputs.Part018
import Growth1324.Upper.Data.Rows.Outputs.Part021
import Growth1324.Upper.Data.Rows.Outputs.Part023
import Growth1324.Upper.Data.Rows.Outputs.Part033

/-! Rows 40960 to 41983 of the row test, window 40 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part040` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part040
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[11,44,52,56,159,160,161,162,163],[40],[1,5,6,7,19,20],[358,359,360,
    361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,1410,1411,1412,1413,1414,1415,1416,1417,1418,1419,
    1420,1421,1422,1423,1424,1425,1426,1427,1428,1672,1673,1674,1675,1676,1677,1678,1679,1680,1681,1682,1683,1685,
    1686,1687,1688,1811,1819,2588,2589,2590,2591,2592,2593,2594,2595,2596,2597,2598,2599,2600,2601,2602,2603,2604,
    2605],[6,20],[191],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 159 (.fork 52 (.fork 44 (.fork 11 (.one 11 Edges.chunk00011) (.one 44
    Edges.chunk00044)) (.one 52 Edges.chunk00052)) (.fork 56 (.one 56 Edges.chunk00056) (.one 159 Edges.chunk00159)))
    (.fork 161 (.fork 160 (.one 160 Edges.chunk00160) (.one 161 Edges.chunk00161)) (.fork 162 (.one 162
    Edges.chunk00162) (.one 163 Edges.chunk00163))))
  gauge := ChunkTree.get (.one 40 Gauges.chunk00040)
  start := ChunkTree.get (.fork 6 (.fork 5 (.fork 1 (.one 1 OutputStarts.chunk00001) (.one 5
    OutputStarts.chunk00005)) (.one 6 OutputStarts.chunk00006)) (.fork 19 (.fork 7 (.one 7 OutputStarts.chunk00007)
    (.one 19 OutputStarts.chunk00019)) (.one 20 OutputStarts.chunk00020)))
  out := ChunkTree.get (.fork 1427 (.fork 376 (.fork 367 (.fork 362 (.fork 360 (.fork 359 (.fork 358 (.one 358
    Outputs.chunk00358) (.one 359 Outputs.chunk00359)) (.one 360 Outputs.chunk00360)) (.fork 361 (.one 361
    Outputs.chunk00361) (.one 362 Outputs.chunk00362))) (.fork 365 (.fork 364 (.fork 363 (.one 363
    Outputs.chunk00363) (.one 364 Outputs.chunk00364)) (.one 365 Outputs.chunk00365)) (.fork 366 (.one 366
    Outputs.chunk00366) (.one 367 Outputs.chunk00367)))) (.fork 372 (.fork 370 (.fork 369 (.fork 368 (.one 368
    Outputs.chunk00368) (.one 369 Outputs.chunk00369)) (.one 370 Outputs.chunk00370)) (.fork 371 (.one 371
    Outputs.chunk00371) (.one 372 Outputs.chunk00372))) (.fork 374 (.fork 373 (.one 373 Outputs.chunk00373) (.one 374
    Outputs.chunk00374)) (.fork 375 (.one 375 Outputs.chunk00375) (.one 376 Outputs.chunk00376))))) (.fork 1418
    (.fork 1414 (.fork 1412 (.fork 1411 (.fork 1410 (.one 1410 Outputs.chunk01410) (.one 1411 Outputs.chunk01411))
    (.one 1412 Outputs.chunk01412)) (.fork 1413 (.one 1413 Outputs.chunk01413) (.one 1414 Outputs.chunk01414)))
    (.fork 1416 (.fork 1415 (.one 1415 Outputs.chunk01415) (.one 1416 Outputs.chunk01416)) (.fork 1417 (.one 1417
    Outputs.chunk01417) (.one 1418 Outputs.chunk01418)))) (.fork 1423 (.fork 1421 (.fork 1420 (.fork 1419 (.one 1419
    Outputs.chunk01419) (.one 1420 Outputs.chunk01420)) (.one 1421 Outputs.chunk01421)) (.fork 1422 (.one 1422
    Outputs.chunk01422) (.one 1423 Outputs.chunk01423))) (.fork 1425 (.fork 1424 (.one 1424 Outputs.chunk01424)
    (.one 1425 Outputs.chunk01425)) (.fork 1426 (.one 1426 Outputs.chunk01426) (.one 1427 Outputs.chunk01427))))))
    (.fork 1819 (.fork 1680 (.fork 1675 (.fork 1673 (.fork 1672 (.fork 1428 (.one 1428 Outputs.chunk01428) (.one 1672
    Outputs.chunk01672)) (.one 1673 Outputs.chunk01673)) (.fork 1674 (.one 1674 Outputs.chunk01674) (.one 1675
    Outputs.chunk01675))) (.fork 1678 (.fork 1677 (.fork 1676 (.one 1676 Outputs.chunk01676) (.one 1677
    Outputs.chunk01677)) (.one 1678 Outputs.chunk01678)) (.fork 1679 (.one 1679 Outputs.chunk01679) (.one 1680
    Outputs.chunk01680)))) (.fork 1686 (.fork 1683 (.fork 1682 (.fork 1681 (.one 1681 Outputs.chunk01681) (.one 1682
    Outputs.chunk01682)) (.one 1683 Outputs.chunk01683)) (.fork 1685 (.one 1685 Outputs.chunk01685) (.one 1686
    Outputs.chunk01686))) (.fork 1688 (.fork 1687 (.one 1687 Outputs.chunk01687) (.one 1688 Outputs.chunk01688))
    (.fork 1811 (.one 1811 Outputs.chunk01811) (.one 1819 Outputs.chunk01819))))) (.fork 2596 (.fork 2592 (.fork 2590
    (.fork 2589 (.fork 2588 (.one 2588 Outputs.chunk02588) (.one 2589 Outputs.chunk02589)) (.one 2590
    Outputs.chunk02590)) (.fork 2591 (.one 2591 Outputs.chunk02591) (.one 2592 Outputs.chunk02592))) (.fork 2594
    (.fork 2593 (.one 2593 Outputs.chunk02593) (.one 2594 Outputs.chunk02594)) (.fork 2595 (.one 2595
    Outputs.chunk02595) (.one 2596 Outputs.chunk02596)))) (.fork 2601 (.fork 2599 (.fork 2598 (.fork 2597 (.one 2597
    Outputs.chunk02597) (.one 2598 Outputs.chunk02598)) (.one 2599 Outputs.chunk02599)) (.fork 2600 (.one 2600
    Outputs.chunk02600) (.one 2601 Outputs.chunk02601))) (.fork 2603 (.fork 2602 (.one 2602 Outputs.chunk02602)
    (.one 2603 Outputs.chunk02603)) (.fork 2604 (.one 2604 Outputs.chunk02604) (.one 2605 Outputs.chunk02605)))))))
  cstart := ChunkTree.get (.fork 6 (.one 6 CopyStarts.chunk00006) (.one 20 CopyStarts.chunk00020))
  copy := ChunkTree.get (.one 191 Copies.chunk00191)
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 40960 to 40967. -/
theorem rows000 : run test 40960 8 = true := by decide +kernel
/-- Rows 40968 to 40975. -/
theorem rows001 : run test 40968 8 = true := by decide +kernel
/-- Rows 40976 to 40983. -/
theorem rows002 : run test 40976 8 = true := by decide +kernel
/-- Rows 40984 to 40991. -/
theorem rows003 : run test 40984 8 = true := by decide +kernel
/-- Rows 40992 to 40999. -/
theorem rows004 : run test 40992 8 = true := by decide +kernel
/-- Rows 41000 to 41007. -/
theorem rows005 : run test 41000 8 = true := by decide +kernel
/-- Rows 41008 to 41015. -/
theorem rows006 : run test 41008 8 = true := by decide +kernel
/-- Rows 41016 to 41023. -/
theorem rows007 : run test 41016 8 = true := by decide +kernel
/-- Rows 41024 to 41031. -/
theorem rows008 : run test 41024 8 = true := by decide +kernel
/-- Rows 41032 to 41039. -/
theorem rows009 : run test 41032 8 = true := by decide +kernel
/-- Rows 41040 to 41047. -/
theorem rows010 : run test 41040 8 = true := by decide +kernel
/-- Rows 41048 to 41055. -/
theorem rows011 : run test 41048 8 = true := by decide +kernel
/-- Rows 41056 to 41063. -/
theorem rows012 : run test 41056 8 = true := by decide +kernel
/-- Rows 41064 to 41071. -/
theorem rows013 : run test 41064 8 = true := by decide +kernel
/-- Rows 41072 to 41079. -/
theorem rows014 : run test 41072 8 = true := by decide +kernel
/-- Rows 41080 to 41087. -/
theorem rows015 : run test 41080 8 = true := by decide +kernel
/-- Rows 41088 to 41095. -/
theorem rows016 : run test 41088 8 = true := by decide +kernel
/-- Rows 41096 to 41103. -/
theorem rows017 : run test 41096 8 = true := by decide +kernel
/-- Rows 41104 to 41111. -/
theorem rows018 : run test 41104 8 = true := by decide +kernel
/-- Rows 41112 to 41119. -/
theorem rows019 : run test 41112 8 = true := by decide +kernel
/-- Rows 41120 to 41127. -/
theorem rows020 : run test 41120 8 = true := by decide +kernel
/-- Rows 41128 to 41135. -/
theorem rows021 : run test 41128 8 = true := by decide +kernel
/-- Rows 41136 to 41143. -/
theorem rows022 : run test 41136 8 = true := by decide +kernel
/-- Rows 41144 to 41151. -/
theorem rows023 : run test 41144 8 = true := by decide +kernel
/-- Rows 41152 to 41159. -/
theorem rows024 : run test 41152 8 = true := by decide +kernel
/-- Rows 41160 to 41167. -/
theorem rows025 : run test 41160 8 = true := by decide +kernel
/-- Rows 41168 to 41175. -/
theorem rows026 : run test 41168 8 = true := by decide +kernel
/-- Rows 41176 to 41183. -/
theorem rows027 : run test 41176 8 = true := by decide +kernel
/-- Rows 41184 to 41191. -/
theorem rows028 : run test 41184 8 = true := by decide +kernel
/-- Rows 41192 to 41199. -/
theorem rows029 : run test 41192 8 = true := by decide +kernel
/-- Rows 41200 to 41207. -/
theorem rows030 : run test 41200 8 = true := by decide +kernel
/-- Rows 41208 to 41215. -/
theorem rows031 : run test 41208 8 = true := by decide +kernel
/-- Rows 41216 to 41223. -/
theorem rows032 : run test 41216 8 = true := by decide +kernel
/-- Rows 41224 to 41231. -/
theorem rows033 : run test 41224 8 = true := by decide +kernel
/-- Rows 41232 to 41239. -/
theorem rows034 : run test 41232 8 = true := by decide +kernel
/-- Rows 41240 to 41247. -/
theorem rows035 : run test 41240 8 = true := by decide +kernel
/-- Rows 41248 to 41255. -/
theorem rows036 : run test 41248 8 = true := by decide +kernel
/-- Rows 41256 to 41263. -/
theorem rows037 : run test 41256 8 = true := by decide +kernel
/-- Rows 41264 to 41271. -/
theorem rows038 : run test 41264 8 = true := by decide +kernel
/-- Rows 41272 to 41279. -/
theorem rows039 : run test 41272 8 = true := by decide +kernel
/-- Rows 41280 to 41287. -/
theorem rows040 : run test 41280 8 = true := by decide +kernel
/-- Rows 41288 to 41295. -/
theorem rows041 : run test 41288 8 = true := by decide +kernel
/-- Rows 41296 to 41303. -/
theorem rows042 : run test 41296 8 = true := by decide +kernel
/-- Rows 41304 to 41311. -/
theorem rows043 : run test 41304 8 = true := by decide +kernel
/-- Rows 41312 to 41319. -/
theorem rows044 : run test 41312 8 = true := by decide +kernel
/-- Rows 41320 to 41327. -/
theorem rows045 : run test 41320 8 = true := by decide +kernel
/-- Rows 41328 to 41335. -/
theorem rows046 : run test 41328 8 = true := by decide +kernel
/-- Rows 41336 to 41343. -/
theorem rows047 : run test 41336 8 = true := by decide +kernel
/-- Rows 41344 to 41351. -/
theorem rows048 : run test 41344 8 = true := by decide +kernel
/-- Rows 41352 to 41359. -/
theorem rows049 : run test 41352 8 = true := by decide +kernel
/-- Rows 41360 to 41367. -/
theorem rows050 : run test 41360 8 = true := by decide +kernel
/-- Rows 41368 to 41375. -/
theorem rows051 : run test 41368 8 = true := by decide +kernel
/-- Rows 41376 to 41383. -/
theorem rows052 : run test 41376 8 = true := by decide +kernel
/-- Rows 41384 to 41391. -/
theorem rows053 : run test 41384 8 = true := by decide +kernel
/-- Rows 41392 to 41399. -/
theorem rows054 : run test 41392 8 = true := by decide +kernel
/-- Rows 41400 to 41407. -/
theorem rows055 : run test 41400 8 = true := by decide +kernel
/-- Rows 41408 to 41415. -/
theorem rows056 : run test 41408 8 = true := by decide +kernel
/-- Rows 41416 to 41423. -/
theorem rows057 : run test 41416 8 = true := by decide +kernel
/-- Rows 41424 to 41431. -/
theorem rows058 : run test 41424 8 = true := by decide +kernel
/-- Rows 41432 to 41439. -/
theorem rows059 : run test 41432 8 = true := by decide +kernel
/-- Rows 41440 to 41447. -/
theorem rows060 : run test 41440 8 = true := by decide +kernel
/-- Rows 41448 to 41455. -/
theorem rows061 : run test 41448 8 = true := by decide +kernel
/-- Rows 41456 to 41463. -/
theorem rows062 : run test 41456 8 = true := by decide +kernel
/-- Rows 41464 to 41471. -/
theorem rows063 : run test 41464 8 = true := by decide +kernel
/-- Rows 41472 to 41479. -/
theorem rows064 : run test 41472 8 = true := by decide +kernel
/-- Rows 41480 to 41487. -/
theorem rows065 : run test 41480 8 = true := by decide +kernel
/-- Rows 41488 to 41495. -/
theorem rows066 : run test 41488 8 = true := by decide +kernel
/-- Rows 41496 to 41503. -/
theorem rows067 : run test 41496 8 = true := by decide +kernel
/-- Rows 41504 to 41511. -/
theorem rows068 : run test 41504 8 = true := by decide +kernel
/-- Rows 41512 to 41519. -/
theorem rows069 : run test 41512 8 = true := by decide +kernel
/-- Rows 41520 to 41527. -/
theorem rows070 : run test 41520 8 = true := by decide +kernel
/-- Rows 41528 to 41535. -/
theorem rows071 : run test 41528 8 = true := by decide +kernel
/-- Rows 41536 to 41543. -/
theorem rows072 : run test 41536 8 = true := by decide +kernel
/-- Rows 41544 to 41551. -/
theorem rows073 : run test 41544 8 = true := by decide +kernel
/-- Rows 41552 to 41559. -/
theorem rows074 : run test 41552 8 = true := by decide +kernel
/-- Rows 41560 to 41567. -/
theorem rows075 : run test 41560 8 = true := by decide +kernel
/-- Rows 41568 to 41575. -/
theorem rows076 : run test 41568 8 = true := by decide +kernel
/-- Rows 41576 to 41583. -/
theorem rows077 : run test 41576 8 = true := by decide +kernel
/-- Rows 41584 to 41591. -/
theorem rows078 : run test 41584 8 = true := by decide +kernel
/-- Rows 41592 to 41599. -/
theorem rows079 : run test 41592 8 = true := by decide +kernel
/-- Rows 41600 to 41607. -/
theorem rows080 : run test 41600 8 = true := by decide +kernel
/-- Rows 41608 to 41615. -/
theorem rows081 : run test 41608 8 = true := by decide +kernel
/-- Rows 41616 to 41623. -/
theorem rows082 : run test 41616 8 = true := by decide +kernel
/-- Rows 41624 to 41631. -/
theorem rows083 : run test 41624 8 = true := by decide +kernel
/-- Rows 41632 to 41639. -/
theorem rows084 : run test 41632 8 = true := by decide +kernel
/-- Rows 41640 to 41647. -/
theorem rows085 : run test 41640 8 = true := by decide +kernel
/-- Rows 41648 to 41655. -/
theorem rows086 : run test 41648 8 = true := by decide +kernel
/-- Rows 41656 to 41663. -/
theorem rows087 : run test 41656 8 = true := by decide +kernel
/-- Rows 41664 to 41671. -/
theorem rows088 : run test 41664 8 = true := by decide +kernel
/-- Rows 41672 to 41679. -/
theorem rows089 : run test 41672 8 = true := by decide +kernel
/-- Rows 41680 to 41687. -/
theorem rows090 : run test 41680 8 = true := by decide +kernel
/-- Rows 41688 to 41695. -/
theorem rows091 : run test 41688 8 = true := by decide +kernel
/-- Rows 41696 to 41703. -/
theorem rows092 : run test 41696 8 = true := by decide +kernel
/-- Rows 41704 to 41711. -/
theorem rows093 : run test 41704 8 = true := by decide +kernel
/-- Rows 41712 to 41719. -/
theorem rows094 : run test 41712 8 = true := by decide +kernel
/-- Rows 41720 to 41727. -/
theorem rows095 : run test 41720 8 = true := by decide +kernel
/-- Rows 41728 to 41735. -/
theorem rows096 : run test 41728 8 = true := by decide +kernel
/-- Rows 41736 to 41743. -/
theorem rows097 : run test 41736 8 = true := by decide +kernel
/-- Rows 41744 to 41751. -/
theorem rows098 : run test 41744 8 = true := by decide +kernel
/-- Rows 41752 to 41759. -/
theorem rows099 : run test 41752 8 = true := by decide +kernel
/-- Rows 41760 to 41767. -/
theorem rows100 : run test 41760 8 = true := by decide +kernel
/-- Rows 41768 to 41775. -/
theorem rows101 : run test 41768 8 = true := by decide +kernel
/-- Rows 41776 to 41783. -/
theorem rows102 : run test 41776 8 = true := by decide +kernel
/-- Rows 41784 to 41791. -/
theorem rows103 : run test 41784 8 = true := by decide +kernel
/-- Rows 41792 to 41799. -/
theorem rows104 : run test 41792 8 = true := by decide +kernel
/-- Rows 41800 to 41807. -/
theorem rows105 : run test 41800 8 = true := by decide +kernel
/-- Rows 41808 to 41815. -/
theorem rows106 : run test 41808 8 = true := by decide +kernel
/-- Rows 41816 to 41823. -/
theorem rows107 : run test 41816 8 = true := by decide +kernel
/-- Rows 41824 to 41831. -/
theorem rows108 : run test 41824 8 = true := by decide +kernel
/-- Rows 41832 to 41839. -/
theorem rows109 : run test 41832 8 = true := by decide +kernel
/-- Rows 41840 to 41847. -/
theorem rows110 : run test 41840 8 = true := by decide +kernel
/-- Rows 41848 to 41855. -/
theorem rows111 : run test 41848 8 = true := by decide +kernel
/-- Rows 41856 to 41863. -/
theorem rows112 : run test 41856 8 = true := by decide +kernel
/-- Rows 41864 to 41871. -/
theorem rows113 : run test 41864 8 = true := by decide +kernel
/-- Rows 41872 to 41879. -/
theorem rows114 : run test 41872 8 = true := by decide +kernel
/-- Rows 41880 to 41887. -/
theorem rows115 : run test 41880 8 = true := by decide +kernel
/-- Rows 41888 to 41895. -/
theorem rows116 : run test 41888 8 = true := by decide +kernel
/-- Rows 41896 to 41903. -/
theorem rows117 : run test 41896 8 = true := by decide +kernel
/-- Rows 41904 to 41911. -/
theorem rows118 : run test 41904 8 = true := by decide +kernel
/-- Rows 41912 to 41919. -/
theorem rows119 : run test 41912 8 = true := by decide +kernel
/-- Rows 41920 to 41927. -/
theorem rows120 : run test 41920 8 = true := by decide +kernel
/-- Rows 41928 to 41935. -/
theorem rows121 : run test 41928 8 = true := by decide +kernel
/-- Rows 41936 to 41943. -/
theorem rows122 : run test 41936 8 = true := by decide +kernel
/-- Rows 41944 to 41951. -/
theorem rows123 : run test 41944 8 = true := by decide +kernel
/-- Rows 41952 to 41959. -/
theorem rows124 : run test 41952 8 = true := by decide +kernel
/-- Rows 41960 to 41967. -/
theorem rows125 : run test 41960 8 = true := by decide +kernel
/-- Rows 41968 to 41975. -/
theorem rows126 : run test 41968 8 = true := by decide +kernel
/-- Rows 41976 to 41983. -/
theorem rows127 : run test 41976 8 = true := by decide +kernel

/-- Rows 40960 to 41087 pass. -/
theorem upto0016 : Upto test 40960 128 :=
  Upto.nil (p := test) (a := 40960) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 40960 to 41215 pass. -/
theorem upto0032 : Upto test 40960 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 40960 to 41343 pass. -/
theorem upto0048 : Upto test 40960 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 40960 to 41471 pass. -/
theorem upto0064 : Upto test 40960 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 40960 to 41599 pass. -/
theorem upto0080 : Upto test 40960 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 40960 to 41727 pass. -/
theorem upto0096 : Upto test 40960 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 40960 to 41855 pass. -/
theorem upto0112 : Upto test 40960 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 40960 to 41983 pass. -/
theorem rows : Upto test 40960 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part040
