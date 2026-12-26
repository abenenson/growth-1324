import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part001
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part001
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part004
import Growth1324.Upper.Data.Rows.Outputs.Part017
import Growth1324.Upper.Data.Rows.Outputs.Part018
import Growth1324.Upper.Data.Rows.Outputs.Part021
import Growth1324.Upper.Data.Rows.Outputs.Part022
import Growth1324.Upper.Data.Rows.Outputs.Part023
import Growth1324.Upper.Data.Rows.Outputs.Part032
import Growth1324.Upper.Data.Rows.Outputs.Part033

/-! Rows 39936 to 40959 of the row test, window 39 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part039` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part039
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[10,11,43,44,51,52,55,56,155,156,157,158,159],[39],[1,5,6,7,19,20],
    [339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,1391,1392,1393,1394,1395,1396,
    1397,1398,1399,1400,1401,1402,1403,1404,1405,1406,1407,1408,1409,1653,1654,1655,1656,1657,1658,1659,1660,1661,
    1663,1664,1665,1666,1667,1668,1669,1671,1790,1797,1819,2569,2570,2571,2572,2573,2574,2575,2576,2577,2578,2579,
    2580,2581,2582,2583,2584,2585,2586,2587,2588,2589],[1,6,7,19,20],[98,191,193],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 55 (.fork 44 (.fork 11 (.fork 10 (.one 10 Edges.chunk00010) (.one 11
    Edges.chunk00011)) (.fork 43 (.one 43 Edges.chunk00043) (.one 44 Edges.chunk00044))) (.fork 52 (.fork 51 (.one 51
    Edges.chunk00051) (.one 52 Edges.chunk00052)) (.one 55 Edges.chunk00055))) (.fork 156 (.fork 155 (.fork 56
    (.one 56 Edges.chunk00056) (.one 155 Edges.chunk00155)) (.one 156 Edges.chunk00156)) (.fork 158 (.fork 157
    (.one 157 Edges.chunk00157) (.one 158 Edges.chunk00158)) (.one 159 Edges.chunk00159))))
  gauge := ChunkTree.get (.one 39 Gauges.chunk00039)
  start := ChunkTree.get (.fork 6 (.fork 5 (.fork 1 (.one 1 OutputStarts.chunk00001) (.one 5
    OutputStarts.chunk00005)) (.one 6 OutputStarts.chunk00006)) (.fork 19 (.fork 7 (.one 7 OutputStarts.chunk00007)
    (.one 19 OutputStarts.chunk00019)) (.one 20 OutputStarts.chunk00020)))
  out := ChunkTree.get (.fork 1653 (.fork 358 (.fork 348 (.fork 343 (.fork 341 (.fork 340 (.fork 339 (.one 339
    Outputs.chunk00339) (.one 340 Outputs.chunk00340)) (.one 341 Outputs.chunk00341)) (.fork 342 (.one 342
    Outputs.chunk00342) (.one 343 Outputs.chunk00343))) (.fork 346 (.fork 345 (.fork 344 (.one 344
    Outputs.chunk00344) (.one 345 Outputs.chunk00345)) (.one 346 Outputs.chunk00346)) (.fork 347 (.one 347
    Outputs.chunk00347) (.one 348 Outputs.chunk00348)))) (.fork 353 (.fork 351 (.fork 350 (.fork 349 (.one 349
    Outputs.chunk00349) (.one 350 Outputs.chunk00350)) (.one 351 Outputs.chunk00351)) (.fork 352 (.one 352
    Outputs.chunk00352) (.one 353 Outputs.chunk00353))) (.fork 356 (.fork 355 (.fork 354 (.one 354
    Outputs.chunk00354) (.one 355 Outputs.chunk00355)) (.one 356 Outputs.chunk00356)) (.fork 357 (.one 357
    Outputs.chunk00357) (.one 358 Outputs.chunk00358))))) (.fork 1400 (.fork 1395 (.fork 1393 (.fork 1392 (.fork 1391
    (.one 1391 Outputs.chunk01391) (.one 1392 Outputs.chunk01392)) (.one 1393 Outputs.chunk01393)) (.fork 1394
    (.one 1394 Outputs.chunk01394) (.one 1395 Outputs.chunk01395))) (.fork 1398 (.fork 1397 (.fork 1396 (.one 1396
    Outputs.chunk01396) (.one 1397 Outputs.chunk01397)) (.one 1398 Outputs.chunk01398)) (.fork 1399 (.one 1399
    Outputs.chunk01399) (.one 1400 Outputs.chunk01400)))) (.fork 1405 (.fork 1403 (.fork 1402 (.fork 1401 (.one 1401
    Outputs.chunk01401) (.one 1402 Outputs.chunk01402)) (.one 1403 Outputs.chunk01403)) (.fork 1404 (.one 1404
    Outputs.chunk01404) (.one 1405 Outputs.chunk01405))) (.fork 1408 (.fork 1407 (.fork 1406 (.one 1406
    Outputs.chunk01406) (.one 1407 Outputs.chunk01407)) (.one 1408 Outputs.chunk01408)) (.fork 1409 (.one 1409
    Outputs.chunk01409) (.one 1653 Outputs.chunk01653)))))) (.fork 2569 (.fork 1664 (.fork 1658 (.fork 1656
    (.fork 1655 (.fork 1654 (.one 1654 Outputs.chunk01654) (.one 1655 Outputs.chunk01655)) (.one 1656
    Outputs.chunk01656)) (.fork 1657 (.one 1657 Outputs.chunk01657) (.one 1658 Outputs.chunk01658))) (.fork 1661
    (.fork 1660 (.fork 1659 (.one 1659 Outputs.chunk01659) (.one 1660 Outputs.chunk01660)) (.one 1661
    Outputs.chunk01661)) (.fork 1663 (.one 1663 Outputs.chunk01663) (.one 1664 Outputs.chunk01664)))) (.fork 1669
    (.fork 1667 (.fork 1666 (.fork 1665 (.one 1665 Outputs.chunk01665) (.one 1666 Outputs.chunk01666)) (.one 1667
    Outputs.chunk01667)) (.fork 1668 (.one 1668 Outputs.chunk01668) (.one 1669 Outputs.chunk01669))) (.fork 1797
    (.fork 1790 (.fork 1671 (.one 1671 Outputs.chunk01671) (.one 1790 Outputs.chunk01790)) (.one 1797
    Outputs.chunk01797)) (.fork 1819 (.one 1819 Outputs.chunk01819) (.one 2569 Outputs.chunk02569))))) (.fork 2579
    (.fork 2574 (.fork 2572 (.fork 2571 (.fork 2570 (.one 2570 Outputs.chunk02570) (.one 2571 Outputs.chunk02571))
    (.one 2572 Outputs.chunk02572)) (.fork 2573 (.one 2573 Outputs.chunk02573) (.one 2574 Outputs.chunk02574)))
    (.fork 2577 (.fork 2576 (.fork 2575 (.one 2575 Outputs.chunk02575) (.one 2576 Outputs.chunk02576)) (.one 2577
    Outputs.chunk02577)) (.fork 2578 (.one 2578 Outputs.chunk02578) (.one 2579 Outputs.chunk02579)))) (.fork 2584
    (.fork 2582 (.fork 2581 (.fork 2580 (.one 2580 Outputs.chunk02580) (.one 2581 Outputs.chunk02581)) (.one 2582
    Outputs.chunk02582)) (.fork 2583 (.one 2583 Outputs.chunk02583) (.one 2584 Outputs.chunk02584))) (.fork 2587
    (.fork 2586 (.fork 2585 (.one 2585 Outputs.chunk02585) (.one 2586 Outputs.chunk02586)) (.one 2587
    Outputs.chunk02587)) (.fork 2588 (.one 2588 Outputs.chunk02588) (.one 2589 Outputs.chunk02589)))))))
  cstart := ChunkTree.get (.fork 7 (.fork 6 (.fork 1 (.one 1 CopyStarts.chunk00001) (.one 6 CopyStarts.chunk00006))
    (.one 7 CopyStarts.chunk00007)) (.fork 19 (.one 19 CopyStarts.chunk00019) (.one 20 CopyStarts.chunk00020)))
  copy := ChunkTree.get (.fork 191 (.fork 98 (.one 98 Copies.chunk00098) (.one 191 Copies.chunk00191)) (.one 193
    Copies.chunk00193))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 39936 to 39943. -/
theorem rows000 : run test 39936 8 = true := by decide +kernel
/-- Rows 39944 to 39951. -/
theorem rows001 : run test 39944 8 = true := by decide +kernel
/-- Rows 39952 to 39959. -/
theorem rows002 : run test 39952 8 = true := by decide +kernel
/-- Rows 39960 to 39967. -/
theorem rows003 : run test 39960 8 = true := by decide +kernel
/-- Rows 39968 to 39975. -/
theorem rows004 : run test 39968 8 = true := by decide +kernel
/-- Rows 39976 to 39983. -/
theorem rows005 : run test 39976 8 = true := by decide +kernel
/-- Rows 39984 to 39991. -/
theorem rows006 : run test 39984 8 = true := by decide +kernel
/-- Rows 39992 to 39999. -/
theorem rows007 : run test 39992 8 = true := by decide +kernel
/-- Rows 40000 to 40007. -/
theorem rows008 : run test 40000 8 = true := by decide +kernel
/-- Rows 40008 to 40015. -/
theorem rows009 : run test 40008 8 = true := by decide +kernel
/-- Rows 40016 to 40023. -/
theorem rows010 : run test 40016 8 = true := by decide +kernel
/-- Rows 40024 to 40031. -/
theorem rows011 : run test 40024 8 = true := by decide +kernel
/-- Rows 40032 to 40039. -/
theorem rows012 : run test 40032 8 = true := by decide +kernel
/-- Rows 40040 to 40047. -/
theorem rows013 : run test 40040 8 = true := by decide +kernel
/-- Rows 40048 to 40055. -/
theorem rows014 : run test 40048 8 = true := by decide +kernel
/-- Rows 40056 to 40063. -/
theorem rows015 : run test 40056 8 = true := by decide +kernel
/-- Rows 40064 to 40071. -/
theorem rows016 : run test 40064 8 = true := by decide +kernel
/-- Rows 40072 to 40079. -/
theorem rows017 : run test 40072 8 = true := by decide +kernel
/-- Rows 40080 to 40087. -/
theorem rows018 : run test 40080 8 = true := by decide +kernel
/-- Rows 40088 to 40095. -/
theorem rows019 : run test 40088 8 = true := by decide +kernel
/-- Rows 40096 to 40103. -/
theorem rows020 : run test 40096 8 = true := by decide +kernel
/-- Rows 40104 to 40111. -/
theorem rows021 : run test 40104 8 = true := by decide +kernel
/-- Rows 40112 to 40119. -/
theorem rows022 : run test 40112 8 = true := by decide +kernel
/-- Rows 40120 to 40127. -/
theorem rows023 : run test 40120 8 = true := by decide +kernel
/-- Rows 40128 to 40135. -/
theorem rows024 : run test 40128 8 = true := by decide +kernel
/-- Rows 40136 to 40143. -/
theorem rows025 : run test 40136 8 = true := by decide +kernel
/-- Rows 40144 to 40151. -/
theorem rows026 : run test 40144 8 = true := by decide +kernel
/-- Rows 40152 to 40159. -/
theorem rows027 : run test 40152 8 = true := by decide +kernel
/-- Rows 40160 to 40167. -/
theorem rows028 : run test 40160 8 = true := by decide +kernel
/-- Rows 40168 to 40175. -/
theorem rows029 : run test 40168 8 = true := by decide +kernel
/-- Rows 40176 to 40183. -/
theorem rows030 : run test 40176 8 = true := by decide +kernel
/-- Rows 40184 to 40191. -/
theorem rows031 : run test 40184 8 = true := by decide +kernel
/-- Rows 40192 to 40199. -/
theorem rows032 : run test 40192 8 = true := by decide +kernel
/-- Rows 40200 to 40207. -/
theorem rows033 : run test 40200 8 = true := by decide +kernel
/-- Rows 40208 to 40215. -/
theorem rows034 : run test 40208 8 = true := by decide +kernel
/-- Rows 40216 to 40223. -/
theorem rows035 : run test 40216 8 = true := by decide +kernel
/-- Rows 40224 to 40231. -/
theorem rows036 : run test 40224 8 = true := by decide +kernel
/-- Rows 40232 to 40239. -/
theorem rows037 : run test 40232 8 = true := by decide +kernel
/-- Rows 40240 to 40247. -/
theorem rows038 : run test 40240 8 = true := by decide +kernel
/-- Rows 40248 to 40255. -/
theorem rows039 : run test 40248 8 = true := by decide +kernel
/-- Rows 40256 to 40263. -/
theorem rows040 : run test 40256 8 = true := by decide +kernel
/-- Rows 40264 to 40271. -/
theorem rows041 : run test 40264 8 = true := by decide +kernel
/-- Rows 40272 to 40279. -/
theorem rows042 : run test 40272 8 = true := by decide +kernel
/-- Rows 40280 to 40287. -/
theorem rows043 : run test 40280 8 = true := by decide +kernel
/-- Rows 40288 to 40295. -/
theorem rows044 : run test 40288 8 = true := by decide +kernel
/-- Rows 40296 to 40303. -/
theorem rows045 : run test 40296 8 = true := by decide +kernel
/-- Rows 40304 to 40311. -/
theorem rows046 : run test 40304 8 = true := by decide +kernel
/-- Rows 40312 to 40319. -/
theorem rows047 : run test 40312 8 = true := by decide +kernel
/-- Rows 40320 to 40327. -/
theorem rows048 : run test 40320 8 = true := by decide +kernel
/-- Rows 40328 to 40335. -/
theorem rows049 : run test 40328 8 = true := by decide +kernel
/-- Rows 40336 to 40343. -/
theorem rows050 : run test 40336 8 = true := by decide +kernel
/-- Rows 40344 to 40351. -/
theorem rows051 : run test 40344 8 = true := by decide +kernel
/-- Rows 40352 to 40359. -/
theorem rows052 : run test 40352 8 = true := by decide +kernel
/-- Rows 40360 to 40367. -/
theorem rows053 : run test 40360 8 = true := by decide +kernel
/-- Rows 40368 to 40375. -/
theorem rows054 : run test 40368 8 = true := by decide +kernel
/-- Rows 40376 to 40383. -/
theorem rows055 : run test 40376 8 = true := by decide +kernel
/-- Rows 40384 to 40391. -/
theorem rows056 : run test 40384 8 = true := by decide +kernel
/-- Rows 40392 to 40399. -/
theorem rows057 : run test 40392 8 = true := by decide +kernel
/-- Rows 40400 to 40407. -/
theorem rows058 : run test 40400 8 = true := by decide +kernel
/-- Rows 40408 to 40415. -/
theorem rows059 : run test 40408 8 = true := by decide +kernel
/-- Rows 40416 to 40423. -/
theorem rows060 : run test 40416 8 = true := by decide +kernel
/-- Rows 40424 to 40431. -/
theorem rows061 : run test 40424 8 = true := by decide +kernel
/-- Rows 40432 to 40439. -/
theorem rows062 : run test 40432 8 = true := by decide +kernel
/-- Rows 40440 to 40447. -/
theorem rows063 : run test 40440 8 = true := by decide +kernel
/-- Rows 40448 to 40455. -/
theorem rows064 : run test 40448 8 = true := by decide +kernel
/-- Rows 40456 to 40463. -/
theorem rows065 : run test 40456 8 = true := by decide +kernel
/-- Rows 40464 to 40471. -/
theorem rows066 : run test 40464 8 = true := by decide +kernel
/-- Rows 40472 to 40479. -/
theorem rows067 : run test 40472 8 = true := by decide +kernel
/-- Rows 40480 to 40487. -/
theorem rows068 : run test 40480 8 = true := by decide +kernel
/-- Rows 40488 to 40495. -/
theorem rows069 : run test 40488 8 = true := by decide +kernel
/-- Rows 40496 to 40503. -/
theorem rows070 : run test 40496 8 = true := by decide +kernel
/-- Rows 40504 to 40511. -/
theorem rows071 : run test 40504 8 = true := by decide +kernel
/-- Rows 40512 to 40519. -/
theorem rows072 : run test 40512 8 = true := by decide +kernel
/-- Rows 40520 to 40527. -/
theorem rows073 : run test 40520 8 = true := by decide +kernel
/-- Rows 40528 to 40535. -/
theorem rows074 : run test 40528 8 = true := by decide +kernel
/-- Rows 40536 to 40543. -/
theorem rows075 : run test 40536 8 = true := by decide +kernel
/-- Rows 40544 to 40551. -/
theorem rows076 : run test 40544 8 = true := by decide +kernel
/-- Rows 40552 to 40559. -/
theorem rows077 : run test 40552 8 = true := by decide +kernel
/-- Rows 40560 to 40567. -/
theorem rows078 : run test 40560 8 = true := by decide +kernel
/-- Rows 40568 to 40575. -/
theorem rows079 : run test 40568 8 = true := by decide +kernel
/-- Rows 40576 to 40583. -/
theorem rows080 : run test 40576 8 = true := by decide +kernel
/-- Rows 40584 to 40591. -/
theorem rows081 : run test 40584 8 = true := by decide +kernel
/-- Rows 40592 to 40599. -/
theorem rows082 : run test 40592 8 = true := by decide +kernel
/-- Rows 40600 to 40607. -/
theorem rows083 : run test 40600 8 = true := by decide +kernel
/-- Rows 40608 to 40615. -/
theorem rows084 : run test 40608 8 = true := by decide +kernel
/-- Rows 40616 to 40623. -/
theorem rows085 : run test 40616 8 = true := by decide +kernel
/-- Rows 40624 to 40631. -/
theorem rows086 : run test 40624 8 = true := by decide +kernel
/-- Rows 40632 to 40639. -/
theorem rows087 : run test 40632 8 = true := by decide +kernel
/-- Rows 40640 to 40647. -/
theorem rows088 : run test 40640 8 = true := by decide +kernel
/-- Rows 40648 to 40655. -/
theorem rows089 : run test 40648 8 = true := by decide +kernel
/-- Rows 40656 to 40663. -/
theorem rows090 : run test 40656 8 = true := by decide +kernel
/-- Rows 40664 to 40671. -/
theorem rows091 : run test 40664 8 = true := by decide +kernel
/-- Rows 40672 to 40679. -/
theorem rows092 : run test 40672 8 = true := by decide +kernel
/-- Rows 40680 to 40687. -/
theorem rows093 : run test 40680 8 = true := by decide +kernel
/-- Rows 40688 to 40695. -/
theorem rows094 : run test 40688 8 = true := by decide +kernel
/-- Rows 40696 to 40703. -/
theorem rows095 : run test 40696 8 = true := by decide +kernel
/-- Rows 40704 to 40711. -/
theorem rows096 : run test 40704 8 = true := by decide +kernel
/-- Rows 40712 to 40719. -/
theorem rows097 : run test 40712 8 = true := by decide +kernel
/-- Rows 40720 to 40727. -/
theorem rows098 : run test 40720 8 = true := by decide +kernel
/-- Rows 40728 to 40735. -/
theorem rows099 : run test 40728 8 = true := by decide +kernel
/-- Rows 40736 to 40743. -/
theorem rows100 : run test 40736 8 = true := by decide +kernel
/-- Rows 40744 to 40751. -/
theorem rows101 : run test 40744 8 = true := by decide +kernel
/-- Rows 40752 to 40759. -/
theorem rows102 : run test 40752 8 = true := by decide +kernel
/-- Rows 40760 to 40767. -/
theorem rows103 : run test 40760 8 = true := by decide +kernel
/-- Rows 40768 to 40775. -/
theorem rows104 : run test 40768 8 = true := by decide +kernel
/-- Rows 40776 to 40783. -/
theorem rows105 : run test 40776 8 = true := by decide +kernel
/-- Rows 40784 to 40791. -/
theorem rows106 : run test 40784 8 = true := by decide +kernel
/-- Rows 40792 to 40799. -/
theorem rows107 : run test 40792 8 = true := by decide +kernel
/-- Rows 40800 to 40807. -/
theorem rows108 : run test 40800 8 = true := by decide +kernel
/-- Rows 40808 to 40815. -/
theorem rows109 : run test 40808 8 = true := by decide +kernel
/-- Rows 40816 to 40823. -/
theorem rows110 : run test 40816 8 = true := by decide +kernel
/-- Rows 40824 to 40831. -/
theorem rows111 : run test 40824 8 = true := by decide +kernel
/-- Rows 40832 to 40839. -/
theorem rows112 : run test 40832 8 = true := by decide +kernel
/-- Rows 40840 to 40847. -/
theorem rows113 : run test 40840 8 = true := by decide +kernel
/-- Rows 40848 to 40855. -/
theorem rows114 : run test 40848 8 = true := by decide +kernel
/-- Rows 40856 to 40863. -/
theorem rows115 : run test 40856 8 = true := by decide +kernel
/-- Rows 40864 to 40871. -/
theorem rows116 : run test 40864 8 = true := by decide +kernel
/-- Rows 40872 to 40879. -/
theorem rows117 : run test 40872 8 = true := by decide +kernel
/-- Rows 40880 to 40887. -/
theorem rows118 : run test 40880 8 = true := by decide +kernel
/-- Rows 40888 to 40895. -/
theorem rows119 : run test 40888 8 = true := by decide +kernel
/-- Rows 40896 to 40903. -/
theorem rows120 : run test 40896 8 = true := by decide +kernel
/-- Rows 40904 to 40911. -/
theorem rows121 : run test 40904 8 = true := by decide +kernel
/-- Rows 40912 to 40919. -/
theorem rows122 : run test 40912 8 = true := by decide +kernel
/-- Rows 40920 to 40927. -/
theorem rows123 : run test 40920 8 = true := by decide +kernel
/-- Rows 40928 to 40935. -/
theorem rows124 : run test 40928 8 = true := by decide +kernel
/-- Rows 40936 to 40943. -/
theorem rows125 : run test 40936 8 = true := by decide +kernel
/-- Rows 40944 to 40951. -/
theorem rows126 : run test 40944 8 = true := by decide +kernel
/-- Rows 40952 to 40959. -/
theorem rows127 : run test 40952 8 = true := by decide +kernel

/-- Rows 39936 to 40063 pass. -/
theorem upto0016 : Upto test 39936 128 :=
  Upto.nil (p := test) (a := 39936) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 39936 to 40191 pass. -/
theorem upto0032 : Upto test 39936 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 39936 to 40319 pass. -/
theorem upto0048 : Upto test 39936 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 39936 to 40447 pass. -/
theorem upto0064 : Upto test 39936 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 39936 to 40575 pass. -/
theorem upto0080 : Upto test 39936 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 39936 to 40703 pass. -/
theorem upto0096 : Upto test 39936 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 39936 to 40831 pass. -/
theorem upto0112 : Upto test 39936 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 39936 to 40959 pass. -/
theorem rows : Upto test 39936 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part039
