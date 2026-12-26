import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part001
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part003
import Growth1324.Upper.Data.Rows.Outputs.Part016
import Growth1324.Upper.Data.Rows.Outputs.Part017
import Growth1324.Upper.Data.Rows.Outputs.Part021
import Growth1324.Upper.Data.Rows.Outputs.Part022
import Growth1324.Upper.Data.Rows.Outputs.Part032

/-! Rows 35840 to 36863 of the row test, window 35 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part035` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part035
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[7,8,40,41,51,52,53,138,139,140,141,142,143],[35],[0,1,5,6,17,18],
    [254,255,256,261,262,263,264,265,266,267,268,271,272,273,274,275,276,277,278,279,1306,1307,1313,1314,1315,1316,
    1317,1318,1319,1322,1323,1324,1325,1326,1327,1328,1329,1330,1331,1639,1640,1641,1642,1643,1644,1645,1646,1647,
    1648,1649,1650,1651,1652,1653,1654,1655,1656,1657,1658,1659,1660,1661,1662,1663,1664,1665,1666,1667,1668,1669,
    1671,1672,1673,1674,1675,1676,1677,1678,1679,1680,1681,1682,1683,1690,1697,1719,2505,2506,2507,2508,2509,2510,
    2511,2512,2513,2514,2515,2516,2517,2518,2519,2520,2521,2522,2523,2524,2525],[6,17,18],[191,192],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 53 (.fork 41 (.fork 8 (.fork 7 (.one 7 Edges.chunk00007) (.one 8 Edges.chunk00008))
    (.fork 40 (.one 40 Edges.chunk00040) (.one 41 Edges.chunk00041))) (.fork 52 (.fork 51 (.one 51 Edges.chunk00051)
    (.one 52 Edges.chunk00052)) (.one 53 Edges.chunk00053))) (.fork 140 (.fork 139 (.fork 138 (.one 138
    Edges.chunk00138) (.one 139 Edges.chunk00139)) (.one 140 Edges.chunk00140)) (.fork 142 (.fork 141 (.one 141
    Edges.chunk00141) (.one 142 Edges.chunk00142)) (.one 143 Edges.chunk00143))))
  gauge := ChunkTree.get (.one 35 Gauges.chunk00035)
  start := ChunkTree.get (.fork 5 (.fork 1 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 1
    OutputStarts.chunk00001)) (.one 5 OutputStarts.chunk00005)) (.fork 17 (.fork 6 (.one 6 OutputStarts.chunk00006)
    (.one 17 OutputStarts.chunk00017)) (.one 18 OutputStarts.chunk00018)))
  out := ChunkTree.get (.fork 1653 (.fork 1317 (.fork 273 (.fork 264 (.fork 261 (.fork 255 (.fork 254 (.one 254
    Outputs.chunk00254) (.one 255 Outputs.chunk00255)) (.fork 256 (.one 256 Outputs.chunk00256) (.one 261
    Outputs.chunk00261))) (.fork 263 (.fork 262 (.one 262 Outputs.chunk00262) (.one 263 Outputs.chunk00263))
    (.one 264 Outputs.chunk00264))) (.fork 268 (.fork 266 (.fork 265 (.one 265 Outputs.chunk00265) (.one 266
    Outputs.chunk00266)) (.fork 267 (.one 267 Outputs.chunk00267) (.one 268 Outputs.chunk00268))) (.fork 272
    (.fork 271 (.one 271 Outputs.chunk00271) (.one 272 Outputs.chunk00272)) (.one 273 Outputs.chunk00273))))
    (.fork 1306 (.fork 277 (.fork 275 (.fork 274 (.one 274 Outputs.chunk00274) (.one 275 Outputs.chunk00275))
    (.fork 276 (.one 276 Outputs.chunk00276) (.one 277 Outputs.chunk00277))) (.fork 279 (.fork 278 (.one 278
    Outputs.chunk00278) (.one 279 Outputs.chunk00279)) (.one 1306 Outputs.chunk01306))) (.fork 1314 (.fork 1313
    (.fork 1307 (.one 1307 Outputs.chunk01307) (.one 1313 Outputs.chunk01313)) (.one 1314 Outputs.chunk01314))
    (.fork 1316 (.fork 1315 (.one 1315 Outputs.chunk01315) (.one 1316 Outputs.chunk01316)) (.one 1317
    Outputs.chunk01317))))) (.fork 1640 (.fork 1326 (.fork 1323 (.fork 1319 (.fork 1318 (.one 1318
    Outputs.chunk01318) (.one 1319 Outputs.chunk01319)) (.fork 1322 (.one 1322 Outputs.chunk01322) (.one 1323
    Outputs.chunk01323))) (.fork 1325 (.fork 1324 (.one 1324 Outputs.chunk01324) (.one 1325 Outputs.chunk01325))
    (.one 1326 Outputs.chunk01326))) (.fork 1330 (.fork 1328 (.fork 1327 (.one 1327 Outputs.chunk01327) (.one 1328
    Outputs.chunk01328)) (.fork 1329 (.one 1329 Outputs.chunk01329) (.one 1330 Outputs.chunk01330))) (.fork 1639
    (.fork 1331 (.one 1331 Outputs.chunk01331) (.one 1639 Outputs.chunk01639)) (.one 1640 Outputs.chunk01640))))
    (.fork 1647 (.fork 1644 (.fork 1642 (.fork 1641 (.one 1641 Outputs.chunk01641) (.one 1642 Outputs.chunk01642))
    (.fork 1643 (.one 1643 Outputs.chunk01643) (.one 1644 Outputs.chunk01644))) (.fork 1646 (.fork 1645 (.one 1645
    Outputs.chunk01645) (.one 1646 Outputs.chunk01646)) (.one 1647 Outputs.chunk01647))) (.fork 1650 (.fork 1649
    (.fork 1648 (.one 1648 Outputs.chunk01648) (.one 1649 Outputs.chunk01649)) (.one 1650 Outputs.chunk01650))
    (.fork 1652 (.fork 1651 (.one 1651 Outputs.chunk01651) (.one 1652 Outputs.chunk01652)) (.one 1653
    Outputs.chunk01653)))))) (.fork 1681 (.fork 1667 (.fork 1660 (.fork 1657 (.fork 1655 (.fork 1654 (.one 1654
    Outputs.chunk01654) (.one 1655 Outputs.chunk01655)) (.fork 1656 (.one 1656 Outputs.chunk01656) (.one 1657
    Outputs.chunk01657))) (.fork 1659 (.fork 1658 (.one 1658 Outputs.chunk01658) (.one 1659 Outputs.chunk01659))
    (.one 1660 Outputs.chunk01660))) (.fork 1664 (.fork 1662 (.fork 1661 (.one 1661 Outputs.chunk01661) (.one 1662
    Outputs.chunk01662)) (.fork 1663 (.one 1663 Outputs.chunk01663) (.one 1664 Outputs.chunk01664))) (.fork 1666
    (.fork 1665 (.one 1665 Outputs.chunk01665) (.one 1666 Outputs.chunk01666)) (.one 1667 Outputs.chunk01667))))
    (.fork 1675 (.fork 1672 (.fork 1669 (.fork 1668 (.one 1668 Outputs.chunk01668) (.one 1669 Outputs.chunk01669))
    (.fork 1671 (.one 1671 Outputs.chunk01671) (.one 1672 Outputs.chunk01672))) (.fork 1674 (.fork 1673 (.one 1673
    Outputs.chunk01673) (.one 1674 Outputs.chunk01674)) (.one 1675 Outputs.chunk01675))) (.fork 1678 (.fork 1677
    (.fork 1676 (.one 1676 Outputs.chunk01676) (.one 1677 Outputs.chunk01677)) (.one 1678 Outputs.chunk01678))
    (.fork 1680 (.fork 1679 (.one 1679 Outputs.chunk01679) (.one 1680 Outputs.chunk01680)) (.one 1681
    Outputs.chunk01681))))) (.fork 2512 (.fork 2506 (.fork 1697 (.fork 1683 (.fork 1682 (.one 1682
    Outputs.chunk01682) (.one 1683 Outputs.chunk01683)) (.fork 1690 (.one 1690 Outputs.chunk01690) (.one 1697
    Outputs.chunk01697))) (.fork 2505 (.fork 1719 (.one 1719 Outputs.chunk01719) (.one 2505 Outputs.chunk02505))
    (.one 2506 Outputs.chunk02506))) (.fork 2509 (.fork 2508 (.fork 2507 (.one 2507 Outputs.chunk02507) (.one 2508
    Outputs.chunk02508)) (.one 2509 Outputs.chunk02509)) (.fork 2511 (.fork 2510 (.one 2510 Outputs.chunk02510)
    (.one 2511 Outputs.chunk02511)) (.one 2512 Outputs.chunk02512)))) (.fork 2519 (.fork 2516 (.fork 2514 (.fork 2513
    (.one 2513 Outputs.chunk02513) (.one 2514 Outputs.chunk02514)) (.fork 2515 (.one 2515 Outputs.chunk02515)
    (.one 2516 Outputs.chunk02516))) (.fork 2518 (.fork 2517 (.one 2517 Outputs.chunk02517) (.one 2518
    Outputs.chunk02518)) (.one 2519 Outputs.chunk02519))) (.fork 2522 (.fork 2521 (.fork 2520 (.one 2520
    Outputs.chunk02520) (.one 2521 Outputs.chunk02521)) (.one 2522 Outputs.chunk02522)) (.fork 2524 (.fork 2523
    (.one 2523 Outputs.chunk02523) (.one 2524 Outputs.chunk02524)) (.one 2525 Outputs.chunk02525)))))))
  cstart := ChunkTree.get (.fork 17 (.fork 6 (.one 6 CopyStarts.chunk00006) (.one 17 CopyStarts.chunk00017)) (.one 18
    CopyStarts.chunk00018))
  copy := ChunkTree.get (.fork 191 (.one 191 Copies.chunk00191) (.one 192 Copies.chunk00192))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 35840 to 35847. -/
theorem rows000 : run test 35840 8 = true := by decide +kernel
/-- Rows 35848 to 35855. -/
theorem rows001 : run test 35848 8 = true := by decide +kernel
/-- Rows 35856 to 35863. -/
theorem rows002 : run test 35856 8 = true := by decide +kernel
/-- Rows 35864 to 35871. -/
theorem rows003 : run test 35864 8 = true := by decide +kernel
/-- Rows 35872 to 35879. -/
theorem rows004 : run test 35872 8 = true := by decide +kernel
/-- Rows 35880 to 35887. -/
theorem rows005 : run test 35880 8 = true := by decide +kernel
/-- Rows 35888 to 35895. -/
theorem rows006 : run test 35888 8 = true := by decide +kernel
/-- Rows 35896 to 35903. -/
theorem rows007 : run test 35896 8 = true := by decide +kernel
/-- Rows 35904 to 35911. -/
theorem rows008 : run test 35904 8 = true := by decide +kernel
/-- Rows 35912 to 35919. -/
theorem rows009 : run test 35912 8 = true := by decide +kernel
/-- Rows 35920 to 35927. -/
theorem rows010 : run test 35920 8 = true := by decide +kernel
/-- Rows 35928 to 35935. -/
theorem rows011 : run test 35928 8 = true := by decide +kernel
/-- Rows 35936 to 35943. -/
theorem rows012 : run test 35936 8 = true := by decide +kernel
/-- Rows 35944 to 35951. -/
theorem rows013 : run test 35944 8 = true := by decide +kernel
/-- Rows 35952 to 35959. -/
theorem rows014 : run test 35952 8 = true := by decide +kernel
/-- Rows 35960 to 35967. -/
theorem rows015 : run test 35960 8 = true := by decide +kernel
/-- Rows 35968 to 35975. -/
theorem rows016 : run test 35968 8 = true := by decide +kernel
/-- Rows 35976 to 35983. -/
theorem rows017 : run test 35976 8 = true := by decide +kernel
/-- Rows 35984 to 35991. -/
theorem rows018 : run test 35984 8 = true := by decide +kernel
/-- Rows 35992 to 35999. -/
theorem rows019 : run test 35992 8 = true := by decide +kernel
/-- Rows 36000 to 36007. -/
theorem rows020 : run test 36000 8 = true := by decide +kernel
/-- Rows 36008 to 36015. -/
theorem rows021 : run test 36008 8 = true := by decide +kernel
/-- Rows 36016 to 36023. -/
theorem rows022 : run test 36016 8 = true := by decide +kernel
/-- Rows 36024 to 36031. -/
theorem rows023 : run test 36024 8 = true := by decide +kernel
/-- Rows 36032 to 36039. -/
theorem rows024 : run test 36032 8 = true := by decide +kernel
/-- Rows 36040 to 36047. -/
theorem rows025 : run test 36040 8 = true := by decide +kernel
/-- Rows 36048 to 36055. -/
theorem rows026 : run test 36048 8 = true := by decide +kernel
/-- Rows 36056 to 36063. -/
theorem rows027 : run test 36056 8 = true := by decide +kernel
/-- Rows 36064 to 36071. -/
theorem rows028 : run test 36064 8 = true := by decide +kernel
/-- Rows 36072 to 36079. -/
theorem rows029 : run test 36072 8 = true := by decide +kernel
/-- Rows 36080 to 36087. -/
theorem rows030 : run test 36080 8 = true := by decide +kernel
/-- Rows 36088 to 36095. -/
theorem rows031 : run test 36088 8 = true := by decide +kernel
/-- Rows 36096 to 36103. -/
theorem rows032 : run test 36096 8 = true := by decide +kernel
/-- Rows 36104 to 36111. -/
theorem rows033 : run test 36104 8 = true := by decide +kernel
/-- Rows 36112 to 36119. -/
theorem rows034 : run test 36112 8 = true := by decide +kernel
/-- Rows 36120 to 36127. -/
theorem rows035 : run test 36120 8 = true := by decide +kernel
/-- Rows 36128 to 36135. -/
theorem rows036 : run test 36128 8 = true := by decide +kernel
/-- Rows 36136 to 36143. -/
theorem rows037 : run test 36136 8 = true := by decide +kernel
/-- Rows 36144 to 36151. -/
theorem rows038 : run test 36144 8 = true := by decide +kernel
/-- Rows 36152 to 36159. -/
theorem rows039 : run test 36152 8 = true := by decide +kernel
/-- Rows 36160 to 36167. -/
theorem rows040 : run test 36160 8 = true := by decide +kernel
/-- Rows 36168 to 36175. -/
theorem rows041 : run test 36168 8 = true := by decide +kernel
/-- Rows 36176 to 36183. -/
theorem rows042 : run test 36176 8 = true := by decide +kernel
/-- Rows 36184 to 36191. -/
theorem rows043 : run test 36184 8 = true := by decide +kernel
/-- Rows 36192 to 36199. -/
theorem rows044 : run test 36192 8 = true := by decide +kernel
/-- Rows 36200 to 36207. -/
theorem rows045 : run test 36200 8 = true := by decide +kernel
/-- Rows 36208 to 36215. -/
theorem rows046 : run test 36208 8 = true := by decide +kernel
/-- Rows 36216 to 36223. -/
theorem rows047 : run test 36216 8 = true := by decide +kernel
/-- Rows 36224 to 36231. -/
theorem rows048 : run test 36224 8 = true := by decide +kernel
/-- Rows 36232 to 36239. -/
theorem rows049 : run test 36232 8 = true := by decide +kernel
/-- Rows 36240 to 36247. -/
theorem rows050 : run test 36240 8 = true := by decide +kernel
/-- Rows 36248 to 36255. -/
theorem rows051 : run test 36248 8 = true := by decide +kernel
/-- Rows 36256 to 36263. -/
theorem rows052 : run test 36256 8 = true := by decide +kernel
/-- Rows 36264 to 36271. -/
theorem rows053 : run test 36264 8 = true := by decide +kernel
/-- Rows 36272 to 36279. -/
theorem rows054 : run test 36272 8 = true := by decide +kernel
/-- Rows 36280 to 36287. -/
theorem rows055 : run test 36280 8 = true := by decide +kernel
/-- Rows 36288 to 36295. -/
theorem rows056 : run test 36288 8 = true := by decide +kernel
/-- Rows 36296 to 36303. -/
theorem rows057 : run test 36296 8 = true := by decide +kernel
/-- Rows 36304 to 36311. -/
theorem rows058 : run test 36304 8 = true := by decide +kernel
/-- Rows 36312 to 36319. -/
theorem rows059 : run test 36312 8 = true := by decide +kernel
/-- Rows 36320 to 36327. -/
theorem rows060 : run test 36320 8 = true := by decide +kernel
/-- Rows 36328 to 36335. -/
theorem rows061 : run test 36328 8 = true := by decide +kernel
/-- Rows 36336 to 36343. -/
theorem rows062 : run test 36336 8 = true := by decide +kernel
/-- Rows 36344 to 36351. -/
theorem rows063 : run test 36344 8 = true := by decide +kernel
/-- Rows 36352 to 36359. -/
theorem rows064 : run test 36352 8 = true := by decide +kernel
/-- Rows 36360 to 36367. -/
theorem rows065 : run test 36360 8 = true := by decide +kernel
/-- Rows 36368 to 36375. -/
theorem rows066 : run test 36368 8 = true := by decide +kernel
/-- Rows 36376 to 36383. -/
theorem rows067 : run test 36376 8 = true := by decide +kernel
/-- Rows 36384 to 36391. -/
theorem rows068 : run test 36384 8 = true := by decide +kernel
/-- Rows 36392 to 36399. -/
theorem rows069 : run test 36392 8 = true := by decide +kernel
/-- Rows 36400 to 36407. -/
theorem rows070 : run test 36400 8 = true := by decide +kernel
/-- Rows 36408 to 36415. -/
theorem rows071 : run test 36408 8 = true := by decide +kernel
/-- Rows 36416 to 36423. -/
theorem rows072 : run test 36416 8 = true := by decide +kernel
/-- Rows 36424 to 36431. -/
theorem rows073 : run test 36424 8 = true := by decide +kernel
/-- Rows 36432 to 36439. -/
theorem rows074 : run test 36432 8 = true := by decide +kernel
/-- Rows 36440 to 36447. -/
theorem rows075 : run test 36440 8 = true := by decide +kernel
/-- Rows 36448 to 36455. -/
theorem rows076 : run test 36448 8 = true := by decide +kernel
/-- Rows 36456 to 36463. -/
theorem rows077 : run test 36456 8 = true := by decide +kernel
/-- Rows 36464 to 36471. -/
theorem rows078 : run test 36464 8 = true := by decide +kernel
/-- Rows 36472 to 36479. -/
theorem rows079 : run test 36472 8 = true := by decide +kernel
/-- Rows 36480 to 36487. -/
theorem rows080 : run test 36480 8 = true := by decide +kernel
/-- Rows 36488 to 36495. -/
theorem rows081 : run test 36488 8 = true := by decide +kernel
/-- Rows 36496 to 36503. -/
theorem rows082 : run test 36496 8 = true := by decide +kernel
/-- Rows 36504 to 36511. -/
theorem rows083 : run test 36504 8 = true := by decide +kernel
/-- Rows 36512 to 36519. -/
theorem rows084 : run test 36512 8 = true := by decide +kernel
/-- Rows 36520 to 36527. -/
theorem rows085 : run test 36520 8 = true := by decide +kernel
/-- Rows 36528 to 36535. -/
theorem rows086 : run test 36528 8 = true := by decide +kernel
/-- Rows 36536 to 36543. -/
theorem rows087 : run test 36536 8 = true := by decide +kernel
/-- Rows 36544 to 36551. -/
theorem rows088 : run test 36544 8 = true := by decide +kernel
/-- Rows 36552 to 36559. -/
theorem rows089 : run test 36552 8 = true := by decide +kernel
/-- Rows 36560 to 36567. -/
theorem rows090 : run test 36560 8 = true := by decide +kernel
/-- Rows 36568 to 36575. -/
theorem rows091 : run test 36568 8 = true := by decide +kernel
/-- Rows 36576 to 36583. -/
theorem rows092 : run test 36576 8 = true := by decide +kernel
/-- Rows 36584 to 36591. -/
theorem rows093 : run test 36584 8 = true := by decide +kernel
/-- Rows 36592 to 36599. -/
theorem rows094 : run test 36592 8 = true := by decide +kernel
/-- Rows 36600 to 36607. -/
theorem rows095 : run test 36600 8 = true := by decide +kernel
/-- Rows 36608 to 36615. -/
theorem rows096 : run test 36608 8 = true := by decide +kernel
/-- Rows 36616 to 36623. -/
theorem rows097 : run test 36616 8 = true := by decide +kernel
/-- Rows 36624 to 36631. -/
theorem rows098 : run test 36624 8 = true := by decide +kernel
/-- Rows 36632 to 36639. -/
theorem rows099 : run test 36632 8 = true := by decide +kernel
/-- Rows 36640 to 36647. -/
theorem rows100 : run test 36640 8 = true := by decide +kernel
/-- Rows 36648 to 36655. -/
theorem rows101 : run test 36648 8 = true := by decide +kernel
/-- Rows 36656 to 36663. -/
theorem rows102 : run test 36656 8 = true := by decide +kernel
/-- Rows 36664 to 36671. -/
theorem rows103 : run test 36664 8 = true := by decide +kernel
/-- Rows 36672 to 36679. -/
theorem rows104 : run test 36672 8 = true := by decide +kernel
/-- Rows 36680 to 36687. -/
theorem rows105 : run test 36680 8 = true := by decide +kernel
/-- Rows 36688 to 36695. -/
theorem rows106 : run test 36688 8 = true := by decide +kernel
/-- Rows 36696 to 36703. -/
theorem rows107 : run test 36696 8 = true := by decide +kernel
/-- Rows 36704 to 36711. -/
theorem rows108 : run test 36704 8 = true := by decide +kernel
/-- Rows 36712 to 36719. -/
theorem rows109 : run test 36712 8 = true := by decide +kernel
/-- Rows 36720 to 36727. -/
theorem rows110 : run test 36720 8 = true := by decide +kernel
/-- Rows 36728 to 36735. -/
theorem rows111 : run test 36728 8 = true := by decide +kernel
/-- Rows 36736 to 36743. -/
theorem rows112 : run test 36736 8 = true := by decide +kernel
/-- Rows 36744 to 36751. -/
theorem rows113 : run test 36744 8 = true := by decide +kernel
/-- Rows 36752 to 36759. -/
theorem rows114 : run test 36752 8 = true := by decide +kernel
/-- Rows 36760 to 36767. -/
theorem rows115 : run test 36760 8 = true := by decide +kernel
/-- Rows 36768 to 36775. -/
theorem rows116 : run test 36768 8 = true := by decide +kernel
/-- Rows 36776 to 36783. -/
theorem rows117 : run test 36776 8 = true := by decide +kernel
/-- Rows 36784 to 36791. -/
theorem rows118 : run test 36784 8 = true := by decide +kernel
/-- Rows 36792 to 36799. -/
theorem rows119 : run test 36792 8 = true := by decide +kernel
/-- Rows 36800 to 36807. -/
theorem rows120 : run test 36800 8 = true := by decide +kernel
/-- Rows 36808 to 36815. -/
theorem rows121 : run test 36808 8 = true := by decide +kernel
/-- Rows 36816 to 36823. -/
theorem rows122 : run test 36816 8 = true := by decide +kernel
/-- Rows 36824 to 36831. -/
theorem rows123 : run test 36824 8 = true := by decide +kernel
/-- Rows 36832 to 36839. -/
theorem rows124 : run test 36832 8 = true := by decide +kernel
/-- Rows 36840 to 36847. -/
theorem rows125 : run test 36840 8 = true := by decide +kernel
/-- Rows 36848 to 36855. -/
theorem rows126 : run test 36848 8 = true := by decide +kernel
/-- Rows 36856 to 36863. -/
theorem rows127 : run test 36856 8 = true := by decide +kernel

/-- Rows 35840 to 35967 pass. -/
theorem upto0016 : Upto test 35840 128 :=
  Upto.nil (p := test) (a := 35840) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 35840 to 36095 pass. -/
theorem upto0032 : Upto test 35840 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 35840 to 36223 pass. -/
theorem upto0048 : Upto test 35840 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 35840 to 36351 pass. -/
theorem upto0064 : Upto test 35840 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 35840 to 36479 pass. -/
theorem upto0080 : Upto test 35840 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 35840 to 36607 pass. -/
theorem upto0096 : Upto test 35840 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 35840 to 36735 pass. -/
theorem upto0112 : Upto test 35840 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 35840 to 36863 pass. -/
theorem rows : Upto test 35840 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part035
