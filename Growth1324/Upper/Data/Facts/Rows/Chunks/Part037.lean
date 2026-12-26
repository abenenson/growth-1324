import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part001
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part003
import Growth1324.Upper.Data.Rows.Outputs.Part004
import Growth1324.Upper.Data.Rows.Outputs.Part017
import Growth1324.Upper.Data.Rows.Outputs.Part020
import Growth1324.Upper.Data.Rows.Outputs.Part021
import Growth1324.Upper.Data.Rows.Outputs.Part022
import Growth1324.Upper.Data.Rows.Outputs.Part032

/-! Rows 37888 to 38911 of the row test, window 37 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part037` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part037
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[9,10,42,50,51,52,53,54,55,147,148,149,150,151],[37],[1,5,6,18,19],
    [298,299,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,1349,1350,1351,1356,1357,1358,1359,
    1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371,1372,1619,1620,1621,1622,1623,1624,1625,1626,1627,
    1628,1629,1630,1631,1632,1634,1682,1683,1685,1686,1687,1688,1689,1690,1692,1693,1694,1695,1696,1697,1698,1699,
    1700,1701,1702,1703,1704,1707,1708,1709,1710,1711,1712,1713,1714,1715,1716,1717,1718,1719,1726,1733,1740,1747,
    1754,1762,1769,1776,2537,2538,2539,2540,2541,2542,2543,2544,2545,2546,2547,2548,2549,2550,2551,2552,2553,2554,
    2555,2556,2557],[6,18,19],[191,192,193],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 53 (.fork 50 (.fork 10 (.fork 9 (.one 9 Edges.chunk00009) (.one 10 Edges.chunk00010))
    (.fork 42 (.one 42 Edges.chunk00042) (.one 50 Edges.chunk00050))) (.fork 52 (.fork 51 (.one 51 Edges.chunk00051)
    (.one 52 Edges.chunk00052)) (.one 53 Edges.chunk00053))) (.fork 148 (.fork 55 (.fork 54 (.one 54
    Edges.chunk00054) (.one 55 Edges.chunk00055)) (.fork 147 (.one 147 Edges.chunk00147) (.one 148
    Edges.chunk00148))) (.fork 150 (.fork 149 (.one 149 Edges.chunk00149) (.one 150 Edges.chunk00150)) (.one 151
    Edges.chunk00151))))
  gauge := ChunkTree.get (.one 37 Gauges.chunk00037)
  start := ChunkTree.get (.fork 6 (.fork 5 (.fork 1 (.one 1 OutputStarts.chunk00001) (.one 5
    OutputStarts.chunk00005)) (.one 6 OutputStarts.chunk00006)) (.fork 18 (.one 18 OutputStarts.chunk00018) (.one 19
    OutputStarts.chunk00019)))
  out := ChunkTree.get (.fork 1687 (.fork 1363 (.fork 317 (.fork 310 (.fork 306 (.fork 299 (.fork 298 (.one 298
    Outputs.chunk00298) (.one 299 Outputs.chunk00299)) (.fork 305 (.one 305 Outputs.chunk00305) (.one 306
    Outputs.chunk00306))) (.fork 308 (.fork 307 (.one 307 Outputs.chunk00307) (.one 308 Outputs.chunk00308))
    (.fork 309 (.one 309 Outputs.chunk00309) (.one 310 Outputs.chunk00310)))) (.fork 314 (.fork 312 (.fork 311
    (.one 311 Outputs.chunk00311) (.one 312 Outputs.chunk00312)) (.fork 313 (.one 313 Outputs.chunk00313) (.one 314
    Outputs.chunk00314))) (.fork 316 (.fork 315 (.one 315 Outputs.chunk00315) (.one 316 Outputs.chunk00316))
    (.one 317 Outputs.chunk00317)))) (.fork 1356 (.fork 321 (.fork 319 (.fork 318 (.one 318 Outputs.chunk00318)
    (.one 319 Outputs.chunk00319)) (.fork 320 (.one 320 Outputs.chunk00320) (.one 321 Outputs.chunk00321)))
    (.fork 1350 (.fork 1349 (.one 1349 Outputs.chunk01349) (.one 1350 Outputs.chunk01350)) (.fork 1351 (.one 1351
    Outputs.chunk01351) (.one 1356 Outputs.chunk01356)))) (.fork 1360 (.fork 1358 (.fork 1357 (.one 1357
    Outputs.chunk01357) (.one 1358 Outputs.chunk01358)) (.fork 1359 (.one 1359 Outputs.chunk01359) (.one 1360
    Outputs.chunk01360))) (.fork 1362 (.fork 1361 (.one 1361 Outputs.chunk01361) (.one 1362 Outputs.chunk01362))
    (.one 1363 Outputs.chunk01363))))) (.fork 1624 (.fork 1371 (.fork 1367 (.fork 1365 (.fork 1364 (.one 1364
    Outputs.chunk01364) (.one 1365 Outputs.chunk01365)) (.fork 1366 (.one 1366 Outputs.chunk01366) (.one 1367
    Outputs.chunk01367))) (.fork 1369 (.fork 1368 (.one 1368 Outputs.chunk01368) (.one 1369 Outputs.chunk01369))
    (.fork 1370 (.one 1370 Outputs.chunk01370) (.one 1371 Outputs.chunk01371)))) (.fork 1621 (.fork 1619 (.fork 1372
    (.one 1372 Outputs.chunk01372) (.one 1619 Outputs.chunk01619)) (.fork 1620 (.one 1620 Outputs.chunk01620)
    (.one 1621 Outputs.chunk01621))) (.fork 1623 (.fork 1622 (.one 1622 Outputs.chunk01622) (.one 1623
    Outputs.chunk01623)) (.one 1624 Outputs.chunk01624)))) (.fork 1631 (.fork 1628 (.fork 1626 (.fork 1625 (.one 1625
    Outputs.chunk01625) (.one 1626 Outputs.chunk01626)) (.fork 1627 (.one 1627 Outputs.chunk01627) (.one 1628
    Outputs.chunk01628))) (.fork 1630 (.fork 1629 (.one 1629 Outputs.chunk01629) (.one 1630 Outputs.chunk01630))
    (.one 1631 Outputs.chunk01631))) (.fork 1683 (.fork 1634 (.fork 1632 (.one 1632 Outputs.chunk01632) (.one 1634
    Outputs.chunk01634)) (.fork 1682 (.one 1682 Outputs.chunk01682) (.one 1683 Outputs.chunk01683))) (.fork 1686
    (.fork 1685 (.one 1685 Outputs.chunk01685) (.one 1686 Outputs.chunk01686)) (.one 1687 Outputs.chunk01687))))))
    (.fork 1719 (.fork 1703 (.fork 1696 (.fork 1692 (.fork 1689 (.fork 1688 (.one 1688 Outputs.chunk01688) (.one 1689
    Outputs.chunk01689)) (.fork 1690 (.one 1690 Outputs.chunk01690) (.one 1692 Outputs.chunk01692))) (.fork 1694
    (.fork 1693 (.one 1693 Outputs.chunk01693) (.one 1694 Outputs.chunk01694)) (.fork 1695 (.one 1695
    Outputs.chunk01695) (.one 1696 Outputs.chunk01696)))) (.fork 1700 (.fork 1698 (.fork 1697 (.one 1697
    Outputs.chunk01697) (.one 1698 Outputs.chunk01698)) (.fork 1699 (.one 1699 Outputs.chunk01699) (.one 1700
    Outputs.chunk01700))) (.fork 1702 (.fork 1701 (.one 1701 Outputs.chunk01701) (.one 1702 Outputs.chunk01702))
    (.one 1703 Outputs.chunk01703)))) (.fork 1712 (.fork 1709 (.fork 1707 (.fork 1704 (.one 1704 Outputs.chunk01704)
    (.one 1707 Outputs.chunk01707)) (.fork 1708 (.one 1708 Outputs.chunk01708) (.one 1709 Outputs.chunk01709)))
    (.fork 1711 (.fork 1710 (.one 1710 Outputs.chunk01710) (.one 1711 Outputs.chunk01711)) (.one 1712
    Outputs.chunk01712))) (.fork 1716 (.fork 1714 (.fork 1713 (.one 1713 Outputs.chunk01713) (.one 1714
    Outputs.chunk01714)) (.fork 1715 (.one 1715 Outputs.chunk01715) (.one 1716 Outputs.chunk01716))) (.fork 1718
    (.fork 1717 (.one 1717 Outputs.chunk01717) (.one 1718 Outputs.chunk01718)) (.one 1719 Outputs.chunk01719)))))
    (.fork 2543 (.fork 1776 (.fork 1747 (.fork 1733 (.fork 1726 (.one 1726 Outputs.chunk01726) (.one 1733
    Outputs.chunk01733)) (.fork 1740 (.one 1740 Outputs.chunk01740) (.one 1747 Outputs.chunk01747))) (.fork 1762
    (.fork 1754 (.one 1754 Outputs.chunk01754) (.one 1762 Outputs.chunk01762)) (.fork 1769 (.one 1769
    Outputs.chunk01769) (.one 1776 Outputs.chunk01776)))) (.fork 2540 (.fork 2538 (.fork 2537 (.one 2537
    Outputs.chunk02537) (.one 2538 Outputs.chunk02538)) (.fork 2539 (.one 2539 Outputs.chunk02539) (.one 2540
    Outputs.chunk02540))) (.fork 2542 (.fork 2541 (.one 2541 Outputs.chunk02541) (.one 2542 Outputs.chunk02542))
    (.one 2543 Outputs.chunk02543)))) (.fork 2550 (.fork 2547 (.fork 2545 (.fork 2544 (.one 2544 Outputs.chunk02544)
    (.one 2545 Outputs.chunk02545)) (.fork 2546 (.one 2546 Outputs.chunk02546) (.one 2547 Outputs.chunk02547)))
    (.fork 2549 (.fork 2548 (.one 2548 Outputs.chunk02548) (.one 2549 Outputs.chunk02549)) (.one 2550
    Outputs.chunk02550))) (.fork 2554 (.fork 2552 (.fork 2551 (.one 2551 Outputs.chunk02551) (.one 2552
    Outputs.chunk02552)) (.fork 2553 (.one 2553 Outputs.chunk02553) (.one 2554 Outputs.chunk02554))) (.fork 2556
    (.fork 2555 (.one 2555 Outputs.chunk02555) (.one 2556 Outputs.chunk02556)) (.one 2557 Outputs.chunk02557)))))))
  cstart := ChunkTree.get (.fork 18 (.fork 6 (.one 6 CopyStarts.chunk00006) (.one 18 CopyStarts.chunk00018)) (.one 19
    CopyStarts.chunk00019))
  copy := ChunkTree.get (.fork 192 (.fork 191 (.one 191 Copies.chunk00191) (.one 192 Copies.chunk00192)) (.one 193
    Copies.chunk00193))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 37888 to 37895. -/
theorem rows000 : run test 37888 8 = true := by decide +kernel
/-- Rows 37896 to 37903. -/
theorem rows001 : run test 37896 8 = true := by decide +kernel
/-- Rows 37904 to 37911. -/
theorem rows002 : run test 37904 8 = true := by decide +kernel
/-- Rows 37912 to 37919. -/
theorem rows003 : run test 37912 8 = true := by decide +kernel
/-- Rows 37920 to 37927. -/
theorem rows004 : run test 37920 8 = true := by decide +kernel
/-- Rows 37928 to 37935. -/
theorem rows005 : run test 37928 8 = true := by decide +kernel
/-- Rows 37936 to 37943. -/
theorem rows006 : run test 37936 8 = true := by decide +kernel
/-- Rows 37944 to 37951. -/
theorem rows007 : run test 37944 8 = true := by decide +kernel
/-- Rows 37952 to 37959. -/
theorem rows008 : run test 37952 8 = true := by decide +kernel
/-- Rows 37960 to 37967. -/
theorem rows009 : run test 37960 8 = true := by decide +kernel
/-- Rows 37968 to 37975. -/
theorem rows010 : run test 37968 8 = true := by decide +kernel
/-- Rows 37976 to 37983. -/
theorem rows011 : run test 37976 8 = true := by decide +kernel
/-- Rows 37984 to 37991. -/
theorem rows012 : run test 37984 8 = true := by decide +kernel
/-- Rows 37992 to 37999. -/
theorem rows013 : run test 37992 8 = true := by decide +kernel
/-- Rows 38000 to 38007. -/
theorem rows014 : run test 38000 8 = true := by decide +kernel
/-- Rows 38008 to 38015. -/
theorem rows015 : run test 38008 8 = true := by decide +kernel
/-- Rows 38016 to 38023. -/
theorem rows016 : run test 38016 8 = true := by decide +kernel
/-- Rows 38024 to 38031. -/
theorem rows017 : run test 38024 8 = true := by decide +kernel
/-- Rows 38032 to 38039. -/
theorem rows018 : run test 38032 8 = true := by decide +kernel
/-- Rows 38040 to 38047. -/
theorem rows019 : run test 38040 8 = true := by decide +kernel
/-- Rows 38048 to 38055. -/
theorem rows020 : run test 38048 8 = true := by decide +kernel
/-- Rows 38056 to 38063. -/
theorem rows021 : run test 38056 8 = true := by decide +kernel
/-- Rows 38064 to 38071. -/
theorem rows022 : run test 38064 8 = true := by decide +kernel
/-- Rows 38072 to 38079. -/
theorem rows023 : run test 38072 8 = true := by decide +kernel
/-- Rows 38080 to 38087. -/
theorem rows024 : run test 38080 8 = true := by decide +kernel
/-- Rows 38088 to 38095. -/
theorem rows025 : run test 38088 8 = true := by decide +kernel
/-- Rows 38096 to 38103. -/
theorem rows026 : run test 38096 8 = true := by decide +kernel
/-- Rows 38104 to 38111. -/
theorem rows027 : run test 38104 8 = true := by decide +kernel
/-- Rows 38112 to 38119. -/
theorem rows028 : run test 38112 8 = true := by decide +kernel
/-- Rows 38120 to 38127. -/
theorem rows029 : run test 38120 8 = true := by decide +kernel
/-- Rows 38128 to 38135. -/
theorem rows030 : run test 38128 8 = true := by decide +kernel
/-- Rows 38136 to 38143. -/
theorem rows031 : run test 38136 8 = true := by decide +kernel
/-- Rows 38144 to 38151. -/
theorem rows032 : run test 38144 8 = true := by decide +kernel
/-- Rows 38152 to 38159. -/
theorem rows033 : run test 38152 8 = true := by decide +kernel
/-- Rows 38160 to 38167. -/
theorem rows034 : run test 38160 8 = true := by decide +kernel
/-- Rows 38168 to 38175. -/
theorem rows035 : run test 38168 8 = true := by decide +kernel
/-- Rows 38176 to 38183. -/
theorem rows036 : run test 38176 8 = true := by decide +kernel
/-- Rows 38184 to 38191. -/
theorem rows037 : run test 38184 8 = true := by decide +kernel
/-- Rows 38192 to 38199. -/
theorem rows038 : run test 38192 8 = true := by decide +kernel
/-- Rows 38200 to 38207. -/
theorem rows039 : run test 38200 8 = true := by decide +kernel
/-- Rows 38208 to 38215. -/
theorem rows040 : run test 38208 8 = true := by decide +kernel
/-- Rows 38216 to 38223. -/
theorem rows041 : run test 38216 8 = true := by decide +kernel
/-- Rows 38224 to 38231. -/
theorem rows042 : run test 38224 8 = true := by decide +kernel
/-- Rows 38232 to 38239. -/
theorem rows043 : run test 38232 8 = true := by decide +kernel
/-- Rows 38240 to 38247. -/
theorem rows044 : run test 38240 8 = true := by decide +kernel
/-- Rows 38248 to 38255. -/
theorem rows045 : run test 38248 8 = true := by decide +kernel
/-- Rows 38256 to 38263. -/
theorem rows046 : run test 38256 8 = true := by decide +kernel
/-- Rows 38264 to 38271. -/
theorem rows047 : run test 38264 8 = true := by decide +kernel
/-- Rows 38272 to 38279. -/
theorem rows048 : run test 38272 8 = true := by decide +kernel
/-- Rows 38280 to 38287. -/
theorem rows049 : run test 38280 8 = true := by decide +kernel
/-- Rows 38288 to 38295. -/
theorem rows050 : run test 38288 8 = true := by decide +kernel
/-- Rows 38296 to 38303. -/
theorem rows051 : run test 38296 8 = true := by decide +kernel
/-- Rows 38304 to 38311. -/
theorem rows052 : run test 38304 8 = true := by decide +kernel
/-- Rows 38312 to 38319. -/
theorem rows053 : run test 38312 8 = true := by decide +kernel
/-- Rows 38320 to 38327. -/
theorem rows054 : run test 38320 8 = true := by decide +kernel
/-- Rows 38328 to 38335. -/
theorem rows055 : run test 38328 8 = true := by decide +kernel
/-- Rows 38336 to 38343. -/
theorem rows056 : run test 38336 8 = true := by decide +kernel
/-- Rows 38344 to 38351. -/
theorem rows057 : run test 38344 8 = true := by decide +kernel
/-- Rows 38352 to 38359. -/
theorem rows058 : run test 38352 8 = true := by decide +kernel
/-- Rows 38360 to 38367. -/
theorem rows059 : run test 38360 8 = true := by decide +kernel
/-- Rows 38368 to 38375. -/
theorem rows060 : run test 38368 8 = true := by decide +kernel
/-- Rows 38376 to 38383. -/
theorem rows061 : run test 38376 8 = true := by decide +kernel
/-- Rows 38384 to 38391. -/
theorem rows062 : run test 38384 8 = true := by decide +kernel
/-- Rows 38392 to 38399. -/
theorem rows063 : run test 38392 8 = true := by decide +kernel
/-- Rows 38400 to 38407. -/
theorem rows064 : run test 38400 8 = true := by decide +kernel
/-- Rows 38408 to 38415. -/
theorem rows065 : run test 38408 8 = true := by decide +kernel
/-- Rows 38416 to 38423. -/
theorem rows066 : run test 38416 8 = true := by decide +kernel
/-- Rows 38424 to 38431. -/
theorem rows067 : run test 38424 8 = true := by decide +kernel
/-- Rows 38432 to 38439. -/
theorem rows068 : run test 38432 8 = true := by decide +kernel
/-- Rows 38440 to 38447. -/
theorem rows069 : run test 38440 8 = true := by decide +kernel
/-- Rows 38448 to 38455. -/
theorem rows070 : run test 38448 8 = true := by decide +kernel
/-- Rows 38456 to 38463. -/
theorem rows071 : run test 38456 8 = true := by decide +kernel
/-- Rows 38464 to 38471. -/
theorem rows072 : run test 38464 8 = true := by decide +kernel
/-- Rows 38472 to 38479. -/
theorem rows073 : run test 38472 8 = true := by decide +kernel
/-- Rows 38480 to 38487. -/
theorem rows074 : run test 38480 8 = true := by decide +kernel
/-- Rows 38488 to 38495. -/
theorem rows075 : run test 38488 8 = true := by decide +kernel
/-- Rows 38496 to 38503. -/
theorem rows076 : run test 38496 8 = true := by decide +kernel
/-- Rows 38504 to 38511. -/
theorem rows077 : run test 38504 8 = true := by decide +kernel
/-- Rows 38512 to 38519. -/
theorem rows078 : run test 38512 8 = true := by decide +kernel
/-- Rows 38520 to 38527. -/
theorem rows079 : run test 38520 8 = true := by decide +kernel
/-- Rows 38528 to 38535. -/
theorem rows080 : run test 38528 8 = true := by decide +kernel
/-- Rows 38536 to 38543. -/
theorem rows081 : run test 38536 8 = true := by decide +kernel
/-- Rows 38544 to 38551. -/
theorem rows082 : run test 38544 8 = true := by decide +kernel
/-- Rows 38552 to 38559. -/
theorem rows083 : run test 38552 8 = true := by decide +kernel
/-- Rows 38560 to 38567. -/
theorem rows084 : run test 38560 8 = true := by decide +kernel
/-- Rows 38568 to 38575. -/
theorem rows085 : run test 38568 8 = true := by decide +kernel
/-- Rows 38576 to 38583. -/
theorem rows086 : run test 38576 8 = true := by decide +kernel
/-- Rows 38584 to 38591. -/
theorem rows087 : run test 38584 8 = true := by decide +kernel
/-- Rows 38592 to 38599. -/
theorem rows088 : run test 38592 8 = true := by decide +kernel
/-- Rows 38600 to 38607. -/
theorem rows089 : run test 38600 8 = true := by decide +kernel
/-- Rows 38608 to 38615. -/
theorem rows090 : run test 38608 8 = true := by decide +kernel
/-- Rows 38616 to 38623. -/
theorem rows091 : run test 38616 8 = true := by decide +kernel
/-- Rows 38624 to 38631. -/
theorem rows092 : run test 38624 8 = true := by decide +kernel
/-- Rows 38632 to 38639. -/
theorem rows093 : run test 38632 8 = true := by decide +kernel
/-- Rows 38640 to 38647. -/
theorem rows094 : run test 38640 8 = true := by decide +kernel
/-- Rows 38648 to 38655. -/
theorem rows095 : run test 38648 8 = true := by decide +kernel
/-- Rows 38656 to 38663. -/
theorem rows096 : run test 38656 8 = true := by decide +kernel
/-- Rows 38664 to 38671. -/
theorem rows097 : run test 38664 8 = true := by decide +kernel
/-- Rows 38672 to 38679. -/
theorem rows098 : run test 38672 8 = true := by decide +kernel
/-- Rows 38680 to 38687. -/
theorem rows099 : run test 38680 8 = true := by decide +kernel
/-- Rows 38688 to 38695. -/
theorem rows100 : run test 38688 8 = true := by decide +kernel
/-- Rows 38696 to 38703. -/
theorem rows101 : run test 38696 8 = true := by decide +kernel
/-- Rows 38704 to 38711. -/
theorem rows102 : run test 38704 8 = true := by decide +kernel
/-- Rows 38712 to 38719. -/
theorem rows103 : run test 38712 8 = true := by decide +kernel
/-- Rows 38720 to 38727. -/
theorem rows104 : run test 38720 8 = true := by decide +kernel
/-- Rows 38728 to 38735. -/
theorem rows105 : run test 38728 8 = true := by decide +kernel
/-- Rows 38736 to 38743. -/
theorem rows106 : run test 38736 8 = true := by decide +kernel
/-- Rows 38744 to 38751. -/
theorem rows107 : run test 38744 8 = true := by decide +kernel
/-- Rows 38752 to 38759. -/
theorem rows108 : run test 38752 8 = true := by decide +kernel
/-- Rows 38760 to 38767. -/
theorem rows109 : run test 38760 8 = true := by decide +kernel
/-- Rows 38768 to 38775. -/
theorem rows110 : run test 38768 8 = true := by decide +kernel
/-- Rows 38776 to 38783. -/
theorem rows111 : run test 38776 8 = true := by decide +kernel
/-- Rows 38784 to 38791. -/
theorem rows112 : run test 38784 8 = true := by decide +kernel
/-- Rows 38792 to 38799. -/
theorem rows113 : run test 38792 8 = true := by decide +kernel
/-- Rows 38800 to 38807. -/
theorem rows114 : run test 38800 8 = true := by decide +kernel
/-- Rows 38808 to 38815. -/
theorem rows115 : run test 38808 8 = true := by decide +kernel
/-- Rows 38816 to 38823. -/
theorem rows116 : run test 38816 8 = true := by decide +kernel
/-- Rows 38824 to 38831. -/
theorem rows117 : run test 38824 8 = true := by decide +kernel
/-- Rows 38832 to 38839. -/
theorem rows118 : run test 38832 8 = true := by decide +kernel
/-- Rows 38840 to 38847. -/
theorem rows119 : run test 38840 8 = true := by decide +kernel
/-- Rows 38848 to 38855. -/
theorem rows120 : run test 38848 8 = true := by decide +kernel
/-- Rows 38856 to 38863. -/
theorem rows121 : run test 38856 8 = true := by decide +kernel
/-- Rows 38864 to 38871. -/
theorem rows122 : run test 38864 8 = true := by decide +kernel
/-- Rows 38872 to 38879. -/
theorem rows123 : run test 38872 8 = true := by decide +kernel
/-- Rows 38880 to 38887. -/
theorem rows124 : run test 38880 8 = true := by decide +kernel
/-- Rows 38888 to 38895. -/
theorem rows125 : run test 38888 8 = true := by decide +kernel
/-- Rows 38896 to 38903. -/
theorem rows126 : run test 38896 8 = true := by decide +kernel
/-- Rows 38904 to 38911. -/
theorem rows127 : run test 38904 8 = true := by decide +kernel

/-- Rows 37888 to 38015 pass. -/
theorem upto0016 : Upto test 37888 128 :=
  Upto.nil (p := test) (a := 37888) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 37888 to 38143 pass. -/
theorem upto0032 : Upto test 37888 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 37888 to 38271 pass. -/
theorem upto0048 : Upto test 37888 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 37888 to 38399 pass. -/
theorem upto0064 : Upto test 37888 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 37888 to 38527 pass. -/
theorem upto0080 : Upto test 37888 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 37888 to 38655 pass. -/
theorem upto0096 : Upto test 37888 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 37888 to 38783 pass. -/
theorem upto0112 : Upto test 37888 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 37888 to 38911 pass. -/
theorem rows : Upto test 37888 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part037
