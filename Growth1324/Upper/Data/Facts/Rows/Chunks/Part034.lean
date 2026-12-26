import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part001
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part002
import Growth1324.Upper.Data.Rows.Outputs.Part003
import Growth1324.Upper.Data.Rows.Outputs.Part016
import Growth1324.Upper.Data.Rows.Outputs.Part020
import Growth1324.Upper.Data.Rows.Outputs.Part021
import Growth1324.Upper.Data.Rows.Outputs.Part031
import Growth1324.Upper.Data.Rows.Outputs.Part032

/-! Rows 34816 to 35839 of the row test, window 34 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part034` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part034
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[7,39,40,49,50,51,135,136,137,138,139],[34],[0,4,5,6,16,17],[228,229,
    230,231,232,233,234,235,236,237,238,239,249,250,251,252,253,254,1279,1280,1281,1282,1283,1284,1285,1286,1287,1288,
    1289,1290,1300,1301,1302,1303,1304,1305,1306,1570,1571,1572,1573,1574,1576,1577,1578,1579,1580,1581,1582,1584,
    1585,1586,1587,1588,1589,1590,1591,1592,1593,1594,1595,1596,1597,1598,1599,1600,1601,1602,1603,1605,1606,1607,
    1608,1609,1610,1612,1613,1614,1615,1616,1617,1618,1619,1620,1621,1622,1623,1624,1625,1626,1627,1628,1629,1630,
    1631,1632,1633,1634,1635,1636,1637,1638,1639,1640,1647,2491,2492,2493,2494,2495,2496,2497,2498,2499,2500,2501,
    2502,2503,2504,2505,2506,2507,2508,2509],[6,17],[190,191],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 51 (.fork 40 (.fork 39 (.fork 7 (.one 7 Edges.chunk00007) (.one 39 Edges.chunk00039))
    (.one 40 Edges.chunk00040)) (.fork 50 (.fork 49 (.one 49 Edges.chunk00049) (.one 50 Edges.chunk00050)) (.one 51
    Edges.chunk00051))) (.fork 137 (.fork 136 (.fork 135 (.one 135 Edges.chunk00135) (.one 136 Edges.chunk00136))
    (.one 137 Edges.chunk00137)) (.fork 138 (.one 138 Edges.chunk00138) (.one 139 Edges.chunk00139))))
  gauge := ChunkTree.get (.one 34 Gauges.chunk00034)
  start := ChunkTree.get (.fork 5 (.fork 4 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 4
    OutputStarts.chunk00004)) (.one 5 OutputStarts.chunk00005)) (.fork 16 (.fork 6 (.one 6 OutputStarts.chunk00006)
    (.one 16 OutputStarts.chunk00016)) (.one 17 OutputStarts.chunk00017)))
  out := ChunkTree.get (.fork 1596 (.fork 1300 (.fork 252 (.fork 235 (.fork 231 (.fork 229 (.fork 228 (.one 228
    Outputs.chunk00228) (.one 229 Outputs.chunk00229)) (.fork 230 (.one 230 Outputs.chunk00230) (.one 231
    Outputs.chunk00231))) (.fork 233 (.fork 232 (.one 232 Outputs.chunk00232) (.one 233 Outputs.chunk00233))
    (.fork 234 (.one 234 Outputs.chunk00234) (.one 235 Outputs.chunk00235)))) (.fork 239 (.fork 237 (.fork 236
    (.one 236 Outputs.chunk00236) (.one 237 Outputs.chunk00237)) (.fork 238 (.one 238 Outputs.chunk00238) (.one 239
    Outputs.chunk00239))) (.fork 250 (.fork 249 (.one 249 Outputs.chunk00249) (.one 250 Outputs.chunk00250))
    (.fork 251 (.one 251 Outputs.chunk00251) (.one 252 Outputs.chunk00252))))) (.fork 1284 (.fork 1280 (.fork 254
    (.fork 253 (.one 253 Outputs.chunk00253) (.one 254 Outputs.chunk00254)) (.fork 1279 (.one 1279
    Outputs.chunk01279) (.one 1280 Outputs.chunk01280))) (.fork 1282 (.fork 1281 (.one 1281 Outputs.chunk01281)
    (.one 1282 Outputs.chunk01282)) (.fork 1283 (.one 1283 Outputs.chunk01283) (.one 1284 Outputs.chunk01284))))
    (.fork 1288 (.fork 1286 (.fork 1285 (.one 1285 Outputs.chunk01285) (.one 1286 Outputs.chunk01286)) (.fork 1287
    (.one 1287 Outputs.chunk01287) (.one 1288 Outputs.chunk01288))) (.fork 1290 (.fork 1289 (.one 1289
    Outputs.chunk01289) (.one 1290 Outputs.chunk01290)) (.one 1300 Outputs.chunk01300))))) (.fork 1580 (.fork 1571
    (.fork 1304 (.fork 1302 (.fork 1301 (.one 1301 Outputs.chunk01301) (.one 1302 Outputs.chunk01302)) (.fork 1303
    (.one 1303 Outputs.chunk01303) (.one 1304 Outputs.chunk01304))) (.fork 1306 (.fork 1305 (.one 1305
    Outputs.chunk01305) (.one 1306 Outputs.chunk01306)) (.fork 1570 (.one 1570 Outputs.chunk01570) (.one 1571
    Outputs.chunk01571)))) (.fork 1576 (.fork 1573 (.fork 1572 (.one 1572 Outputs.chunk01572) (.one 1573
    Outputs.chunk01573)) (.fork 1574 (.one 1574 Outputs.chunk01574) (.one 1576 Outputs.chunk01576))) (.fork 1578
    (.fork 1577 (.one 1577 Outputs.chunk01577) (.one 1578 Outputs.chunk01578)) (.fork 1579 (.one 1579
    Outputs.chunk01579) (.one 1580 Outputs.chunk01580))))) (.fork 1589 (.fork 1585 (.fork 1582 (.fork 1581 (.one 1581
    Outputs.chunk01581) (.one 1582 Outputs.chunk01582)) (.fork 1584 (.one 1584 Outputs.chunk01584) (.one 1585
    Outputs.chunk01585))) (.fork 1587 (.fork 1586 (.one 1586 Outputs.chunk01586) (.one 1587 Outputs.chunk01587))
    (.fork 1588 (.one 1588 Outputs.chunk01588) (.one 1589 Outputs.chunk01589)))) (.fork 1593 (.fork 1591 (.fork 1590
    (.one 1590 Outputs.chunk01590) (.one 1591 Outputs.chunk01591)) (.fork 1592 (.one 1592 Outputs.chunk01592)
    (.one 1593 Outputs.chunk01593))) (.fork 1595 (.fork 1594 (.one 1594 Outputs.chunk01594) (.one 1595
    Outputs.chunk01595)) (.one 1596 Outputs.chunk01596)))))) (.fork 1629 (.fork 1614 (.fork 1605 (.fork 1600
    (.fork 1598 (.fork 1597 (.one 1597 Outputs.chunk01597) (.one 1598 Outputs.chunk01598)) (.fork 1599 (.one 1599
    Outputs.chunk01599) (.one 1600 Outputs.chunk01600))) (.fork 1602 (.fork 1601 (.one 1601 Outputs.chunk01601)
    (.one 1602 Outputs.chunk01602)) (.fork 1603 (.one 1603 Outputs.chunk01603) (.one 1605 Outputs.chunk01605))))
    (.fork 1609 (.fork 1607 (.fork 1606 (.one 1606 Outputs.chunk01606) (.one 1607 Outputs.chunk01607)) (.fork 1608
    (.one 1608 Outputs.chunk01608) (.one 1609 Outputs.chunk01609))) (.fork 1612 (.fork 1610 (.one 1610
    Outputs.chunk01610) (.one 1612 Outputs.chunk01612)) (.fork 1613 (.one 1613 Outputs.chunk01613) (.one 1614
    Outputs.chunk01614))))) (.fork 1622 (.fork 1618 (.fork 1616 (.fork 1615 (.one 1615 Outputs.chunk01615) (.one 1616
    Outputs.chunk01616)) (.fork 1617 (.one 1617 Outputs.chunk01617) (.one 1618 Outputs.chunk01618))) (.fork 1620
    (.fork 1619 (.one 1619 Outputs.chunk01619) (.one 1620 Outputs.chunk01620)) (.fork 1621 (.one 1621
    Outputs.chunk01621) (.one 1622 Outputs.chunk01622)))) (.fork 1626 (.fork 1624 (.fork 1623 (.one 1623
    Outputs.chunk01623) (.one 1624 Outputs.chunk01624)) (.fork 1625 (.one 1625 Outputs.chunk01625) (.one 1626
    Outputs.chunk01626))) (.fork 1628 (.fork 1627 (.one 1627 Outputs.chunk01627) (.one 1628 Outputs.chunk01628))
    (.one 1629 Outputs.chunk01629))))) (.fork 2494 (.fork 1637 (.fork 1633 (.fork 1631 (.fork 1630 (.one 1630
    Outputs.chunk01630) (.one 1631 Outputs.chunk01631)) (.fork 1632 (.one 1632 Outputs.chunk01632) (.one 1633
    Outputs.chunk01633))) (.fork 1635 (.fork 1634 (.one 1634 Outputs.chunk01634) (.one 1635 Outputs.chunk01635))
    (.fork 1636 (.one 1636 Outputs.chunk01636) (.one 1637 Outputs.chunk01637)))) (.fork 1647 (.fork 1639 (.fork 1638
    (.one 1638 Outputs.chunk01638) (.one 1639 Outputs.chunk01639)) (.fork 1640 (.one 1640 Outputs.chunk01640)
    (.one 1647 Outputs.chunk01647))) (.fork 2492 (.fork 2491 (.one 2491 Outputs.chunk02491) (.one 2492
    Outputs.chunk02492)) (.fork 2493 (.one 2493 Outputs.chunk02493) (.one 2494 Outputs.chunk02494))))) (.fork 2502
    (.fork 2498 (.fork 2496 (.fork 2495 (.one 2495 Outputs.chunk02495) (.one 2496 Outputs.chunk02496)) (.fork 2497
    (.one 2497 Outputs.chunk02497) (.one 2498 Outputs.chunk02498))) (.fork 2500 (.fork 2499 (.one 2499
    Outputs.chunk02499) (.one 2500 Outputs.chunk02500)) (.fork 2501 (.one 2501 Outputs.chunk02501) (.one 2502
    Outputs.chunk02502)))) (.fork 2506 (.fork 2504 (.fork 2503 (.one 2503 Outputs.chunk02503) (.one 2504
    Outputs.chunk02504)) (.fork 2505 (.one 2505 Outputs.chunk02505) (.one 2506 Outputs.chunk02506))) (.fork 2508
    (.fork 2507 (.one 2507 Outputs.chunk02507) (.one 2508 Outputs.chunk02508)) (.one 2509 Outputs.chunk02509)))))))
  cstart := ChunkTree.get (.fork 6 (.one 6 CopyStarts.chunk00006) (.one 17 CopyStarts.chunk00017))
  copy := ChunkTree.get (.fork 190 (.one 190 Copies.chunk00190) (.one 191 Copies.chunk00191))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 34816 to 34823. -/
theorem rows000 : run test 34816 8 = true := by decide +kernel
/-- Rows 34824 to 34831. -/
theorem rows001 : run test 34824 8 = true := by decide +kernel
/-- Rows 34832 to 34839. -/
theorem rows002 : run test 34832 8 = true := by decide +kernel
/-- Rows 34840 to 34847. -/
theorem rows003 : run test 34840 8 = true := by decide +kernel
/-- Rows 34848 to 34855. -/
theorem rows004 : run test 34848 8 = true := by decide +kernel
/-- Rows 34856 to 34863. -/
theorem rows005 : run test 34856 8 = true := by decide +kernel
/-- Rows 34864 to 34871. -/
theorem rows006 : run test 34864 8 = true := by decide +kernel
/-- Rows 34872 to 34879. -/
theorem rows007 : run test 34872 8 = true := by decide +kernel
/-- Rows 34880 to 34887. -/
theorem rows008 : run test 34880 8 = true := by decide +kernel
/-- Rows 34888 to 34895. -/
theorem rows009 : run test 34888 8 = true := by decide +kernel
/-- Rows 34896 to 34903. -/
theorem rows010 : run test 34896 8 = true := by decide +kernel
/-- Rows 34904 to 34911. -/
theorem rows011 : run test 34904 8 = true := by decide +kernel
/-- Rows 34912 to 34919. -/
theorem rows012 : run test 34912 8 = true := by decide +kernel
/-- Rows 34920 to 34927. -/
theorem rows013 : run test 34920 8 = true := by decide +kernel
/-- Rows 34928 to 34935. -/
theorem rows014 : run test 34928 8 = true := by decide +kernel
/-- Rows 34936 to 34943. -/
theorem rows015 : run test 34936 8 = true := by decide +kernel
/-- Rows 34944 to 34951. -/
theorem rows016 : run test 34944 8 = true := by decide +kernel
/-- Rows 34952 to 34959. -/
theorem rows017 : run test 34952 8 = true := by decide +kernel
/-- Rows 34960 to 34967. -/
theorem rows018 : run test 34960 8 = true := by decide +kernel
/-- Rows 34968 to 34975. -/
theorem rows019 : run test 34968 8 = true := by decide +kernel
/-- Rows 34976 to 34983. -/
theorem rows020 : run test 34976 8 = true := by decide +kernel
/-- Rows 34984 to 34991. -/
theorem rows021 : run test 34984 8 = true := by decide +kernel
/-- Rows 34992 to 34999. -/
theorem rows022 : run test 34992 8 = true := by decide +kernel
/-- Rows 35000 to 35007. -/
theorem rows023 : run test 35000 8 = true := by decide +kernel
/-- Rows 35008 to 35015. -/
theorem rows024 : run test 35008 8 = true := by decide +kernel
/-- Rows 35016 to 35023. -/
theorem rows025 : run test 35016 8 = true := by decide +kernel
/-- Rows 35024 to 35031. -/
theorem rows026 : run test 35024 8 = true := by decide +kernel
/-- Rows 35032 to 35039. -/
theorem rows027 : run test 35032 8 = true := by decide +kernel
/-- Rows 35040 to 35047. -/
theorem rows028 : run test 35040 8 = true := by decide +kernel
/-- Rows 35048 to 35055. -/
theorem rows029 : run test 35048 8 = true := by decide +kernel
/-- Rows 35056 to 35063. -/
theorem rows030 : run test 35056 8 = true := by decide +kernel
/-- Rows 35064 to 35071. -/
theorem rows031 : run test 35064 8 = true := by decide +kernel
/-- Rows 35072 to 35079. -/
theorem rows032 : run test 35072 8 = true := by decide +kernel
/-- Rows 35080 to 35087. -/
theorem rows033 : run test 35080 8 = true := by decide +kernel
/-- Rows 35088 to 35095. -/
theorem rows034 : run test 35088 8 = true := by decide +kernel
/-- Rows 35096 to 35103. -/
theorem rows035 : run test 35096 8 = true := by decide +kernel
/-- Rows 35104 to 35111. -/
theorem rows036 : run test 35104 8 = true := by decide +kernel
/-- Rows 35112 to 35119. -/
theorem rows037 : run test 35112 8 = true := by decide +kernel
/-- Rows 35120 to 35127. -/
theorem rows038 : run test 35120 8 = true := by decide +kernel
/-- Rows 35128 to 35135. -/
theorem rows039 : run test 35128 8 = true := by decide +kernel
/-- Rows 35136 to 35143. -/
theorem rows040 : run test 35136 8 = true := by decide +kernel
/-- Rows 35144 to 35151. -/
theorem rows041 : run test 35144 8 = true := by decide +kernel
/-- Rows 35152 to 35159. -/
theorem rows042 : run test 35152 8 = true := by decide +kernel
/-- Rows 35160 to 35167. -/
theorem rows043 : run test 35160 8 = true := by decide +kernel
/-- Rows 35168 to 35175. -/
theorem rows044 : run test 35168 8 = true := by decide +kernel
/-- Rows 35176 to 35183. -/
theorem rows045 : run test 35176 8 = true := by decide +kernel
/-- Rows 35184 to 35191. -/
theorem rows046 : run test 35184 8 = true := by decide +kernel
/-- Rows 35192 to 35199. -/
theorem rows047 : run test 35192 8 = true := by decide +kernel
/-- Rows 35200 to 35207. -/
theorem rows048 : run test 35200 8 = true := by decide +kernel
/-- Rows 35208 to 35215. -/
theorem rows049 : run test 35208 8 = true := by decide +kernel
/-- Rows 35216 to 35223. -/
theorem rows050 : run test 35216 8 = true := by decide +kernel
/-- Rows 35224 to 35231. -/
theorem rows051 : run test 35224 8 = true := by decide +kernel
/-- Rows 35232 to 35239. -/
theorem rows052 : run test 35232 8 = true := by decide +kernel
/-- Rows 35240 to 35247. -/
theorem rows053 : run test 35240 8 = true := by decide +kernel
/-- Rows 35248 to 35255. -/
theorem rows054 : run test 35248 8 = true := by decide +kernel
/-- Rows 35256 to 35263. -/
theorem rows055 : run test 35256 8 = true := by decide +kernel
/-- Rows 35264 to 35271. -/
theorem rows056 : run test 35264 8 = true := by decide +kernel
/-- Rows 35272 to 35279. -/
theorem rows057 : run test 35272 8 = true := by decide +kernel
/-- Rows 35280 to 35287. -/
theorem rows058 : run test 35280 8 = true := by decide +kernel
/-- Rows 35288 to 35295. -/
theorem rows059 : run test 35288 8 = true := by decide +kernel
/-- Rows 35296 to 35303. -/
theorem rows060 : run test 35296 8 = true := by decide +kernel
/-- Rows 35304 to 35311. -/
theorem rows061 : run test 35304 8 = true := by decide +kernel
/-- Rows 35312 to 35319. -/
theorem rows062 : run test 35312 8 = true := by decide +kernel
/-- Rows 35320 to 35327. -/
theorem rows063 : run test 35320 8 = true := by decide +kernel
/-- Rows 35328 to 35335. -/
theorem rows064 : run test 35328 8 = true := by decide +kernel
/-- Rows 35336 to 35343. -/
theorem rows065 : run test 35336 8 = true := by decide +kernel
/-- Rows 35344 to 35351. -/
theorem rows066 : run test 35344 8 = true := by decide +kernel
/-- Rows 35352 to 35359. -/
theorem rows067 : run test 35352 8 = true := by decide +kernel
/-- Rows 35360 to 35367. -/
theorem rows068 : run test 35360 8 = true := by decide +kernel
/-- Rows 35368 to 35375. -/
theorem rows069 : run test 35368 8 = true := by decide +kernel
/-- Rows 35376 to 35383. -/
theorem rows070 : run test 35376 8 = true := by decide +kernel
/-- Rows 35384 to 35391. -/
theorem rows071 : run test 35384 8 = true := by decide +kernel
/-- Rows 35392 to 35399. -/
theorem rows072 : run test 35392 8 = true := by decide +kernel
/-- Rows 35400 to 35407. -/
theorem rows073 : run test 35400 8 = true := by decide +kernel
/-- Rows 35408 to 35415. -/
theorem rows074 : run test 35408 8 = true := by decide +kernel
/-- Rows 35416 to 35423. -/
theorem rows075 : run test 35416 8 = true := by decide +kernel
/-- Rows 35424 to 35431. -/
theorem rows076 : run test 35424 8 = true := by decide +kernel
/-- Rows 35432 to 35439. -/
theorem rows077 : run test 35432 8 = true := by decide +kernel
/-- Rows 35440 to 35447. -/
theorem rows078 : run test 35440 8 = true := by decide +kernel
/-- Rows 35448 to 35455. -/
theorem rows079 : run test 35448 8 = true := by decide +kernel
/-- Rows 35456 to 35463. -/
theorem rows080 : run test 35456 8 = true := by decide +kernel
/-- Rows 35464 to 35471. -/
theorem rows081 : run test 35464 8 = true := by decide +kernel
/-- Rows 35472 to 35479. -/
theorem rows082 : run test 35472 8 = true := by decide +kernel
/-- Rows 35480 to 35487. -/
theorem rows083 : run test 35480 8 = true := by decide +kernel
/-- Rows 35488 to 35495. -/
theorem rows084 : run test 35488 8 = true := by decide +kernel
/-- Rows 35496 to 35503. -/
theorem rows085 : run test 35496 8 = true := by decide +kernel
/-- Rows 35504 to 35511. -/
theorem rows086 : run test 35504 8 = true := by decide +kernel
/-- Rows 35512 to 35519. -/
theorem rows087 : run test 35512 8 = true := by decide +kernel
/-- Rows 35520 to 35527. -/
theorem rows088 : run test 35520 8 = true := by decide +kernel
/-- Rows 35528 to 35535. -/
theorem rows089 : run test 35528 8 = true := by decide +kernel
/-- Rows 35536 to 35543. -/
theorem rows090 : run test 35536 8 = true := by decide +kernel
/-- Rows 35544 to 35551. -/
theorem rows091 : run test 35544 8 = true := by decide +kernel
/-- Rows 35552 to 35559. -/
theorem rows092 : run test 35552 8 = true := by decide +kernel
/-- Rows 35560 to 35567. -/
theorem rows093 : run test 35560 8 = true := by decide +kernel
/-- Rows 35568 to 35575. -/
theorem rows094 : run test 35568 8 = true := by decide +kernel
/-- Rows 35576 to 35583. -/
theorem rows095 : run test 35576 8 = true := by decide +kernel
/-- Rows 35584 to 35591. -/
theorem rows096 : run test 35584 8 = true := by decide +kernel
/-- Rows 35592 to 35599. -/
theorem rows097 : run test 35592 8 = true := by decide +kernel
/-- Rows 35600 to 35607. -/
theorem rows098 : run test 35600 8 = true := by decide +kernel
/-- Rows 35608 to 35615. -/
theorem rows099 : run test 35608 8 = true := by decide +kernel
/-- Rows 35616 to 35623. -/
theorem rows100 : run test 35616 8 = true := by decide +kernel
/-- Rows 35624 to 35631. -/
theorem rows101 : run test 35624 8 = true := by decide +kernel
/-- Rows 35632 to 35639. -/
theorem rows102 : run test 35632 8 = true := by decide +kernel
/-- Rows 35640 to 35647. -/
theorem rows103 : run test 35640 8 = true := by decide +kernel
/-- Rows 35648 to 35655. -/
theorem rows104 : run test 35648 8 = true := by decide +kernel
/-- Rows 35656 to 35663. -/
theorem rows105 : run test 35656 8 = true := by decide +kernel
/-- Rows 35664 to 35671. -/
theorem rows106 : run test 35664 8 = true := by decide +kernel
/-- Rows 35672 to 35679. -/
theorem rows107 : run test 35672 8 = true := by decide +kernel
/-- Rows 35680 to 35687. -/
theorem rows108 : run test 35680 8 = true := by decide +kernel
/-- Rows 35688 to 35695. -/
theorem rows109 : run test 35688 8 = true := by decide +kernel
/-- Rows 35696 to 35703. -/
theorem rows110 : run test 35696 8 = true := by decide +kernel
/-- Rows 35704 to 35711. -/
theorem rows111 : run test 35704 8 = true := by decide +kernel
/-- Rows 35712 to 35719. -/
theorem rows112 : run test 35712 8 = true := by decide +kernel
/-- Rows 35720 to 35727. -/
theorem rows113 : run test 35720 8 = true := by decide +kernel
/-- Rows 35728 to 35735. -/
theorem rows114 : run test 35728 8 = true := by decide +kernel
/-- Rows 35736 to 35743. -/
theorem rows115 : run test 35736 8 = true := by decide +kernel
/-- Rows 35744 to 35751. -/
theorem rows116 : run test 35744 8 = true := by decide +kernel
/-- Rows 35752 to 35759. -/
theorem rows117 : run test 35752 8 = true := by decide +kernel
/-- Rows 35760 to 35767. -/
theorem rows118 : run test 35760 8 = true := by decide +kernel
/-- Rows 35768 to 35775. -/
theorem rows119 : run test 35768 8 = true := by decide +kernel
/-- Rows 35776 to 35783. -/
theorem rows120 : run test 35776 8 = true := by decide +kernel
/-- Rows 35784 to 35791. -/
theorem rows121 : run test 35784 8 = true := by decide +kernel
/-- Rows 35792 to 35799. -/
theorem rows122 : run test 35792 8 = true := by decide +kernel
/-- Rows 35800 to 35807. -/
theorem rows123 : run test 35800 8 = true := by decide +kernel
/-- Rows 35808 to 35815. -/
theorem rows124 : run test 35808 8 = true := by decide +kernel
/-- Rows 35816 to 35823. -/
theorem rows125 : run test 35816 8 = true := by decide +kernel
/-- Rows 35824 to 35831. -/
theorem rows126 : run test 35824 8 = true := by decide +kernel
/-- Rows 35832 to 35839. -/
theorem rows127 : run test 35832 8 = true := by decide +kernel

/-- Rows 34816 to 34943 pass. -/
theorem upto0016 : Upto test 34816 128 :=
  Upto.nil (p := test) (a := 34816) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 34816 to 35071 pass. -/
theorem upto0032 : Upto test 34816 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 34816 to 35199 pass. -/
theorem upto0048 : Upto test 34816 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 34816 to 35327 pass. -/
theorem upto0064 : Upto test 34816 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 34816 to 35455 pass. -/
theorem upto0080 : Upto test 34816 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 34816 to 35583 pass. -/
theorem upto0096 : Upto test 34816 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 34816 to 35711 pass. -/
theorem upto0112 : Upto test 34816 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 34816 to 35839 pass. -/
theorem rows : Upto test 34816 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part034
