import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part001
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part003
import Growth1324.Upper.Data.Rows.Outputs.Part017
import Growth1324.Upper.Data.Rows.Outputs.Part021
import Growth1324.Upper.Data.Rows.Outputs.Part022
import Growth1324.Upper.Data.Rows.Outputs.Part032

/-! Rows 36864 to 37887 of the row test, window 36 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part036` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part036
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[8,9,41,42,52,53,143,144,145,146,147],[36],[1,5,6,17,18],[279,280,281,
    282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,1331,1332,1333,1334,1335,1336,1337,1338,1339,
    1340,1341,1342,1343,1344,1345,1346,1347,1348,1349,1664,1665,1666,1667,1668,1669,1671,1672,1673,1674,1675,1676,
    1677,1678,1679,1680,1681,1712,1719,2525,2526,2527,2528,2529,2530,2531,2532,2533,2534,2535,2536,2537,2538,2539,
    2540,2541],[6,18],[191],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 53 (.fork 41 (.fork 9 (.fork 8 (.one 8 Edges.chunk00008) (.one 9 Edges.chunk00009))
    (.one 41 Edges.chunk00041)) (.fork 52 (.fork 42 (.one 42 Edges.chunk00042) (.one 52 Edges.chunk00052)) (.one 53
    Edges.chunk00053))) (.fork 145 (.fork 144 (.fork 143 (.one 143 Edges.chunk00143) (.one 144 Edges.chunk00144))
    (.one 145 Edges.chunk00145)) (.fork 146 (.one 146 Edges.chunk00146) (.one 147 Edges.chunk00147))))
  gauge := ChunkTree.get (.one 36 Gauges.chunk00036)
  start := ChunkTree.get (.fork 6 (.fork 5 (.fork 1 (.one 1 OutputStarts.chunk00001) (.one 5
    OutputStarts.chunk00005)) (.one 6 OutputStarts.chunk00006)) (.fork 17 (.one 17 OutputStarts.chunk00017) (.one 18
    OutputStarts.chunk00018)))
  out := ChunkTree.get (.fork 1348 (.fork 297 (.fork 288 (.fork 283 (.fork 281 (.fork 280 (.fork 279 (.one 279
    Outputs.chunk00279) (.one 280 Outputs.chunk00280)) (.one 281 Outputs.chunk00281)) (.fork 282 (.one 282
    Outputs.chunk00282) (.one 283 Outputs.chunk00283))) (.fork 286 (.fork 285 (.fork 284 (.one 284
    Outputs.chunk00284) (.one 285 Outputs.chunk00285)) (.one 286 Outputs.chunk00286)) (.fork 287 (.one 287
    Outputs.chunk00287) (.one 288 Outputs.chunk00288)))) (.fork 293 (.fork 291 (.fork 290 (.fork 289 (.one 289
    Outputs.chunk00289) (.one 290 Outputs.chunk00290)) (.one 291 Outputs.chunk00291)) (.fork 292 (.one 292
    Outputs.chunk00292) (.one 293 Outputs.chunk00293))) (.fork 295 (.fork 294 (.one 294 Outputs.chunk00294) (.one 295
    Outputs.chunk00295)) (.fork 296 (.one 296 Outputs.chunk00296) (.one 297 Outputs.chunk00297))))) (.fork 1339
    (.fork 1334 (.fork 1332 (.fork 1331 (.fork 298 (.one 298 Outputs.chunk00298) (.one 1331 Outputs.chunk01331))
    (.one 1332 Outputs.chunk01332)) (.fork 1333 (.one 1333 Outputs.chunk01333) (.one 1334 Outputs.chunk01334)))
    (.fork 1337 (.fork 1336 (.fork 1335 (.one 1335 Outputs.chunk01335) (.one 1336 Outputs.chunk01336)) (.one 1337
    Outputs.chunk01337)) (.fork 1338 (.one 1338 Outputs.chunk01338) (.one 1339 Outputs.chunk01339)))) (.fork 1344
    (.fork 1342 (.fork 1341 (.fork 1340 (.one 1340 Outputs.chunk01340) (.one 1341 Outputs.chunk01341)) (.one 1342
    Outputs.chunk01342)) (.fork 1343 (.one 1343 Outputs.chunk01343) (.one 1344 Outputs.chunk01344))) (.fork 1346
    (.fork 1345 (.one 1345 Outputs.chunk01345) (.one 1346 Outputs.chunk01346)) (.fork 1347 (.one 1347
    Outputs.chunk01347) (.one 1348 Outputs.chunk01348)))))) (.fork 1712 (.fork 1673 (.fork 1667 (.fork 1665
    (.fork 1664 (.fork 1349 (.one 1349 Outputs.chunk01349) (.one 1664 Outputs.chunk01664)) (.one 1665
    Outputs.chunk01665)) (.fork 1666 (.one 1666 Outputs.chunk01666) (.one 1667 Outputs.chunk01667))) (.fork 1671
    (.fork 1669 (.fork 1668 (.one 1668 Outputs.chunk01668) (.one 1669 Outputs.chunk01669)) (.one 1671
    Outputs.chunk01671)) (.fork 1672 (.one 1672 Outputs.chunk01672) (.one 1673 Outputs.chunk01673)))) (.fork 1678
    (.fork 1676 (.fork 1675 (.fork 1674 (.one 1674 Outputs.chunk01674) (.one 1675 Outputs.chunk01675)) (.one 1676
    Outputs.chunk01676)) (.fork 1677 (.one 1677 Outputs.chunk01677) (.one 1678 Outputs.chunk01678))) (.fork 1680
    (.fork 1679 (.one 1679 Outputs.chunk01679) (.one 1680 Outputs.chunk01680)) (.fork 1681 (.one 1681
    Outputs.chunk01681) (.one 1712 Outputs.chunk01712))))) (.fork 2532 (.fork 2528 (.fork 2526 (.fork 2525
    (.fork 1719 (.one 1719 Outputs.chunk01719) (.one 2525 Outputs.chunk02525)) (.one 2526 Outputs.chunk02526))
    (.fork 2527 (.one 2527 Outputs.chunk02527) (.one 2528 Outputs.chunk02528))) (.fork 2530 (.fork 2529 (.one 2529
    Outputs.chunk02529) (.one 2530 Outputs.chunk02530)) (.fork 2531 (.one 2531 Outputs.chunk02531) (.one 2532
    Outputs.chunk02532)))) (.fork 2537 (.fork 2535 (.fork 2534 (.fork 2533 (.one 2533 Outputs.chunk02533) (.one 2534
    Outputs.chunk02534)) (.one 2535 Outputs.chunk02535)) (.fork 2536 (.one 2536 Outputs.chunk02536) (.one 2537
    Outputs.chunk02537))) (.fork 2539 (.fork 2538 (.one 2538 Outputs.chunk02538) (.one 2539 Outputs.chunk02539))
    (.fork 2540 (.one 2540 Outputs.chunk02540) (.one 2541 Outputs.chunk02541)))))))
  cstart := ChunkTree.get (.fork 6 (.one 6 CopyStarts.chunk00006) (.one 18 CopyStarts.chunk00018))
  copy := ChunkTree.get (.one 191 Copies.chunk00191)
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 36864 to 36871. -/
theorem rows000 : run test 36864 8 = true := by decide +kernel
/-- Rows 36872 to 36879. -/
theorem rows001 : run test 36872 8 = true := by decide +kernel
/-- Rows 36880 to 36887. -/
theorem rows002 : run test 36880 8 = true := by decide +kernel
/-- Rows 36888 to 36895. -/
theorem rows003 : run test 36888 8 = true := by decide +kernel
/-- Rows 36896 to 36903. -/
theorem rows004 : run test 36896 8 = true := by decide +kernel
/-- Rows 36904 to 36911. -/
theorem rows005 : run test 36904 8 = true := by decide +kernel
/-- Rows 36912 to 36919. -/
theorem rows006 : run test 36912 8 = true := by decide +kernel
/-- Rows 36920 to 36927. -/
theorem rows007 : run test 36920 8 = true := by decide +kernel
/-- Rows 36928 to 36935. -/
theorem rows008 : run test 36928 8 = true := by decide +kernel
/-- Rows 36936 to 36943. -/
theorem rows009 : run test 36936 8 = true := by decide +kernel
/-- Rows 36944 to 36951. -/
theorem rows010 : run test 36944 8 = true := by decide +kernel
/-- Rows 36952 to 36959. -/
theorem rows011 : run test 36952 8 = true := by decide +kernel
/-- Rows 36960 to 36967. -/
theorem rows012 : run test 36960 8 = true := by decide +kernel
/-- Rows 36968 to 36975. -/
theorem rows013 : run test 36968 8 = true := by decide +kernel
/-- Rows 36976 to 36983. -/
theorem rows014 : run test 36976 8 = true := by decide +kernel
/-- Rows 36984 to 36991. -/
theorem rows015 : run test 36984 8 = true := by decide +kernel
/-- Rows 36992 to 36999. -/
theorem rows016 : run test 36992 8 = true := by decide +kernel
/-- Rows 37000 to 37007. -/
theorem rows017 : run test 37000 8 = true := by decide +kernel
/-- Rows 37008 to 37015. -/
theorem rows018 : run test 37008 8 = true := by decide +kernel
/-- Rows 37016 to 37023. -/
theorem rows019 : run test 37016 8 = true := by decide +kernel
/-- Rows 37024 to 37031. -/
theorem rows020 : run test 37024 8 = true := by decide +kernel
/-- Rows 37032 to 37039. -/
theorem rows021 : run test 37032 8 = true := by decide +kernel
/-- Rows 37040 to 37047. -/
theorem rows022 : run test 37040 8 = true := by decide +kernel
/-- Rows 37048 to 37055. -/
theorem rows023 : run test 37048 8 = true := by decide +kernel
/-- Rows 37056 to 37063. -/
theorem rows024 : run test 37056 8 = true := by decide +kernel
/-- Rows 37064 to 37071. -/
theorem rows025 : run test 37064 8 = true := by decide +kernel
/-- Rows 37072 to 37079. -/
theorem rows026 : run test 37072 8 = true := by decide +kernel
/-- Rows 37080 to 37087. -/
theorem rows027 : run test 37080 8 = true := by decide +kernel
/-- Rows 37088 to 37095. -/
theorem rows028 : run test 37088 8 = true := by decide +kernel
/-- Rows 37096 to 37103. -/
theorem rows029 : run test 37096 8 = true := by decide +kernel
/-- Rows 37104 to 37111. -/
theorem rows030 : run test 37104 8 = true := by decide +kernel
/-- Rows 37112 to 37119. -/
theorem rows031 : run test 37112 8 = true := by decide +kernel
/-- Rows 37120 to 37127. -/
theorem rows032 : run test 37120 8 = true := by decide +kernel
/-- Rows 37128 to 37135. -/
theorem rows033 : run test 37128 8 = true := by decide +kernel
/-- Rows 37136 to 37143. -/
theorem rows034 : run test 37136 8 = true := by decide +kernel
/-- Rows 37144 to 37151. -/
theorem rows035 : run test 37144 8 = true := by decide +kernel
/-- Rows 37152 to 37159. -/
theorem rows036 : run test 37152 8 = true := by decide +kernel
/-- Rows 37160 to 37167. -/
theorem rows037 : run test 37160 8 = true := by decide +kernel
/-- Rows 37168 to 37175. -/
theorem rows038 : run test 37168 8 = true := by decide +kernel
/-- Rows 37176 to 37183. -/
theorem rows039 : run test 37176 8 = true := by decide +kernel
/-- Rows 37184 to 37191. -/
theorem rows040 : run test 37184 8 = true := by decide +kernel
/-- Rows 37192 to 37199. -/
theorem rows041 : run test 37192 8 = true := by decide +kernel
/-- Rows 37200 to 37207. -/
theorem rows042 : run test 37200 8 = true := by decide +kernel
/-- Rows 37208 to 37215. -/
theorem rows043 : run test 37208 8 = true := by decide +kernel
/-- Rows 37216 to 37223. -/
theorem rows044 : run test 37216 8 = true := by decide +kernel
/-- Rows 37224 to 37231. -/
theorem rows045 : run test 37224 8 = true := by decide +kernel
/-- Rows 37232 to 37239. -/
theorem rows046 : run test 37232 8 = true := by decide +kernel
/-- Rows 37240 to 37247. -/
theorem rows047 : run test 37240 8 = true := by decide +kernel
/-- Rows 37248 to 37255. -/
theorem rows048 : run test 37248 8 = true := by decide +kernel
/-- Rows 37256 to 37263. -/
theorem rows049 : run test 37256 8 = true := by decide +kernel
/-- Rows 37264 to 37271. -/
theorem rows050 : run test 37264 8 = true := by decide +kernel
/-- Rows 37272 to 37279. -/
theorem rows051 : run test 37272 8 = true := by decide +kernel
/-- Rows 37280 to 37287. -/
theorem rows052 : run test 37280 8 = true := by decide +kernel
/-- Rows 37288 to 37295. -/
theorem rows053 : run test 37288 8 = true := by decide +kernel
/-- Rows 37296 to 37303. -/
theorem rows054 : run test 37296 8 = true := by decide +kernel
/-- Rows 37304 to 37311. -/
theorem rows055 : run test 37304 8 = true := by decide +kernel
/-- Rows 37312 to 37319. -/
theorem rows056 : run test 37312 8 = true := by decide +kernel
/-- Rows 37320 to 37327. -/
theorem rows057 : run test 37320 8 = true := by decide +kernel
/-- Rows 37328 to 37335. -/
theorem rows058 : run test 37328 8 = true := by decide +kernel
/-- Rows 37336 to 37343. -/
theorem rows059 : run test 37336 8 = true := by decide +kernel
/-- Rows 37344 to 37351. -/
theorem rows060 : run test 37344 8 = true := by decide +kernel
/-- Rows 37352 to 37359. -/
theorem rows061 : run test 37352 8 = true := by decide +kernel
/-- Rows 37360 to 37367. -/
theorem rows062 : run test 37360 8 = true := by decide +kernel
/-- Rows 37368 to 37375. -/
theorem rows063 : run test 37368 8 = true := by decide +kernel
/-- Rows 37376 to 37383. -/
theorem rows064 : run test 37376 8 = true := by decide +kernel
/-- Rows 37384 to 37391. -/
theorem rows065 : run test 37384 8 = true := by decide +kernel
/-- Rows 37392 to 37399. -/
theorem rows066 : run test 37392 8 = true := by decide +kernel
/-- Rows 37400 to 37407. -/
theorem rows067 : run test 37400 8 = true := by decide +kernel
/-- Rows 37408 to 37415. -/
theorem rows068 : run test 37408 8 = true := by decide +kernel
/-- Rows 37416 to 37423. -/
theorem rows069 : run test 37416 8 = true := by decide +kernel
/-- Rows 37424 to 37431. -/
theorem rows070 : run test 37424 8 = true := by decide +kernel
/-- Rows 37432 to 37439. -/
theorem rows071 : run test 37432 8 = true := by decide +kernel
/-- Rows 37440 to 37447. -/
theorem rows072 : run test 37440 8 = true := by decide +kernel
/-- Rows 37448 to 37455. -/
theorem rows073 : run test 37448 8 = true := by decide +kernel
/-- Rows 37456 to 37463. -/
theorem rows074 : run test 37456 8 = true := by decide +kernel
/-- Rows 37464 to 37471. -/
theorem rows075 : run test 37464 8 = true := by decide +kernel
/-- Rows 37472 to 37479. -/
theorem rows076 : run test 37472 8 = true := by decide +kernel
/-- Rows 37480 to 37487. -/
theorem rows077 : run test 37480 8 = true := by decide +kernel
/-- Rows 37488 to 37495. -/
theorem rows078 : run test 37488 8 = true := by decide +kernel
/-- Rows 37496 to 37503. -/
theorem rows079 : run test 37496 8 = true := by decide +kernel
/-- Rows 37504 to 37511. -/
theorem rows080 : run test 37504 8 = true := by decide +kernel
/-- Rows 37512 to 37519. -/
theorem rows081 : run test 37512 8 = true := by decide +kernel
/-- Rows 37520 to 37527. -/
theorem rows082 : run test 37520 8 = true := by decide +kernel
/-- Rows 37528 to 37535. -/
theorem rows083 : run test 37528 8 = true := by decide +kernel
/-- Rows 37536 to 37543. -/
theorem rows084 : run test 37536 8 = true := by decide +kernel
/-- Rows 37544 to 37551. -/
theorem rows085 : run test 37544 8 = true := by decide +kernel
/-- Rows 37552 to 37559. -/
theorem rows086 : run test 37552 8 = true := by decide +kernel
/-- Rows 37560 to 37567. -/
theorem rows087 : run test 37560 8 = true := by decide +kernel
/-- Rows 37568 to 37575. -/
theorem rows088 : run test 37568 8 = true := by decide +kernel
/-- Rows 37576 to 37583. -/
theorem rows089 : run test 37576 8 = true := by decide +kernel
/-- Rows 37584 to 37591. -/
theorem rows090 : run test 37584 8 = true := by decide +kernel
/-- Rows 37592 to 37599. -/
theorem rows091 : run test 37592 8 = true := by decide +kernel
/-- Rows 37600 to 37607. -/
theorem rows092 : run test 37600 8 = true := by decide +kernel
/-- Rows 37608 to 37615. -/
theorem rows093 : run test 37608 8 = true := by decide +kernel
/-- Rows 37616 to 37623. -/
theorem rows094 : run test 37616 8 = true := by decide +kernel
/-- Rows 37624 to 37631. -/
theorem rows095 : run test 37624 8 = true := by decide +kernel
/-- Rows 37632 to 37639. -/
theorem rows096 : run test 37632 8 = true := by decide +kernel
/-- Rows 37640 to 37647. -/
theorem rows097 : run test 37640 8 = true := by decide +kernel
/-- Rows 37648 to 37655. -/
theorem rows098 : run test 37648 8 = true := by decide +kernel
/-- Rows 37656 to 37663. -/
theorem rows099 : run test 37656 8 = true := by decide +kernel
/-- Rows 37664 to 37671. -/
theorem rows100 : run test 37664 8 = true := by decide +kernel
/-- Rows 37672 to 37679. -/
theorem rows101 : run test 37672 8 = true := by decide +kernel
/-- Rows 37680 to 37687. -/
theorem rows102 : run test 37680 8 = true := by decide +kernel
/-- Rows 37688 to 37695. -/
theorem rows103 : run test 37688 8 = true := by decide +kernel
/-- Rows 37696 to 37703. -/
theorem rows104 : run test 37696 8 = true := by decide +kernel
/-- Rows 37704 to 37711. -/
theorem rows105 : run test 37704 8 = true := by decide +kernel
/-- Rows 37712 to 37719. -/
theorem rows106 : run test 37712 8 = true := by decide +kernel
/-- Rows 37720 to 37727. -/
theorem rows107 : run test 37720 8 = true := by decide +kernel
/-- Rows 37728 to 37735. -/
theorem rows108 : run test 37728 8 = true := by decide +kernel
/-- Rows 37736 to 37743. -/
theorem rows109 : run test 37736 8 = true := by decide +kernel
/-- Rows 37744 to 37751. -/
theorem rows110 : run test 37744 8 = true := by decide +kernel
/-- Rows 37752 to 37759. -/
theorem rows111 : run test 37752 8 = true := by decide +kernel
/-- Rows 37760 to 37767. -/
theorem rows112 : run test 37760 8 = true := by decide +kernel
/-- Rows 37768 to 37775. -/
theorem rows113 : run test 37768 8 = true := by decide +kernel
/-- Rows 37776 to 37783. -/
theorem rows114 : run test 37776 8 = true := by decide +kernel
/-- Rows 37784 to 37791. -/
theorem rows115 : run test 37784 8 = true := by decide +kernel
/-- Rows 37792 to 37799. -/
theorem rows116 : run test 37792 8 = true := by decide +kernel
/-- Rows 37800 to 37807. -/
theorem rows117 : run test 37800 8 = true := by decide +kernel
/-- Rows 37808 to 37815. -/
theorem rows118 : run test 37808 8 = true := by decide +kernel
/-- Rows 37816 to 37823. -/
theorem rows119 : run test 37816 8 = true := by decide +kernel
/-- Rows 37824 to 37831. -/
theorem rows120 : run test 37824 8 = true := by decide +kernel
/-- Rows 37832 to 37839. -/
theorem rows121 : run test 37832 8 = true := by decide +kernel
/-- Rows 37840 to 37847. -/
theorem rows122 : run test 37840 8 = true := by decide +kernel
/-- Rows 37848 to 37855. -/
theorem rows123 : run test 37848 8 = true := by decide +kernel
/-- Rows 37856 to 37863. -/
theorem rows124 : run test 37856 8 = true := by decide +kernel
/-- Rows 37864 to 37871. -/
theorem rows125 : run test 37864 8 = true := by decide +kernel
/-- Rows 37872 to 37879. -/
theorem rows126 : run test 37872 8 = true := by decide +kernel
/-- Rows 37880 to 37887. -/
theorem rows127 : run test 37880 8 = true := by decide +kernel

/-- Rows 36864 to 36991 pass. -/
theorem upto0016 : Upto test 36864 128 :=
  Upto.nil (p := test) (a := 36864) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 36864 to 37119 pass. -/
theorem upto0032 : Upto test 36864 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 36864 to 37247 pass. -/
theorem upto0048 : Upto test 36864 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 36864 to 37375 pass. -/
theorem upto0064 : Upto test 36864 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 36864 to 37503 pass. -/
theorem upto0080 : Upto test 36864 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 36864 to 37631 pass. -/
theorem upto0096 : Upto test 36864 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 36864 to 37759 pass. -/
theorem upto0112 : Upto test 36864 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 36864 to 37887 pass. -/
theorem rows : Upto test 36864 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part036
