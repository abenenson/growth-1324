import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part001
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part004
import Growth1324.Upper.Data.Rows.Outputs.Part017
import Growth1324.Upper.Data.Rows.Outputs.Part020
import Growth1324.Upper.Data.Rows.Outputs.Part021
import Growth1324.Upper.Data.Rows.Outputs.Part022
import Growth1324.Upper.Data.Rows.Outputs.Part032

/-! Rows 38912 to 39935 of the row test, window 38 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part038` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part038
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[10,42,43,51,55,151,152,153,154,155],[38],[1,5,6,18,19],[321,322,323,
    324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,1373,1374,1375,1376,1377,1378,1379,1380,1381,1382,
    1383,1384,1385,1386,1387,1388,1389,1390,1391,1635,1636,1637,1638,1639,1640,1641,1642,1643,1644,1645,1646,1647,
    1648,1649,1650,1651,1652,1776,2557,2558,2559,2560,2561,2562,2563,2564,2565,2566,2567,2568,2569,2570,2571,2572,
    2573],[6,19],[193],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 55 (.fork 43 (.fork 42 (.fork 10 (.one 10 Edges.chunk00010) (.one 42
    Edges.chunk00042)) (.one 43 Edges.chunk00043)) (.fork 51 (.one 51 Edges.chunk00051) (.one 55 Edges.chunk00055)))
    (.fork 153 (.fork 152 (.fork 151 (.one 151 Edges.chunk00151) (.one 152 Edges.chunk00152)) (.one 153
    Edges.chunk00153)) (.fork 154 (.one 154 Edges.chunk00154) (.one 155 Edges.chunk00155))))
  gauge := ChunkTree.get (.one 38 Gauges.chunk00038)
  start := ChunkTree.get (.fork 6 (.fork 5 (.fork 1 (.one 1 OutputStarts.chunk00001) (.one 5
    OutputStarts.chunk00005)) (.one 6 OutputStarts.chunk00006)) (.fork 18 (.one 18 OutputStarts.chunk00018) (.one 19
    OutputStarts.chunk00019)))
  out := ChunkTree.get (.fork 1390 (.fork 339 (.fork 330 (.fork 325 (.fork 323 (.fork 322 (.fork 321 (.one 321
    Outputs.chunk00321) (.one 322 Outputs.chunk00322)) (.one 323 Outputs.chunk00323)) (.fork 324 (.one 324
    Outputs.chunk00324) (.one 325 Outputs.chunk00325))) (.fork 328 (.fork 327 (.fork 326 (.one 326
    Outputs.chunk00326) (.one 327 Outputs.chunk00327)) (.one 328 Outputs.chunk00328)) (.fork 329 (.one 329
    Outputs.chunk00329) (.one 330 Outputs.chunk00330)))) (.fork 335 (.fork 333 (.fork 332 (.fork 331 (.one 331
    Outputs.chunk00331) (.one 332 Outputs.chunk00332)) (.one 333 Outputs.chunk00333)) (.fork 334 (.one 334
    Outputs.chunk00334) (.one 335 Outputs.chunk00335))) (.fork 337 (.fork 336 (.one 336 Outputs.chunk00336) (.one 337
    Outputs.chunk00337)) (.fork 338 (.one 338 Outputs.chunk00338) (.one 339 Outputs.chunk00339))))) (.fork 1381
    (.fork 1377 (.fork 1375 (.fork 1374 (.fork 1373 (.one 1373 Outputs.chunk01373) (.one 1374 Outputs.chunk01374))
    (.one 1375 Outputs.chunk01375)) (.fork 1376 (.one 1376 Outputs.chunk01376) (.one 1377 Outputs.chunk01377)))
    (.fork 1379 (.fork 1378 (.one 1378 Outputs.chunk01378) (.one 1379 Outputs.chunk01379)) (.fork 1380 (.one 1380
    Outputs.chunk01380) (.one 1381 Outputs.chunk01381)))) (.fork 1386 (.fork 1384 (.fork 1383 (.fork 1382 (.one 1382
    Outputs.chunk01382) (.one 1383 Outputs.chunk01383)) (.one 1384 Outputs.chunk01384)) (.fork 1385 (.one 1385
    Outputs.chunk01385) (.one 1386 Outputs.chunk01386))) (.fork 1388 (.fork 1387 (.one 1387 Outputs.chunk01387)
    (.one 1388 Outputs.chunk01388)) (.fork 1389 (.one 1389 Outputs.chunk01389) (.one 1390 Outputs.chunk01390))))))
    (.fork 1652 (.fork 1643 (.fork 1638 (.fork 1636 (.fork 1635 (.fork 1391 (.one 1391 Outputs.chunk01391) (.one 1635
    Outputs.chunk01635)) (.one 1636 Outputs.chunk01636)) (.fork 1637 (.one 1637 Outputs.chunk01637) (.one 1638
    Outputs.chunk01638))) (.fork 1641 (.fork 1640 (.fork 1639 (.one 1639 Outputs.chunk01639) (.one 1640
    Outputs.chunk01640)) (.one 1641 Outputs.chunk01641)) (.fork 1642 (.one 1642 Outputs.chunk01642) (.one 1643
    Outputs.chunk01643)))) (.fork 1648 (.fork 1646 (.fork 1645 (.fork 1644 (.one 1644 Outputs.chunk01644) (.one 1645
    Outputs.chunk01645)) (.one 1646 Outputs.chunk01646)) (.fork 1647 (.one 1647 Outputs.chunk01647) (.one 1648
    Outputs.chunk01648))) (.fork 1650 (.fork 1649 (.one 1649 Outputs.chunk01649) (.one 1650 Outputs.chunk01650))
    (.fork 1651 (.one 1651 Outputs.chunk01651) (.one 1652 Outputs.chunk01652))))) (.fork 2564 (.fork 2560 (.fork 2558
    (.fork 2557 (.fork 1776 (.one 1776 Outputs.chunk01776) (.one 2557 Outputs.chunk02557)) (.one 2558
    Outputs.chunk02558)) (.fork 2559 (.one 2559 Outputs.chunk02559) (.one 2560 Outputs.chunk02560))) (.fork 2562
    (.fork 2561 (.one 2561 Outputs.chunk02561) (.one 2562 Outputs.chunk02562)) (.fork 2563 (.one 2563
    Outputs.chunk02563) (.one 2564 Outputs.chunk02564)))) (.fork 2569 (.fork 2567 (.fork 2566 (.fork 2565 (.one 2565
    Outputs.chunk02565) (.one 2566 Outputs.chunk02566)) (.one 2567 Outputs.chunk02567)) (.fork 2568 (.one 2568
    Outputs.chunk02568) (.one 2569 Outputs.chunk02569))) (.fork 2571 (.fork 2570 (.one 2570 Outputs.chunk02570)
    (.one 2571 Outputs.chunk02571)) (.fork 2572 (.one 2572 Outputs.chunk02572) (.one 2573 Outputs.chunk02573)))))))
  cstart := ChunkTree.get (.fork 6 (.one 6 CopyStarts.chunk00006) (.one 19 CopyStarts.chunk00019))
  copy := ChunkTree.get (.one 193 Copies.chunk00193)
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 38912 to 38919. -/
theorem rows000 : run test 38912 8 = true := by decide +kernel
/-- Rows 38920 to 38927. -/
theorem rows001 : run test 38920 8 = true := by decide +kernel
/-- Rows 38928 to 38935. -/
theorem rows002 : run test 38928 8 = true := by decide +kernel
/-- Rows 38936 to 38943. -/
theorem rows003 : run test 38936 8 = true := by decide +kernel
/-- Rows 38944 to 38951. -/
theorem rows004 : run test 38944 8 = true := by decide +kernel
/-- Rows 38952 to 38959. -/
theorem rows005 : run test 38952 8 = true := by decide +kernel
/-- Rows 38960 to 38967. -/
theorem rows006 : run test 38960 8 = true := by decide +kernel
/-- Rows 38968 to 38975. -/
theorem rows007 : run test 38968 8 = true := by decide +kernel
/-- Rows 38976 to 38983. -/
theorem rows008 : run test 38976 8 = true := by decide +kernel
/-- Rows 38984 to 38991. -/
theorem rows009 : run test 38984 8 = true := by decide +kernel
/-- Rows 38992 to 38999. -/
theorem rows010 : run test 38992 8 = true := by decide +kernel
/-- Rows 39000 to 39007. -/
theorem rows011 : run test 39000 8 = true := by decide +kernel
/-- Rows 39008 to 39015. -/
theorem rows012 : run test 39008 8 = true := by decide +kernel
/-- Rows 39016 to 39023. -/
theorem rows013 : run test 39016 8 = true := by decide +kernel
/-- Rows 39024 to 39031. -/
theorem rows014 : run test 39024 8 = true := by decide +kernel
/-- Rows 39032 to 39039. -/
theorem rows015 : run test 39032 8 = true := by decide +kernel
/-- Rows 39040 to 39047. -/
theorem rows016 : run test 39040 8 = true := by decide +kernel
/-- Rows 39048 to 39055. -/
theorem rows017 : run test 39048 8 = true := by decide +kernel
/-- Rows 39056 to 39063. -/
theorem rows018 : run test 39056 8 = true := by decide +kernel
/-- Rows 39064 to 39071. -/
theorem rows019 : run test 39064 8 = true := by decide +kernel
/-- Rows 39072 to 39079. -/
theorem rows020 : run test 39072 8 = true := by decide +kernel
/-- Rows 39080 to 39087. -/
theorem rows021 : run test 39080 8 = true := by decide +kernel
/-- Rows 39088 to 39095. -/
theorem rows022 : run test 39088 8 = true := by decide +kernel
/-- Rows 39096 to 39103. -/
theorem rows023 : run test 39096 8 = true := by decide +kernel
/-- Rows 39104 to 39111. -/
theorem rows024 : run test 39104 8 = true := by decide +kernel
/-- Rows 39112 to 39119. -/
theorem rows025 : run test 39112 8 = true := by decide +kernel
/-- Rows 39120 to 39127. -/
theorem rows026 : run test 39120 8 = true := by decide +kernel
/-- Rows 39128 to 39135. -/
theorem rows027 : run test 39128 8 = true := by decide +kernel
/-- Rows 39136 to 39143. -/
theorem rows028 : run test 39136 8 = true := by decide +kernel
/-- Rows 39144 to 39151. -/
theorem rows029 : run test 39144 8 = true := by decide +kernel
/-- Rows 39152 to 39159. -/
theorem rows030 : run test 39152 8 = true := by decide +kernel
/-- Rows 39160 to 39167. -/
theorem rows031 : run test 39160 8 = true := by decide +kernel
/-- Rows 39168 to 39175. -/
theorem rows032 : run test 39168 8 = true := by decide +kernel
/-- Rows 39176 to 39183. -/
theorem rows033 : run test 39176 8 = true := by decide +kernel
/-- Rows 39184 to 39191. -/
theorem rows034 : run test 39184 8 = true := by decide +kernel
/-- Rows 39192 to 39199. -/
theorem rows035 : run test 39192 8 = true := by decide +kernel
/-- Rows 39200 to 39207. -/
theorem rows036 : run test 39200 8 = true := by decide +kernel
/-- Rows 39208 to 39215. -/
theorem rows037 : run test 39208 8 = true := by decide +kernel
/-- Rows 39216 to 39223. -/
theorem rows038 : run test 39216 8 = true := by decide +kernel
/-- Rows 39224 to 39231. -/
theorem rows039 : run test 39224 8 = true := by decide +kernel
/-- Rows 39232 to 39239. -/
theorem rows040 : run test 39232 8 = true := by decide +kernel
/-- Rows 39240 to 39247. -/
theorem rows041 : run test 39240 8 = true := by decide +kernel
/-- Rows 39248 to 39255. -/
theorem rows042 : run test 39248 8 = true := by decide +kernel
/-- Rows 39256 to 39263. -/
theorem rows043 : run test 39256 8 = true := by decide +kernel
/-- Rows 39264 to 39271. -/
theorem rows044 : run test 39264 8 = true := by decide +kernel
/-- Rows 39272 to 39279. -/
theorem rows045 : run test 39272 8 = true := by decide +kernel
/-- Rows 39280 to 39287. -/
theorem rows046 : run test 39280 8 = true := by decide +kernel
/-- Rows 39288 to 39295. -/
theorem rows047 : run test 39288 8 = true := by decide +kernel
/-- Rows 39296 to 39303. -/
theorem rows048 : run test 39296 8 = true := by decide +kernel
/-- Rows 39304 to 39311. -/
theorem rows049 : run test 39304 8 = true := by decide +kernel
/-- Rows 39312 to 39319. -/
theorem rows050 : run test 39312 8 = true := by decide +kernel
/-- Rows 39320 to 39327. -/
theorem rows051 : run test 39320 8 = true := by decide +kernel
/-- Rows 39328 to 39335. -/
theorem rows052 : run test 39328 8 = true := by decide +kernel
/-- Rows 39336 to 39343. -/
theorem rows053 : run test 39336 8 = true := by decide +kernel
/-- Rows 39344 to 39351. -/
theorem rows054 : run test 39344 8 = true := by decide +kernel
/-- Rows 39352 to 39359. -/
theorem rows055 : run test 39352 8 = true := by decide +kernel
/-- Rows 39360 to 39367. -/
theorem rows056 : run test 39360 8 = true := by decide +kernel
/-- Rows 39368 to 39375. -/
theorem rows057 : run test 39368 8 = true := by decide +kernel
/-- Rows 39376 to 39383. -/
theorem rows058 : run test 39376 8 = true := by decide +kernel
/-- Rows 39384 to 39391. -/
theorem rows059 : run test 39384 8 = true := by decide +kernel
/-- Rows 39392 to 39399. -/
theorem rows060 : run test 39392 8 = true := by decide +kernel
/-- Rows 39400 to 39407. -/
theorem rows061 : run test 39400 8 = true := by decide +kernel
/-- Rows 39408 to 39415. -/
theorem rows062 : run test 39408 8 = true := by decide +kernel
/-- Rows 39416 to 39423. -/
theorem rows063 : run test 39416 8 = true := by decide +kernel
/-- Rows 39424 to 39431. -/
theorem rows064 : run test 39424 8 = true := by decide +kernel
/-- Rows 39432 to 39439. -/
theorem rows065 : run test 39432 8 = true := by decide +kernel
/-- Rows 39440 to 39447. -/
theorem rows066 : run test 39440 8 = true := by decide +kernel
/-- Rows 39448 to 39455. -/
theorem rows067 : run test 39448 8 = true := by decide +kernel
/-- Rows 39456 to 39463. -/
theorem rows068 : run test 39456 8 = true := by decide +kernel
/-- Rows 39464 to 39471. -/
theorem rows069 : run test 39464 8 = true := by decide +kernel
/-- Rows 39472 to 39479. -/
theorem rows070 : run test 39472 8 = true := by decide +kernel
/-- Rows 39480 to 39487. -/
theorem rows071 : run test 39480 8 = true := by decide +kernel
/-- Rows 39488 to 39495. -/
theorem rows072 : run test 39488 8 = true := by decide +kernel
/-- Rows 39496 to 39503. -/
theorem rows073 : run test 39496 8 = true := by decide +kernel
/-- Rows 39504 to 39511. -/
theorem rows074 : run test 39504 8 = true := by decide +kernel
/-- Rows 39512 to 39519. -/
theorem rows075 : run test 39512 8 = true := by decide +kernel
/-- Rows 39520 to 39527. -/
theorem rows076 : run test 39520 8 = true := by decide +kernel
/-- Rows 39528 to 39535. -/
theorem rows077 : run test 39528 8 = true := by decide +kernel
/-- Rows 39536 to 39543. -/
theorem rows078 : run test 39536 8 = true := by decide +kernel
/-- Rows 39544 to 39551. -/
theorem rows079 : run test 39544 8 = true := by decide +kernel
/-- Rows 39552 to 39559. -/
theorem rows080 : run test 39552 8 = true := by decide +kernel
/-- Rows 39560 to 39567. -/
theorem rows081 : run test 39560 8 = true := by decide +kernel
/-- Rows 39568 to 39575. -/
theorem rows082 : run test 39568 8 = true := by decide +kernel
/-- Rows 39576 to 39583. -/
theorem rows083 : run test 39576 8 = true := by decide +kernel
/-- Rows 39584 to 39591. -/
theorem rows084 : run test 39584 8 = true := by decide +kernel
/-- Rows 39592 to 39599. -/
theorem rows085 : run test 39592 8 = true := by decide +kernel
/-- Rows 39600 to 39607. -/
theorem rows086 : run test 39600 8 = true := by decide +kernel
/-- Rows 39608 to 39615. -/
theorem rows087 : run test 39608 8 = true := by decide +kernel
/-- Rows 39616 to 39623. -/
theorem rows088 : run test 39616 8 = true := by decide +kernel
/-- Rows 39624 to 39631. -/
theorem rows089 : run test 39624 8 = true := by decide +kernel
/-- Rows 39632 to 39639. -/
theorem rows090 : run test 39632 8 = true := by decide +kernel
/-- Rows 39640 to 39647. -/
theorem rows091 : run test 39640 8 = true := by decide +kernel
/-- Rows 39648 to 39655. -/
theorem rows092 : run test 39648 8 = true := by decide +kernel
/-- Rows 39656 to 39663. -/
theorem rows093 : run test 39656 8 = true := by decide +kernel
/-- Rows 39664 to 39671. -/
theorem rows094 : run test 39664 8 = true := by decide +kernel
/-- Rows 39672 to 39679. -/
theorem rows095 : run test 39672 8 = true := by decide +kernel
/-- Rows 39680 to 39687. -/
theorem rows096 : run test 39680 8 = true := by decide +kernel
/-- Rows 39688 to 39695. -/
theorem rows097 : run test 39688 8 = true := by decide +kernel
/-- Rows 39696 to 39703. -/
theorem rows098 : run test 39696 8 = true := by decide +kernel
/-- Rows 39704 to 39711. -/
theorem rows099 : run test 39704 8 = true := by decide +kernel
/-- Rows 39712 to 39719. -/
theorem rows100 : run test 39712 8 = true := by decide +kernel
/-- Rows 39720 to 39727. -/
theorem rows101 : run test 39720 8 = true := by decide +kernel
/-- Rows 39728 to 39735. -/
theorem rows102 : run test 39728 8 = true := by decide +kernel
/-- Rows 39736 to 39743. -/
theorem rows103 : run test 39736 8 = true := by decide +kernel
/-- Rows 39744 to 39751. -/
theorem rows104 : run test 39744 8 = true := by decide +kernel
/-- Rows 39752 to 39759. -/
theorem rows105 : run test 39752 8 = true := by decide +kernel
/-- Rows 39760 to 39767. -/
theorem rows106 : run test 39760 8 = true := by decide +kernel
/-- Rows 39768 to 39775. -/
theorem rows107 : run test 39768 8 = true := by decide +kernel
/-- Rows 39776 to 39783. -/
theorem rows108 : run test 39776 8 = true := by decide +kernel
/-- Rows 39784 to 39791. -/
theorem rows109 : run test 39784 8 = true := by decide +kernel
/-- Rows 39792 to 39799. -/
theorem rows110 : run test 39792 8 = true := by decide +kernel
/-- Rows 39800 to 39807. -/
theorem rows111 : run test 39800 8 = true := by decide +kernel
/-- Rows 39808 to 39815. -/
theorem rows112 : run test 39808 8 = true := by decide +kernel
/-- Rows 39816 to 39823. -/
theorem rows113 : run test 39816 8 = true := by decide +kernel
/-- Rows 39824 to 39831. -/
theorem rows114 : run test 39824 8 = true := by decide +kernel
/-- Rows 39832 to 39839. -/
theorem rows115 : run test 39832 8 = true := by decide +kernel
/-- Rows 39840 to 39847. -/
theorem rows116 : run test 39840 8 = true := by decide +kernel
/-- Rows 39848 to 39855. -/
theorem rows117 : run test 39848 8 = true := by decide +kernel
/-- Rows 39856 to 39863. -/
theorem rows118 : run test 39856 8 = true := by decide +kernel
/-- Rows 39864 to 39871. -/
theorem rows119 : run test 39864 8 = true := by decide +kernel
/-- Rows 39872 to 39879. -/
theorem rows120 : run test 39872 8 = true := by decide +kernel
/-- Rows 39880 to 39887. -/
theorem rows121 : run test 39880 8 = true := by decide +kernel
/-- Rows 39888 to 39895. -/
theorem rows122 : run test 39888 8 = true := by decide +kernel
/-- Rows 39896 to 39903. -/
theorem rows123 : run test 39896 8 = true := by decide +kernel
/-- Rows 39904 to 39911. -/
theorem rows124 : run test 39904 8 = true := by decide +kernel
/-- Rows 39912 to 39919. -/
theorem rows125 : run test 39912 8 = true := by decide +kernel
/-- Rows 39920 to 39927. -/
theorem rows126 : run test 39920 8 = true := by decide +kernel
/-- Rows 39928 to 39935. -/
theorem rows127 : run test 39928 8 = true := by decide +kernel

/-- Rows 38912 to 39039 pass. -/
theorem upto0016 : Upto test 38912 128 :=
  Upto.nil (p := test) (a := 38912) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 38912 to 39167 pass. -/
theorem upto0032 : Upto test 38912 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 38912 to 39295 pass. -/
theorem upto0048 : Upto test 38912 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 38912 to 39423 pass. -/
theorem upto0064 : Upto test 38912 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 38912 to 39551 pass. -/
theorem upto0080 : Upto test 38912 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 38912 to 39679 pass. -/
theorem upto0096 : Upto test 38912 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 38912 to 39807 pass. -/
theorem upto0112 : Upto test 38912 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 38912 to 39935 pass. -/
theorem rows : Upto test 38912 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part038
