import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part001
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part002
import Growth1324.Upper.Data.Rows.Outputs.Part016
import Growth1324.Upper.Data.Rows.Outputs.Part019
import Growth1324.Upper.Data.Rows.Outputs.Part020
import Growth1324.Upper.Data.Rows.Outputs.Part031

/-! Rows 33792 to 34815 of the row test, window 33 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part033` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part033
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[6,7,39,48,49,50,130,131,132,133,134,135],[33],[0,4,6,16,17],[204,205,
    206,207,208,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,1259,1262,1263,1264,1265,1266,
    1267,1268,1269,1270,1271,1272,1273,1274,1275,1276,1277,1278,1279,1554,1555,1556,1557,1558,1559,1560,1561,1562,
    1563,1564,1565,1566,1567,1568,1569,1570,1571,1572,1573,1574,1575,1576,1577,1578,1579,1580,1581,1582,1589,1596,
    1603,1610,2472,2473,2474,2475,2476,2477,2478,2479,2480,2481,2482,2483,2484,2485,2486,2487,2488,2489,2490,2491,
    2492,2493],[6,16,17],[190,191],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 50 (.fork 39 (.fork 7 (.fork 6 (.one 6 Edges.chunk00006) (.one 7 Edges.chunk00007))
    (.one 39 Edges.chunk00039)) (.fork 49 (.fork 48 (.one 48 Edges.chunk00048) (.one 49 Edges.chunk00049)) (.one 50
    Edges.chunk00050))) (.fork 132 (.fork 131 (.fork 130 (.one 130 Edges.chunk00130) (.one 131 Edges.chunk00131))
    (.one 132 Edges.chunk00132)) (.fork 134 (.fork 133 (.one 133 Edges.chunk00133) (.one 134 Edges.chunk00134))
    (.one 135 Edges.chunk00135))))
  gauge := ChunkTree.get (.one 33 Gauges.chunk00033)
  start := ChunkTree.get (.fork 6 (.fork 4 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 4
    OutputStarts.chunk00004)) (.one 6 OutputStarts.chunk00006)) (.fork 16 (.one 16 OutputStarts.chunk00016) (.one 17
    OutputStarts.chunk00017)))
  out := ChunkTree.get (.fork 1560 (.fork 1262 (.fork 218 (.fork 212 (.fork 207 (.fork 205 (.fork 204 (.one 204
    Outputs.chunk00204) (.one 205 Outputs.chunk00205)) (.fork 206 (.one 206 Outputs.chunk00206) (.one 207
    Outputs.chunk00207))) (.fork 211 (.fork 208 (.one 208 Outputs.chunk00208) (.one 211 Outputs.chunk00211))
    (.one 212 Outputs.chunk00212))) (.fork 215 (.fork 214 (.fork 213 (.one 213 Outputs.chunk00213) (.one 214
    Outputs.chunk00214)) (.one 215 Outputs.chunk00215)) (.fork 217 (.fork 216 (.one 216 Outputs.chunk00216) (.one 217
    Outputs.chunk00217)) (.one 218 Outputs.chunk00218)))) (.fork 224 (.fork 221 (.fork 220 (.fork 219 (.one 219
    Outputs.chunk00219) (.one 220 Outputs.chunk00220)) (.one 221 Outputs.chunk00221)) (.fork 223 (.fork 222 (.one 222
    Outputs.chunk00222) (.one 223 Outputs.chunk00223)) (.one 224 Outputs.chunk00224))) (.fork 227 (.fork 226
    (.fork 225 (.one 225 Outputs.chunk00225) (.one 226 Outputs.chunk00226)) (.one 227 Outputs.chunk00227))
    (.fork 1259 (.fork 228 (.one 228 Outputs.chunk00228) (.one 1259 Outputs.chunk01259)) (.one 1262
    Outputs.chunk01262))))) (.fork 1274 (.fork 1268 (.fork 1265 (.fork 1264 (.fork 1263 (.one 1263
    Outputs.chunk01263) (.one 1264 Outputs.chunk01264)) (.one 1265 Outputs.chunk01265)) (.fork 1267 (.fork 1266
    (.one 1266 Outputs.chunk01266) (.one 1267 Outputs.chunk01267)) (.one 1268 Outputs.chunk01268))) (.fork 1271
    (.fork 1270 (.fork 1269 (.one 1269 Outputs.chunk01269) (.one 1270 Outputs.chunk01270)) (.one 1271
    Outputs.chunk01271)) (.fork 1273 (.fork 1272 (.one 1272 Outputs.chunk01272) (.one 1273 Outputs.chunk01273))
    (.one 1274 Outputs.chunk01274)))) (.fork 1554 (.fork 1277 (.fork 1276 (.fork 1275 (.one 1275 Outputs.chunk01275)
    (.one 1276 Outputs.chunk01276)) (.one 1277 Outputs.chunk01277)) (.fork 1279 (.fork 1278 (.one 1278
    Outputs.chunk01278) (.one 1279 Outputs.chunk01279)) (.one 1554 Outputs.chunk01554))) (.fork 1557 (.fork 1556
    (.fork 1555 (.one 1555 Outputs.chunk01555) (.one 1556 Outputs.chunk01556)) (.one 1557 Outputs.chunk01557))
    (.fork 1559 (.fork 1558 (.one 1558 Outputs.chunk01558) (.one 1559 Outputs.chunk01559)) (.one 1560
    Outputs.chunk01560)))))) (.fork 1596 (.fork 1572 (.fork 1566 (.fork 1563 (.fork 1562 (.fork 1561 (.one 1561
    Outputs.chunk01561) (.one 1562 Outputs.chunk01562)) (.one 1563 Outputs.chunk01563)) (.fork 1565 (.fork 1564
    (.one 1564 Outputs.chunk01564) (.one 1565 Outputs.chunk01565)) (.one 1566 Outputs.chunk01566))) (.fork 1569
    (.fork 1568 (.fork 1567 (.one 1567 Outputs.chunk01567) (.one 1568 Outputs.chunk01568)) (.one 1569
    Outputs.chunk01569)) (.fork 1571 (.fork 1570 (.one 1570 Outputs.chunk01570) (.one 1571 Outputs.chunk01571))
    (.one 1572 Outputs.chunk01572)))) (.fork 1578 (.fork 1575 (.fork 1574 (.fork 1573 (.one 1573 Outputs.chunk01573)
    (.one 1574 Outputs.chunk01574)) (.one 1575 Outputs.chunk01575)) (.fork 1577 (.fork 1576 (.one 1576
    Outputs.chunk01576) (.one 1577 Outputs.chunk01577)) (.one 1578 Outputs.chunk01578))) (.fork 1581 (.fork 1580
    (.fork 1579 (.one 1579 Outputs.chunk01579) (.one 1580 Outputs.chunk01580)) (.one 1581 Outputs.chunk01581))
    (.fork 1589 (.fork 1582 (.one 1582 Outputs.chunk01582) (.one 1589 Outputs.chunk01589)) (.one 1596
    Outputs.chunk01596))))) (.fork 2481 (.fork 2475 (.fork 2472 (.fork 1610 (.fork 1603 (.one 1603
    Outputs.chunk01603) (.one 1610 Outputs.chunk01610)) (.one 2472 Outputs.chunk02472)) (.fork 2474 (.fork 2473
    (.one 2473 Outputs.chunk02473) (.one 2474 Outputs.chunk02474)) (.one 2475 Outputs.chunk02475))) (.fork 2478
    (.fork 2477 (.fork 2476 (.one 2476 Outputs.chunk02476) (.one 2477 Outputs.chunk02477)) (.one 2478
    Outputs.chunk02478)) (.fork 2480 (.fork 2479 (.one 2479 Outputs.chunk02479) (.one 2480 Outputs.chunk02480))
    (.one 2481 Outputs.chunk02481)))) (.fork 2487 (.fork 2484 (.fork 2483 (.fork 2482 (.one 2482 Outputs.chunk02482)
    (.one 2483 Outputs.chunk02483)) (.one 2484 Outputs.chunk02484)) (.fork 2486 (.fork 2485 (.one 2485
    Outputs.chunk02485) (.one 2486 Outputs.chunk02486)) (.one 2487 Outputs.chunk02487))) (.fork 2490 (.fork 2489
    (.fork 2488 (.one 2488 Outputs.chunk02488) (.one 2489 Outputs.chunk02489)) (.one 2490 Outputs.chunk02490))
    (.fork 2492 (.fork 2491 (.one 2491 Outputs.chunk02491) (.one 2492 Outputs.chunk02492)) (.one 2493
    Outputs.chunk02493)))))))
  cstart := ChunkTree.get (.fork 16 (.fork 6 (.one 6 CopyStarts.chunk00006) (.one 16 CopyStarts.chunk00016)) (.one 17
    CopyStarts.chunk00017))
  copy := ChunkTree.get (.fork 190 (.one 190 Copies.chunk00190) (.one 191 Copies.chunk00191))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 33792 to 33799. -/
theorem rows000 : run test 33792 8 = true := by decide +kernel
/-- Rows 33800 to 33807. -/
theorem rows001 : run test 33800 8 = true := by decide +kernel
/-- Rows 33808 to 33815. -/
theorem rows002 : run test 33808 8 = true := by decide +kernel
/-- Rows 33816 to 33823. -/
theorem rows003 : run test 33816 8 = true := by decide +kernel
/-- Rows 33824 to 33831. -/
theorem rows004 : run test 33824 8 = true := by decide +kernel
/-- Rows 33832 to 33839. -/
theorem rows005 : run test 33832 8 = true := by decide +kernel
/-- Rows 33840 to 33847. -/
theorem rows006 : run test 33840 8 = true := by decide +kernel
/-- Rows 33848 to 33855. -/
theorem rows007 : run test 33848 8 = true := by decide +kernel
/-- Rows 33856 to 33863. -/
theorem rows008 : run test 33856 8 = true := by decide +kernel
/-- Rows 33864 to 33871. -/
theorem rows009 : run test 33864 8 = true := by decide +kernel
/-- Rows 33872 to 33879. -/
theorem rows010 : run test 33872 8 = true := by decide +kernel
/-- Rows 33880 to 33887. -/
theorem rows011 : run test 33880 8 = true := by decide +kernel
/-- Rows 33888 to 33895. -/
theorem rows012 : run test 33888 8 = true := by decide +kernel
/-- Rows 33896 to 33903. -/
theorem rows013 : run test 33896 8 = true := by decide +kernel
/-- Rows 33904 to 33911. -/
theorem rows014 : run test 33904 8 = true := by decide +kernel
/-- Rows 33912 to 33919. -/
theorem rows015 : run test 33912 8 = true := by decide +kernel
/-- Rows 33920 to 33927. -/
theorem rows016 : run test 33920 8 = true := by decide +kernel
/-- Rows 33928 to 33935. -/
theorem rows017 : run test 33928 8 = true := by decide +kernel
/-- Rows 33936 to 33943. -/
theorem rows018 : run test 33936 8 = true := by decide +kernel
/-- Rows 33944 to 33951. -/
theorem rows019 : run test 33944 8 = true := by decide +kernel
/-- Rows 33952 to 33959. -/
theorem rows020 : run test 33952 8 = true := by decide +kernel
/-- Rows 33960 to 33967. -/
theorem rows021 : run test 33960 8 = true := by decide +kernel
/-- Rows 33968 to 33975. -/
theorem rows022 : run test 33968 8 = true := by decide +kernel
/-- Rows 33976 to 33983. -/
theorem rows023 : run test 33976 8 = true := by decide +kernel
/-- Rows 33984 to 33991. -/
theorem rows024 : run test 33984 8 = true := by decide +kernel
/-- Rows 33992 to 33999. -/
theorem rows025 : run test 33992 8 = true := by decide +kernel
/-- Rows 34000 to 34007. -/
theorem rows026 : run test 34000 8 = true := by decide +kernel
/-- Rows 34008 to 34015. -/
theorem rows027 : run test 34008 8 = true := by decide +kernel
/-- Rows 34016 to 34023. -/
theorem rows028 : run test 34016 8 = true := by decide +kernel
/-- Rows 34024 to 34031. -/
theorem rows029 : run test 34024 8 = true := by decide +kernel
/-- Rows 34032 to 34039. -/
theorem rows030 : run test 34032 8 = true := by decide +kernel
/-- Rows 34040 to 34047. -/
theorem rows031 : run test 34040 8 = true := by decide +kernel
/-- Rows 34048 to 34055. -/
theorem rows032 : run test 34048 8 = true := by decide +kernel
/-- Rows 34056 to 34063. -/
theorem rows033 : run test 34056 8 = true := by decide +kernel
/-- Rows 34064 to 34071. -/
theorem rows034 : run test 34064 8 = true := by decide +kernel
/-- Rows 34072 to 34079. -/
theorem rows035 : run test 34072 8 = true := by decide +kernel
/-- Rows 34080 to 34087. -/
theorem rows036 : run test 34080 8 = true := by decide +kernel
/-- Rows 34088 to 34095. -/
theorem rows037 : run test 34088 8 = true := by decide +kernel
/-- Rows 34096 to 34103. -/
theorem rows038 : run test 34096 8 = true := by decide +kernel
/-- Rows 34104 to 34111. -/
theorem rows039 : run test 34104 8 = true := by decide +kernel
/-- Rows 34112 to 34119. -/
theorem rows040 : run test 34112 8 = true := by decide +kernel
/-- Rows 34120 to 34127. -/
theorem rows041 : run test 34120 8 = true := by decide +kernel
/-- Rows 34128 to 34135. -/
theorem rows042 : run test 34128 8 = true := by decide +kernel
/-- Rows 34136 to 34143. -/
theorem rows043 : run test 34136 8 = true := by decide +kernel
/-- Rows 34144 to 34151. -/
theorem rows044 : run test 34144 8 = true := by decide +kernel
/-- Rows 34152 to 34159. -/
theorem rows045 : run test 34152 8 = true := by decide +kernel
/-- Rows 34160 to 34167. -/
theorem rows046 : run test 34160 8 = true := by decide +kernel
/-- Rows 34168 to 34175. -/
theorem rows047 : run test 34168 8 = true := by decide +kernel
/-- Rows 34176 to 34183. -/
theorem rows048 : run test 34176 8 = true := by decide +kernel
/-- Rows 34184 to 34191. -/
theorem rows049 : run test 34184 8 = true := by decide +kernel
/-- Rows 34192 to 34199. -/
theorem rows050 : run test 34192 8 = true := by decide +kernel
/-- Rows 34200 to 34207. -/
theorem rows051 : run test 34200 8 = true := by decide +kernel
/-- Rows 34208 to 34215. -/
theorem rows052 : run test 34208 8 = true := by decide +kernel
/-- Rows 34216 to 34223. -/
theorem rows053 : run test 34216 8 = true := by decide +kernel
/-- Rows 34224 to 34231. -/
theorem rows054 : run test 34224 8 = true := by decide +kernel
/-- Rows 34232 to 34239. -/
theorem rows055 : run test 34232 8 = true := by decide +kernel
/-- Rows 34240 to 34247. -/
theorem rows056 : run test 34240 8 = true := by decide +kernel
/-- Rows 34248 to 34255. -/
theorem rows057 : run test 34248 8 = true := by decide +kernel
/-- Rows 34256 to 34263. -/
theorem rows058 : run test 34256 8 = true := by decide +kernel
/-- Rows 34264 to 34271. -/
theorem rows059 : run test 34264 8 = true := by decide +kernel
/-- Rows 34272 to 34279. -/
theorem rows060 : run test 34272 8 = true := by decide +kernel
/-- Rows 34280 to 34287. -/
theorem rows061 : run test 34280 8 = true := by decide +kernel
/-- Rows 34288 to 34295. -/
theorem rows062 : run test 34288 8 = true := by decide +kernel
/-- Rows 34296 to 34303. -/
theorem rows063 : run test 34296 8 = true := by decide +kernel
/-- Rows 34304 to 34311. -/
theorem rows064 : run test 34304 8 = true := by decide +kernel
/-- Rows 34312 to 34319. -/
theorem rows065 : run test 34312 8 = true := by decide +kernel
/-- Rows 34320 to 34327. -/
theorem rows066 : run test 34320 8 = true := by decide +kernel
/-- Rows 34328 to 34335. -/
theorem rows067 : run test 34328 8 = true := by decide +kernel
/-- Rows 34336 to 34343. -/
theorem rows068 : run test 34336 8 = true := by decide +kernel
/-- Rows 34344 to 34351. -/
theorem rows069 : run test 34344 8 = true := by decide +kernel
/-- Rows 34352 to 34359. -/
theorem rows070 : run test 34352 8 = true := by decide +kernel
/-- Rows 34360 to 34367. -/
theorem rows071 : run test 34360 8 = true := by decide +kernel
/-- Rows 34368 to 34375. -/
theorem rows072 : run test 34368 8 = true := by decide +kernel
/-- Rows 34376 to 34383. -/
theorem rows073 : run test 34376 8 = true := by decide +kernel
/-- Rows 34384 to 34391. -/
theorem rows074 : run test 34384 8 = true := by decide +kernel
/-- Rows 34392 to 34399. -/
theorem rows075 : run test 34392 8 = true := by decide +kernel
/-- Rows 34400 to 34407. -/
theorem rows076 : run test 34400 8 = true := by decide +kernel
/-- Rows 34408 to 34415. -/
theorem rows077 : run test 34408 8 = true := by decide +kernel
/-- Rows 34416 to 34423. -/
theorem rows078 : run test 34416 8 = true := by decide +kernel
/-- Rows 34424 to 34431. -/
theorem rows079 : run test 34424 8 = true := by decide +kernel
/-- Rows 34432 to 34439. -/
theorem rows080 : run test 34432 8 = true := by decide +kernel
/-- Rows 34440 to 34447. -/
theorem rows081 : run test 34440 8 = true := by decide +kernel
/-- Rows 34448 to 34455. -/
theorem rows082 : run test 34448 8 = true := by decide +kernel
/-- Rows 34456 to 34463. -/
theorem rows083 : run test 34456 8 = true := by decide +kernel
/-- Rows 34464 to 34471. -/
theorem rows084 : run test 34464 8 = true := by decide +kernel
/-- Rows 34472 to 34479. -/
theorem rows085 : run test 34472 8 = true := by decide +kernel
/-- Rows 34480 to 34487. -/
theorem rows086 : run test 34480 8 = true := by decide +kernel
/-- Rows 34488 to 34495. -/
theorem rows087 : run test 34488 8 = true := by decide +kernel
/-- Rows 34496 to 34503. -/
theorem rows088 : run test 34496 8 = true := by decide +kernel
/-- Rows 34504 to 34511. -/
theorem rows089 : run test 34504 8 = true := by decide +kernel
/-- Rows 34512 to 34519. -/
theorem rows090 : run test 34512 8 = true := by decide +kernel
/-- Rows 34520 to 34527. -/
theorem rows091 : run test 34520 8 = true := by decide +kernel
/-- Rows 34528 to 34535. -/
theorem rows092 : run test 34528 8 = true := by decide +kernel
/-- Rows 34536 to 34543. -/
theorem rows093 : run test 34536 8 = true := by decide +kernel
/-- Rows 34544 to 34551. -/
theorem rows094 : run test 34544 8 = true := by decide +kernel
/-- Rows 34552 to 34559. -/
theorem rows095 : run test 34552 8 = true := by decide +kernel
/-- Rows 34560 to 34567. -/
theorem rows096 : run test 34560 8 = true := by decide +kernel
/-- Rows 34568 to 34575. -/
theorem rows097 : run test 34568 8 = true := by decide +kernel
/-- Rows 34576 to 34583. -/
theorem rows098 : run test 34576 8 = true := by decide +kernel
/-- Rows 34584 to 34591. -/
theorem rows099 : run test 34584 8 = true := by decide +kernel
/-- Rows 34592 to 34599. -/
theorem rows100 : run test 34592 8 = true := by decide +kernel
/-- Rows 34600 to 34607. -/
theorem rows101 : run test 34600 8 = true := by decide +kernel
/-- Rows 34608 to 34615. -/
theorem rows102 : run test 34608 8 = true := by decide +kernel
/-- Rows 34616 to 34623. -/
theorem rows103 : run test 34616 8 = true := by decide +kernel
/-- Rows 34624 to 34631. -/
theorem rows104 : run test 34624 8 = true := by decide +kernel
/-- Rows 34632 to 34639. -/
theorem rows105 : run test 34632 8 = true := by decide +kernel
/-- Rows 34640 to 34647. -/
theorem rows106 : run test 34640 8 = true := by decide +kernel
/-- Rows 34648 to 34655. -/
theorem rows107 : run test 34648 8 = true := by decide +kernel
/-- Rows 34656 to 34663. -/
theorem rows108 : run test 34656 8 = true := by decide +kernel
/-- Rows 34664 to 34671. -/
theorem rows109 : run test 34664 8 = true := by decide +kernel
/-- Rows 34672 to 34679. -/
theorem rows110 : run test 34672 8 = true := by decide +kernel
/-- Rows 34680 to 34687. -/
theorem rows111 : run test 34680 8 = true := by decide +kernel
/-- Rows 34688 to 34695. -/
theorem rows112 : run test 34688 8 = true := by decide +kernel
/-- Rows 34696 to 34703. -/
theorem rows113 : run test 34696 8 = true := by decide +kernel
/-- Rows 34704 to 34711. -/
theorem rows114 : run test 34704 8 = true := by decide +kernel
/-- Rows 34712 to 34719. -/
theorem rows115 : run test 34712 8 = true := by decide +kernel
/-- Rows 34720 to 34727. -/
theorem rows116 : run test 34720 8 = true := by decide +kernel
/-- Rows 34728 to 34735. -/
theorem rows117 : run test 34728 8 = true := by decide +kernel
/-- Rows 34736 to 34743. -/
theorem rows118 : run test 34736 8 = true := by decide +kernel
/-- Rows 34744 to 34751. -/
theorem rows119 : run test 34744 8 = true := by decide +kernel
/-- Rows 34752 to 34759. -/
theorem rows120 : run test 34752 8 = true := by decide +kernel
/-- Rows 34760 to 34767. -/
theorem rows121 : run test 34760 8 = true := by decide +kernel
/-- Rows 34768 to 34775. -/
theorem rows122 : run test 34768 8 = true := by decide +kernel
/-- Rows 34776 to 34783. -/
theorem rows123 : run test 34776 8 = true := by decide +kernel
/-- Rows 34784 to 34791. -/
theorem rows124 : run test 34784 8 = true := by decide +kernel
/-- Rows 34792 to 34799. -/
theorem rows125 : run test 34792 8 = true := by decide +kernel
/-- Rows 34800 to 34807. -/
theorem rows126 : run test 34800 8 = true := by decide +kernel
/-- Rows 34808 to 34815. -/
theorem rows127 : run test 34808 8 = true := by decide +kernel

/-- Rows 33792 to 33919 pass. -/
theorem upto0016 : Upto test 33792 128 :=
  Upto.nil (p := test) (a := 33792) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 33792 to 34047 pass. -/
theorem upto0032 : Upto test 33792 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 33792 to 34175 pass. -/
theorem upto0048 : Upto test 33792 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 33792 to 34303 pass. -/
theorem upto0064 : Upto test 33792 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 33792 to 34431 pass. -/
theorem upto0080 : Upto test 33792 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 33792 to 34559 pass. -/
theorem upto0096 : Upto test 33792 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 33792 to 34687 pass. -/
theorem upto0112 : Upto test 33792 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 33792 to 34815 pass. -/
theorem rows : Upto test 33792 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part033
