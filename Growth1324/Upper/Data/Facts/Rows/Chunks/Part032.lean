import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part001
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part002
import Growth1324.Upper.Data.Rows.Outputs.Part015
import Growth1324.Upper.Data.Rows.Outputs.Part016
import Growth1324.Upper.Data.Rows.Outputs.Part019
import Growth1324.Upper.Data.Rows.Outputs.Part020
import Growth1324.Upper.Data.Rows.Outputs.Part031

/-! Rows 32768 to 33791 of the row test, window 32 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part032` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part032
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[4,5,6,38,39,46,47,48,49,127,128,129,130,131],[32],[0,4,5,6,15,16],
    [136,137,138,139,146,147,148,149,150,151,152,153,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,
    175,176,177,178,179,180,181,182,183,184,185,186,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,
    204,1230,1231,1232,1233,1240,1241,1242,1243,1244,1245,1246,1247,1252,1253,1254,1255,1256,1257,1258,1259,1499,1500,
    1501,1503,1504,1505,1506,1507,1508,1509,1511,1512,1513,1514,1515,1516,1517,1518,1519,1520,1521,1522,1523,1524,
    1525,1526,1527,1528,1529,1530,1531,1532,1533,1534,1535,1536,1537,1538,1539,1540,1541,1542,1543,1544,1545,1546,
    1547,1548,1549,1550,1551,1552,1553,1554,1555,1556,1557,1558,1559,1560,1561,1562,1563,1564,1565,1566,1567,1575,
    2458,2459,2460,2461,2462,2463,2464,2465,2466,2467,2468,2469,2470,2471,2472,2473,2474,2475,2476,2477],[5,6,16],
    [189,190],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 47 (.fork 38 (.fork 5 (.fork 4 (.one 4 Edges.chunk00004) (.one 5 Edges.chunk00005))
    (.fork 6 (.one 6 Edges.chunk00006) (.one 38 Edges.chunk00038))) (.fork 46 (.fork 39 (.one 39 Edges.chunk00039)
    (.one 46 Edges.chunk00046)) (.one 47 Edges.chunk00047))) (.fork 128 (.fork 49 (.fork 48 (.one 48
    Edges.chunk00048) (.one 49 Edges.chunk00049)) (.fork 127 (.one 127 Edges.chunk00127) (.one 128
    Edges.chunk00128))) (.fork 130 (.fork 129 (.one 129 Edges.chunk00129) (.one 130 Edges.chunk00130)) (.one 131
    Edges.chunk00131))))
  gauge := ChunkTree.get (.one 32 Gauges.chunk00032)
  start := ChunkTree.get (.fork 5 (.fork 4 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 4
    OutputStarts.chunk00004)) (.one 5 OutputStarts.chunk00005)) (.fork 15 (.fork 6 (.one 6 OutputStarts.chunk00006)
    (.one 15 OutputStarts.chunk00015)) (.one 16 OutputStarts.chunk00016)))
  out := ChunkTree.get (.fork 1505 (.fork 189 (.fork 167 (.fork 152 (.fork 147 (.fork 138 (.fork 137 (.fork 136
    (.one 136 Outputs.chunk00136) (.one 137 Outputs.chunk00137)) (.one 138 Outputs.chunk00138)) (.fork 146 (.fork 139
    (.one 139 Outputs.chunk00139) (.one 146 Outputs.chunk00146)) (.one 147 Outputs.chunk00147))) (.fork 150
    (.fork 149 (.fork 148 (.one 148 Outputs.chunk00148) (.one 149 Outputs.chunk00149)) (.one 150 Outputs.chunk00150))
    (.fork 151 (.one 151 Outputs.chunk00151) (.one 152 Outputs.chunk00152)))) (.fork 162 (.fork 160 (.fork 159
    (.fork 153 (.one 153 Outputs.chunk00153) (.one 159 Outputs.chunk00159)) (.one 160 Outputs.chunk00160)) (.fork 161
    (.one 161 Outputs.chunk00161) (.one 162 Outputs.chunk00162))) (.fork 165 (.fork 164 (.fork 163 (.one 163
    Outputs.chunk00163) (.one 164 Outputs.chunk00164)) (.one 165 Outputs.chunk00165)) (.fork 166 (.one 166
    Outputs.chunk00166) (.one 167 Outputs.chunk00167))))) (.fork 178 (.fork 173 (.fork 170 (.fork 169 (.fork 168
    (.one 168 Outputs.chunk00168) (.one 169 Outputs.chunk00169)) (.one 170 Outputs.chunk00170)) (.fork 172 (.fork 171
    (.one 171 Outputs.chunk00171) (.one 172 Outputs.chunk00172)) (.one 173 Outputs.chunk00173))) (.fork 176
    (.fork 175 (.fork 174 (.one 174 Outputs.chunk00174) (.one 175 Outputs.chunk00175)) (.one 176 Outputs.chunk00176))
    (.fork 177 (.one 177 Outputs.chunk00177) (.one 178 Outputs.chunk00178)))) (.fork 183 (.fork 181 (.fork 180
    (.fork 179 (.one 179 Outputs.chunk00179) (.one 180 Outputs.chunk00180)) (.one 181 Outputs.chunk00181)) (.fork 182
    (.one 182 Outputs.chunk00182) (.one 183 Outputs.chunk00183))) (.fork 186 (.fork 185 (.fork 184 (.one 184
    Outputs.chunk00184) (.one 185 Outputs.chunk00185)) (.one 186 Outputs.chunk00186)) (.fork 188 (.one 188
    Outputs.chunk00188) (.one 189 Outputs.chunk00189)))))) (.fork 1241 (.fork 200 (.fork 195 (.fork 192 (.fork 191
    (.fork 190 (.one 190 Outputs.chunk00190) (.one 191 Outputs.chunk00191)) (.one 192 Outputs.chunk00192)) (.fork 194
    (.fork 193 (.one 193 Outputs.chunk00193) (.one 194 Outputs.chunk00194)) (.one 195 Outputs.chunk00195)))
    (.fork 198 (.fork 197 (.fork 196 (.one 196 Outputs.chunk00196) (.one 197 Outputs.chunk00197)) (.one 198
    Outputs.chunk00198)) (.fork 199 (.one 199 Outputs.chunk00199) (.one 200 Outputs.chunk00200)))) (.fork 1230
    (.fork 203 (.fork 202 (.fork 201 (.one 201 Outputs.chunk00201) (.one 202 Outputs.chunk00202)) (.one 203
    Outputs.chunk00203)) (.fork 204 (.one 204 Outputs.chunk00204) (.one 1230 Outputs.chunk01230))) (.fork 1233
    (.fork 1232 (.fork 1231 (.one 1231 Outputs.chunk01231) (.one 1232 Outputs.chunk01232)) (.one 1233
    Outputs.chunk01233)) (.fork 1240 (.one 1240 Outputs.chunk01240) (.one 1241 Outputs.chunk01241))))) (.fork 1255
    (.fork 1246 (.fork 1244 (.fork 1243 (.fork 1242 (.one 1242 Outputs.chunk01242) (.one 1243 Outputs.chunk01243))
    (.one 1244 Outputs.chunk01244)) (.fork 1245 (.one 1245 Outputs.chunk01245) (.one 1246 Outputs.chunk01246)))
    (.fork 1253 (.fork 1252 (.fork 1247 (.one 1247 Outputs.chunk01247) (.one 1252 Outputs.chunk01252)) (.one 1253
    Outputs.chunk01253)) (.fork 1254 (.one 1254 Outputs.chunk01254) (.one 1255 Outputs.chunk01255)))) (.fork 1499
    (.fork 1258 (.fork 1257 (.fork 1256 (.one 1256 Outputs.chunk01256) (.one 1257 Outputs.chunk01257)) (.one 1258
    Outputs.chunk01258)) (.fork 1259 (.one 1259 Outputs.chunk01259) (.one 1499 Outputs.chunk01499))) (.fork 1503
    (.fork 1501 (.fork 1500 (.one 1500 Outputs.chunk01500) (.one 1501 Outputs.chunk01501)) (.one 1503
    Outputs.chunk01503)) (.fork 1504 (.one 1504 Outputs.chunk01504) (.one 1505 Outputs.chunk01505))))))) (.fork 1547
    (.fork 1527 (.fork 1517 (.fork 1512 (.fork 1508 (.fork 1507 (.fork 1506 (.one 1506 Outputs.chunk01506) (.one 1507
    Outputs.chunk01507)) (.one 1508 Outputs.chunk01508)) (.fork 1511 (.fork 1509 (.one 1509 Outputs.chunk01509)
    (.one 1511 Outputs.chunk01511)) (.one 1512 Outputs.chunk01512))) (.fork 1515 (.fork 1514 (.fork 1513 (.one 1513
    Outputs.chunk01513) (.one 1514 Outputs.chunk01514)) (.one 1515 Outputs.chunk01515)) (.fork 1516 (.one 1516
    Outputs.chunk01516) (.one 1517 Outputs.chunk01517)))) (.fork 1522 (.fork 1520 (.fork 1519 (.fork 1518 (.one 1518
    Outputs.chunk01518) (.one 1519 Outputs.chunk01519)) (.one 1520 Outputs.chunk01520)) (.fork 1521 (.one 1521
    Outputs.chunk01521) (.one 1522 Outputs.chunk01522))) (.fork 1525 (.fork 1524 (.fork 1523 (.one 1523
    Outputs.chunk01523) (.one 1524 Outputs.chunk01524)) (.one 1525 Outputs.chunk01525)) (.fork 1526 (.one 1526
    Outputs.chunk01526) (.one 1527 Outputs.chunk01527))))) (.fork 1537 (.fork 1532 (.fork 1530 (.fork 1529
    (.fork 1528 (.one 1528 Outputs.chunk01528) (.one 1529 Outputs.chunk01529)) (.one 1530 Outputs.chunk01530))
    (.fork 1531 (.one 1531 Outputs.chunk01531) (.one 1532 Outputs.chunk01532))) (.fork 1535 (.fork 1534 (.fork 1533
    (.one 1533 Outputs.chunk01533) (.one 1534 Outputs.chunk01534)) (.one 1535 Outputs.chunk01535)) (.fork 1536
    (.one 1536 Outputs.chunk01536) (.one 1537 Outputs.chunk01537)))) (.fork 1542 (.fork 1540 (.fork 1539 (.fork 1538
    (.one 1538 Outputs.chunk01538) (.one 1539 Outputs.chunk01539)) (.one 1540 Outputs.chunk01540)) (.fork 1541
    (.one 1541 Outputs.chunk01541) (.one 1542 Outputs.chunk01542))) (.fork 1545 (.fork 1544 (.fork 1543 (.one 1543
    Outputs.chunk01543) (.one 1544 Outputs.chunk01544)) (.one 1545 Outputs.chunk01545)) (.fork 1546 (.one 1546
    Outputs.chunk01546) (.one 1547 Outputs.chunk01547)))))) (.fork 1575 (.fork 1558 (.fork 1553 (.fork 1550
    (.fork 1549 (.fork 1548 (.one 1548 Outputs.chunk01548) (.one 1549 Outputs.chunk01549)) (.one 1550
    Outputs.chunk01550)) (.fork 1552 (.fork 1551 (.one 1551 Outputs.chunk01551) (.one 1552 Outputs.chunk01552))
    (.one 1553 Outputs.chunk01553))) (.fork 1556 (.fork 1555 (.fork 1554 (.one 1554 Outputs.chunk01554) (.one 1555
    Outputs.chunk01555)) (.one 1556 Outputs.chunk01556)) (.fork 1557 (.one 1557 Outputs.chunk01557) (.one 1558
    Outputs.chunk01558)))) (.fork 1563 (.fork 1561 (.fork 1560 (.fork 1559 (.one 1559 Outputs.chunk01559) (.one 1560
    Outputs.chunk01560)) (.one 1561 Outputs.chunk01561)) (.fork 1562 (.one 1562 Outputs.chunk01562) (.one 1563
    Outputs.chunk01563))) (.fork 1566 (.fork 1565 (.fork 1564 (.one 1564 Outputs.chunk01564) (.one 1565
    Outputs.chunk01565)) (.one 1566 Outputs.chunk01566)) (.fork 1567 (.one 1567 Outputs.chunk01567) (.one 1575
    Outputs.chunk01575))))) (.fork 2467 (.fork 2462 (.fork 2460 (.fork 2459 (.fork 2458 (.one 2458
    Outputs.chunk02458) (.one 2459 Outputs.chunk02459)) (.one 2460 Outputs.chunk02460)) (.fork 2461 (.one 2461
    Outputs.chunk02461) (.one 2462 Outputs.chunk02462))) (.fork 2465 (.fork 2464 (.fork 2463 (.one 2463
    Outputs.chunk02463) (.one 2464 Outputs.chunk02464)) (.one 2465 Outputs.chunk02465)) (.fork 2466 (.one 2466
    Outputs.chunk02466) (.one 2467 Outputs.chunk02467)))) (.fork 2472 (.fork 2470 (.fork 2469 (.fork 2468 (.one 2468
    Outputs.chunk02468) (.one 2469 Outputs.chunk02469)) (.one 2470 Outputs.chunk02470)) (.fork 2471 (.one 2471
    Outputs.chunk02471) (.one 2472 Outputs.chunk02472))) (.fork 2475 (.fork 2474 (.fork 2473 (.one 2473
    Outputs.chunk02473) (.one 2474 Outputs.chunk02474)) (.one 2475 Outputs.chunk02475)) (.fork 2476 (.one 2476
    Outputs.chunk02476) (.one 2477 Outputs.chunk02477))))))))
  cstart := ChunkTree.get (.fork 6 (.fork 5 (.one 5 CopyStarts.chunk00005) (.one 6 CopyStarts.chunk00006)) (.one 16
    CopyStarts.chunk00016))
  copy := ChunkTree.get (.fork 189 (.one 189 Copies.chunk00189) (.one 190 Copies.chunk00190))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 32768 to 32775. -/
theorem rows000 : run test 32768 8 = true := by decide +kernel
/-- Rows 32776 to 32783. -/
theorem rows001 : run test 32776 8 = true := by decide +kernel
/-- Rows 32784 to 32791. -/
theorem rows002 : run test 32784 8 = true := by decide +kernel
/-- Rows 32792 to 32799. -/
theorem rows003 : run test 32792 8 = true := by decide +kernel
/-- Rows 32800 to 32807. -/
theorem rows004 : run test 32800 8 = true := by decide +kernel
/-- Rows 32808 to 32815. -/
theorem rows005 : run test 32808 8 = true := by decide +kernel
/-- Rows 32816 to 32823. -/
theorem rows006 : run test 32816 8 = true := by decide +kernel
/-- Rows 32824 to 32831. -/
theorem rows007 : run test 32824 8 = true := by decide +kernel
/-- Rows 32832 to 32839. -/
theorem rows008 : run test 32832 8 = true := by decide +kernel
/-- Rows 32840 to 32847. -/
theorem rows009 : run test 32840 8 = true := by decide +kernel
/-- Rows 32848 to 32855. -/
theorem rows010 : run test 32848 8 = true := by decide +kernel
/-- Rows 32856 to 32863. -/
theorem rows011 : run test 32856 8 = true := by decide +kernel
/-- Rows 32864 to 32871. -/
theorem rows012 : run test 32864 8 = true := by decide +kernel
/-- Rows 32872 to 32879. -/
theorem rows013 : run test 32872 8 = true := by decide +kernel
/-- Rows 32880 to 32887. -/
theorem rows014 : run test 32880 8 = true := by decide +kernel
/-- Rows 32888 to 32895. -/
theorem rows015 : run test 32888 8 = true := by decide +kernel
/-- Rows 32896 to 32903. -/
theorem rows016 : run test 32896 8 = true := by decide +kernel
/-- Rows 32904 to 32911. -/
theorem rows017 : run test 32904 8 = true := by decide +kernel
/-- Rows 32912 to 32919. -/
theorem rows018 : run test 32912 8 = true := by decide +kernel
/-- Rows 32920 to 32927. -/
theorem rows019 : run test 32920 8 = true := by decide +kernel
/-- Rows 32928 to 32935. -/
theorem rows020 : run test 32928 8 = true := by decide +kernel
/-- Rows 32936 to 32943. -/
theorem rows021 : run test 32936 8 = true := by decide +kernel
/-- Rows 32944 to 32951. -/
theorem rows022 : run test 32944 8 = true := by decide +kernel
/-- Rows 32952 to 32959. -/
theorem rows023 : run test 32952 8 = true := by decide +kernel
/-- Rows 32960 to 32967. -/
theorem rows024 : run test 32960 8 = true := by decide +kernel
/-- Rows 32968 to 32975. -/
theorem rows025 : run test 32968 8 = true := by decide +kernel
/-- Rows 32976 to 32983. -/
theorem rows026 : run test 32976 8 = true := by decide +kernel
/-- Rows 32984 to 32991. -/
theorem rows027 : run test 32984 8 = true := by decide +kernel
/-- Rows 32992 to 32999. -/
theorem rows028 : run test 32992 8 = true := by decide +kernel
/-- Rows 33000 to 33007. -/
theorem rows029 : run test 33000 8 = true := by decide +kernel
/-- Rows 33008 to 33015. -/
theorem rows030 : run test 33008 8 = true := by decide +kernel
/-- Rows 33016 to 33023. -/
theorem rows031 : run test 33016 8 = true := by decide +kernel
/-- Rows 33024 to 33031. -/
theorem rows032 : run test 33024 8 = true := by decide +kernel
/-- Rows 33032 to 33039. -/
theorem rows033 : run test 33032 8 = true := by decide +kernel
/-- Rows 33040 to 33047. -/
theorem rows034 : run test 33040 8 = true := by decide +kernel
/-- Rows 33048 to 33055. -/
theorem rows035 : run test 33048 8 = true := by decide +kernel
/-- Rows 33056 to 33063. -/
theorem rows036 : run test 33056 8 = true := by decide +kernel
/-- Rows 33064 to 33071. -/
theorem rows037 : run test 33064 8 = true := by decide +kernel
/-- Rows 33072 to 33079. -/
theorem rows038 : run test 33072 8 = true := by decide +kernel
/-- Rows 33080 to 33087. -/
theorem rows039 : run test 33080 8 = true := by decide +kernel
/-- Rows 33088 to 33095. -/
theorem rows040 : run test 33088 8 = true := by decide +kernel
/-- Rows 33096 to 33103. -/
theorem rows041 : run test 33096 8 = true := by decide +kernel
/-- Rows 33104 to 33111. -/
theorem rows042 : run test 33104 8 = true := by decide +kernel
/-- Rows 33112 to 33119. -/
theorem rows043 : run test 33112 8 = true := by decide +kernel
/-- Rows 33120 to 33127. -/
theorem rows044 : run test 33120 8 = true := by decide +kernel
/-- Rows 33128 to 33135. -/
theorem rows045 : run test 33128 8 = true := by decide +kernel
/-- Rows 33136 to 33143. -/
theorem rows046 : run test 33136 8 = true := by decide +kernel
/-- Rows 33144 to 33151. -/
theorem rows047 : run test 33144 8 = true := by decide +kernel
/-- Rows 33152 to 33159. -/
theorem rows048 : run test 33152 8 = true := by decide +kernel
/-- Rows 33160 to 33167. -/
theorem rows049 : run test 33160 8 = true := by decide +kernel
/-- Rows 33168 to 33175. -/
theorem rows050 : run test 33168 8 = true := by decide +kernel
/-- Rows 33176 to 33183. -/
theorem rows051 : run test 33176 8 = true := by decide +kernel
/-- Rows 33184 to 33191. -/
theorem rows052 : run test 33184 8 = true := by decide +kernel
/-- Rows 33192 to 33199. -/
theorem rows053 : run test 33192 8 = true := by decide +kernel
/-- Rows 33200 to 33207. -/
theorem rows054 : run test 33200 8 = true := by decide +kernel
/-- Rows 33208 to 33215. -/
theorem rows055 : run test 33208 8 = true := by decide +kernel
/-- Rows 33216 to 33223. -/
theorem rows056 : run test 33216 8 = true := by decide +kernel
/-- Rows 33224 to 33231. -/
theorem rows057 : run test 33224 8 = true := by decide +kernel
/-- Rows 33232 to 33239. -/
theorem rows058 : run test 33232 8 = true := by decide +kernel
/-- Rows 33240 to 33247. -/
theorem rows059 : run test 33240 8 = true := by decide +kernel
/-- Rows 33248 to 33255. -/
theorem rows060 : run test 33248 8 = true := by decide +kernel
/-- Rows 33256 to 33263. -/
theorem rows061 : run test 33256 8 = true := by decide +kernel
/-- Rows 33264 to 33271. -/
theorem rows062 : run test 33264 8 = true := by decide +kernel
/-- Rows 33272 to 33279. -/
theorem rows063 : run test 33272 8 = true := by decide +kernel
/-- Rows 33280 to 33287. -/
theorem rows064 : run test 33280 8 = true := by decide +kernel
/-- Rows 33288 to 33295. -/
theorem rows065 : run test 33288 8 = true := by decide +kernel
/-- Rows 33296 to 33303. -/
theorem rows066 : run test 33296 8 = true := by decide +kernel
/-- Rows 33304 to 33311. -/
theorem rows067 : run test 33304 8 = true := by decide +kernel
/-- Rows 33312 to 33319. -/
theorem rows068 : run test 33312 8 = true := by decide +kernel
/-- Rows 33320 to 33327. -/
theorem rows069 : run test 33320 8 = true := by decide +kernel
/-- Rows 33328 to 33335. -/
theorem rows070 : run test 33328 8 = true := by decide +kernel
/-- Rows 33336 to 33343. -/
theorem rows071 : run test 33336 8 = true := by decide +kernel
/-- Rows 33344 to 33351. -/
theorem rows072 : run test 33344 8 = true := by decide +kernel
/-- Rows 33352 to 33359. -/
theorem rows073 : run test 33352 8 = true := by decide +kernel
/-- Rows 33360 to 33367. -/
theorem rows074 : run test 33360 8 = true := by decide +kernel
/-- Rows 33368 to 33375. -/
theorem rows075 : run test 33368 8 = true := by decide +kernel
/-- Rows 33376 to 33383. -/
theorem rows076 : run test 33376 8 = true := by decide +kernel
/-- Rows 33384 to 33391. -/
theorem rows077 : run test 33384 8 = true := by decide +kernel
/-- Rows 33392 to 33399. -/
theorem rows078 : run test 33392 8 = true := by decide +kernel
/-- Rows 33400 to 33407. -/
theorem rows079 : run test 33400 8 = true := by decide +kernel
/-- Rows 33408 to 33415. -/
theorem rows080 : run test 33408 8 = true := by decide +kernel
/-- Rows 33416 to 33423. -/
theorem rows081 : run test 33416 8 = true := by decide +kernel
/-- Rows 33424 to 33431. -/
theorem rows082 : run test 33424 8 = true := by decide +kernel
/-- Rows 33432 to 33439. -/
theorem rows083 : run test 33432 8 = true := by decide +kernel
/-- Rows 33440 to 33447. -/
theorem rows084 : run test 33440 8 = true := by decide +kernel
/-- Rows 33448 to 33455. -/
theorem rows085 : run test 33448 8 = true := by decide +kernel
/-- Rows 33456 to 33463. -/
theorem rows086 : run test 33456 8 = true := by decide +kernel
/-- Rows 33464 to 33471. -/
theorem rows087 : run test 33464 8 = true := by decide +kernel
/-- Rows 33472 to 33479. -/
theorem rows088 : run test 33472 8 = true := by decide +kernel
/-- Rows 33480 to 33487. -/
theorem rows089 : run test 33480 8 = true := by decide +kernel
/-- Rows 33488 to 33495. -/
theorem rows090 : run test 33488 8 = true := by decide +kernel
/-- Rows 33496 to 33503. -/
theorem rows091 : run test 33496 8 = true := by decide +kernel
/-- Rows 33504 to 33511. -/
theorem rows092 : run test 33504 8 = true := by decide +kernel
/-- Rows 33512 to 33519. -/
theorem rows093 : run test 33512 8 = true := by decide +kernel
/-- Rows 33520 to 33527. -/
theorem rows094 : run test 33520 8 = true := by decide +kernel
/-- Rows 33528 to 33535. -/
theorem rows095 : run test 33528 8 = true := by decide +kernel
/-- Rows 33536 to 33543. -/
theorem rows096 : run test 33536 8 = true := by decide +kernel
/-- Rows 33544 to 33551. -/
theorem rows097 : run test 33544 8 = true := by decide +kernel
/-- Rows 33552 to 33559. -/
theorem rows098 : run test 33552 8 = true := by decide +kernel
/-- Rows 33560 to 33567. -/
theorem rows099 : run test 33560 8 = true := by decide +kernel
/-- Rows 33568 to 33575. -/
theorem rows100 : run test 33568 8 = true := by decide +kernel
/-- Rows 33576 to 33583. -/
theorem rows101 : run test 33576 8 = true := by decide +kernel
/-- Rows 33584 to 33591. -/
theorem rows102 : run test 33584 8 = true := by decide +kernel
/-- Rows 33592 to 33599. -/
theorem rows103 : run test 33592 8 = true := by decide +kernel
/-- Rows 33600 to 33607. -/
theorem rows104 : run test 33600 8 = true := by decide +kernel
/-- Rows 33608 to 33615. -/
theorem rows105 : run test 33608 8 = true := by decide +kernel
/-- Rows 33616 to 33623. -/
theorem rows106 : run test 33616 8 = true := by decide +kernel
/-- Rows 33624 to 33631. -/
theorem rows107 : run test 33624 8 = true := by decide +kernel
/-- Rows 33632 to 33639. -/
theorem rows108 : run test 33632 8 = true := by decide +kernel
/-- Rows 33640 to 33647. -/
theorem rows109 : run test 33640 8 = true := by decide +kernel
/-- Rows 33648 to 33655. -/
theorem rows110 : run test 33648 8 = true := by decide +kernel
/-- Rows 33656 to 33663. -/
theorem rows111 : run test 33656 8 = true := by decide +kernel
/-- Rows 33664 to 33671. -/
theorem rows112 : run test 33664 8 = true := by decide +kernel
/-- Rows 33672 to 33679. -/
theorem rows113 : run test 33672 8 = true := by decide +kernel
/-- Rows 33680 to 33687. -/
theorem rows114 : run test 33680 8 = true := by decide +kernel
/-- Rows 33688 to 33695. -/
theorem rows115 : run test 33688 8 = true := by decide +kernel
/-- Rows 33696 to 33703. -/
theorem rows116 : run test 33696 8 = true := by decide +kernel
/-- Rows 33704 to 33711. -/
theorem rows117 : run test 33704 8 = true := by decide +kernel
/-- Rows 33712 to 33719. -/
theorem rows118 : run test 33712 8 = true := by decide +kernel
/-- Rows 33720 to 33727. -/
theorem rows119 : run test 33720 8 = true := by decide +kernel
/-- Rows 33728 to 33735. -/
theorem rows120 : run test 33728 8 = true := by decide +kernel
/-- Rows 33736 to 33743. -/
theorem rows121 : run test 33736 8 = true := by decide +kernel
/-- Rows 33744 to 33751. -/
theorem rows122 : run test 33744 8 = true := by decide +kernel
/-- Rows 33752 to 33759. -/
theorem rows123 : run test 33752 8 = true := by decide +kernel
/-- Rows 33760 to 33767. -/
theorem rows124 : run test 33760 8 = true := by decide +kernel
/-- Rows 33768 to 33775. -/
theorem rows125 : run test 33768 8 = true := by decide +kernel
/-- Rows 33776 to 33783. -/
theorem rows126 : run test 33776 8 = true := by decide +kernel
/-- Rows 33784 to 33791. -/
theorem rows127 : run test 33784 8 = true := by decide +kernel

/-- Rows 32768 to 32895 pass. -/
theorem upto0016 : Upto test 32768 128 :=
  Upto.nil (p := test) (a := 32768) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 32768 to 33023 pass. -/
theorem upto0032 : Upto test 32768 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 32768 to 33151 pass. -/
theorem upto0048 : Upto test 32768 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 32768 to 33279 pass. -/
theorem upto0064 : Upto test 32768 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 32768 to 33407 pass. -/
theorem upto0080 : Upto test 32768 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 32768 to 33535 pass. -/
theorem upto0096 : Upto test 32768 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 32768 to 33663 pass. -/
theorem upto0112 : Upto test 32768 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 32768 to 33791 pass. -/
theorem rows : Upto test 32768 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part032
