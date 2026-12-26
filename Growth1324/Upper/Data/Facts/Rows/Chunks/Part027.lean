import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part001
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part007
import Growth1324.Upper.Data.Rows.Outputs.Part008
import Growth1324.Upper.Data.Rows.Outputs.Part009
import Growth1324.Upper.Data.Rows.Outputs.Part016
import Growth1324.Upper.Data.Rows.Outputs.Part017
import Growth1324.Upper.Data.Rows.Outputs.Part030

/-! Rows 27648 to 28671 of the row test, window 27 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part027` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part027
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[19,21,22,23,39,40,41,42,107,108,109,110,111],[27],[2,4,5,13,14],[616,
    617,618,619,620,621,622,623,624,625,626,627,628,629,630,631,701,702,703,704,705,706,707,708,709,710,711,712,713,
    714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,
    742,743,744,1257,1258,1259,1262,1263,1264,1265,1266,1267,1268,1269,1270,1271,1272,1273,1274,1275,1276,1277,1278,
    1279,1280,1281,1282,1283,1284,1285,1286,1287,1288,1289,1290,1291,1292,1293,1294,1295,1296,1297,1298,1299,1300,
    1301,1302,1303,1304,1305,1306,1307,1308,1309,1310,1311,1312,1313,1314,1315,1316,1317,1318,1319,1320,1321,1322,
    1323,1324,1325,1326,1327,1328,1329,1330,1331,1332,1333,1334,1335,1336,1337,1344,2378,2379,2380,2381,2382,2383,
    2384,2385,2386,2387,2388,2389,2390,2391,2392,2393,2394,2395,2396,2397],[5,13,14],[184,185,186],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 41 (.fork 23 (.fork 21 (.fork 19 (.one 19 Edges.chunk00019) (.one 21
    Edges.chunk00021)) (.fork 22 (.one 22 Edges.chunk00022) (.one 23 Edges.chunk00023))) (.fork 40 (.fork 39 (.one 39
    Edges.chunk00039) (.one 40 Edges.chunk00040)) (.one 41 Edges.chunk00041))) (.fork 108 (.fork 107 (.fork 42
    (.one 42 Edges.chunk00042) (.one 107 Edges.chunk00107)) (.one 108 Edges.chunk00108)) (.fork 110 (.fork 109
    (.one 109 Edges.chunk00109) (.one 110 Edges.chunk00110)) (.one 111 Edges.chunk00111))))
  gauge := ChunkTree.get (.one 27 Gauges.chunk00027)
  start := ChunkTree.get (.fork 5 (.fork 4 (.fork 2 (.one 2 OutputStarts.chunk00002) (.one 4
    OutputStarts.chunk00004)) (.one 5 OutputStarts.chunk00005)) (.fork 13 (.one 13 OutputStarts.chunk00013) (.one 14
    OutputStarts.chunk00014)))
  out := ChunkTree.get (.fork 1278 (.fork 724 (.fork 704 (.fork 625 (.fork 620 (.fork 618 (.fork 617 (.fork 616
    (.one 616 Outputs.chunk00616) (.one 617 Outputs.chunk00617)) (.one 618 Outputs.chunk00618)) (.fork 619 (.one 619
    Outputs.chunk00619) (.one 620 Outputs.chunk00620))) (.fork 623 (.fork 622 (.fork 621 (.one 621
    Outputs.chunk00621) (.one 622 Outputs.chunk00622)) (.one 623 Outputs.chunk00623)) (.fork 624 (.one 624
    Outputs.chunk00624) (.one 625 Outputs.chunk00625)))) (.fork 630 (.fork 628 (.fork 627 (.fork 626 (.one 626
    Outputs.chunk00626) (.one 627 Outputs.chunk00627)) (.one 628 Outputs.chunk00628)) (.fork 629 (.one 629
    Outputs.chunk00629) (.one 630 Outputs.chunk00630))) (.fork 702 (.fork 701 (.fork 631 (.one 631
    Outputs.chunk00631) (.one 701 Outputs.chunk00701)) (.one 702 Outputs.chunk00702)) (.fork 703 (.one 703
    Outputs.chunk00703) (.one 704 Outputs.chunk00704))))) (.fork 714 (.fork 709 (.fork 707 (.fork 706 (.fork 705
    (.one 705 Outputs.chunk00705) (.one 706 Outputs.chunk00706)) (.one 707 Outputs.chunk00707)) (.fork 708 (.one 708
    Outputs.chunk00708) (.one 709 Outputs.chunk00709))) (.fork 712 (.fork 711 (.fork 710 (.one 710
    Outputs.chunk00710) (.one 711 Outputs.chunk00711)) (.one 712 Outputs.chunk00712)) (.fork 713 (.one 713
    Outputs.chunk00713) (.one 714 Outputs.chunk00714)))) (.fork 719 (.fork 717 (.fork 716 (.fork 715 (.one 715
    Outputs.chunk00715) (.one 716 Outputs.chunk00716)) (.one 717 Outputs.chunk00717)) (.fork 718 (.one 718
    Outputs.chunk00718) (.one 719 Outputs.chunk00719))) (.fork 722 (.fork 721 (.fork 720 (.one 720
    Outputs.chunk00720) (.one 721 Outputs.chunk00721)) (.one 722 Outputs.chunk00722)) (.fork 723 (.one 723
    Outputs.chunk00723) (.one 724 Outputs.chunk00724)))))) (.fork 744 (.fork 734 (.fork 729 (.fork 727 (.fork 726
    (.fork 725 (.one 725 Outputs.chunk00725) (.one 726 Outputs.chunk00726)) (.one 727 Outputs.chunk00727)) (.fork 728
    (.one 728 Outputs.chunk00728) (.one 729 Outputs.chunk00729))) (.fork 732 (.fork 731 (.fork 730 (.one 730
    Outputs.chunk00730) (.one 731 Outputs.chunk00731)) (.one 732 Outputs.chunk00732)) (.fork 733 (.one 733
    Outputs.chunk00733) (.one 734 Outputs.chunk00734)))) (.fork 739 (.fork 737 (.fork 736 (.fork 735 (.one 735
    Outputs.chunk00735) (.one 736 Outputs.chunk00736)) (.one 737 Outputs.chunk00737)) (.fork 738 (.one 738
    Outputs.chunk00738) (.one 739 Outputs.chunk00739))) (.fork 742 (.fork 741 (.fork 740 (.one 740
    Outputs.chunk00740) (.one 741 Outputs.chunk00741)) (.one 742 Outputs.chunk00742)) (.fork 743 (.one 743
    Outputs.chunk00743) (.one 744 Outputs.chunk00744))))) (.fork 1268 (.fork 1263 (.fork 1259 (.fork 1258 (.fork 1257
    (.one 1257 Outputs.chunk01257) (.one 1258 Outputs.chunk01258)) (.one 1259 Outputs.chunk01259)) (.fork 1262
    (.one 1262 Outputs.chunk01262) (.one 1263 Outputs.chunk01263))) (.fork 1266 (.fork 1265 (.fork 1264 (.one 1264
    Outputs.chunk01264) (.one 1265 Outputs.chunk01265)) (.one 1266 Outputs.chunk01266)) (.fork 1267 (.one 1267
    Outputs.chunk01267) (.one 1268 Outputs.chunk01268)))) (.fork 1273 (.fork 1271 (.fork 1270 (.fork 1269 (.one 1269
    Outputs.chunk01269) (.one 1270 Outputs.chunk01270)) (.one 1271 Outputs.chunk01271)) (.fork 1272 (.one 1272
    Outputs.chunk01272) (.one 1273 Outputs.chunk01273))) (.fork 1276 (.fork 1275 (.fork 1274 (.one 1274
    Outputs.chunk01274) (.one 1275 Outputs.chunk01275)) (.one 1276 Outputs.chunk01276)) (.fork 1277 (.one 1277
    Outputs.chunk01277) (.one 1278 Outputs.chunk01278))))))) (.fork 1318 (.fork 1298 (.fork 1288 (.fork 1283
    (.fork 1281 (.fork 1280 (.fork 1279 (.one 1279 Outputs.chunk01279) (.one 1280 Outputs.chunk01280)) (.one 1281
    Outputs.chunk01281)) (.fork 1282 (.one 1282 Outputs.chunk01282) (.one 1283 Outputs.chunk01283))) (.fork 1286
    (.fork 1285 (.fork 1284 (.one 1284 Outputs.chunk01284) (.one 1285 Outputs.chunk01285)) (.one 1286
    Outputs.chunk01286)) (.fork 1287 (.one 1287 Outputs.chunk01287) (.one 1288 Outputs.chunk01288)))) (.fork 1293
    (.fork 1291 (.fork 1290 (.fork 1289 (.one 1289 Outputs.chunk01289) (.one 1290 Outputs.chunk01290)) (.one 1291
    Outputs.chunk01291)) (.fork 1292 (.one 1292 Outputs.chunk01292) (.one 1293 Outputs.chunk01293))) (.fork 1296
    (.fork 1295 (.fork 1294 (.one 1294 Outputs.chunk01294) (.one 1295 Outputs.chunk01295)) (.one 1296
    Outputs.chunk01296)) (.fork 1297 (.one 1297 Outputs.chunk01297) (.one 1298 Outputs.chunk01298))))) (.fork 1308
    (.fork 1303 (.fork 1301 (.fork 1300 (.fork 1299 (.one 1299 Outputs.chunk01299) (.one 1300 Outputs.chunk01300))
    (.one 1301 Outputs.chunk01301)) (.fork 1302 (.one 1302 Outputs.chunk01302) (.one 1303 Outputs.chunk01303)))
    (.fork 1306 (.fork 1305 (.fork 1304 (.one 1304 Outputs.chunk01304) (.one 1305 Outputs.chunk01305)) (.one 1306
    Outputs.chunk01306)) (.fork 1307 (.one 1307 Outputs.chunk01307) (.one 1308 Outputs.chunk01308)))) (.fork 1313
    (.fork 1311 (.fork 1310 (.fork 1309 (.one 1309 Outputs.chunk01309) (.one 1310 Outputs.chunk01310)) (.one 1311
    Outputs.chunk01311)) (.fork 1312 (.one 1312 Outputs.chunk01312) (.one 1313 Outputs.chunk01313))) (.fork 1316
    (.fork 1315 (.fork 1314 (.one 1314 Outputs.chunk01314) (.one 1315 Outputs.chunk01315)) (.one 1316
    Outputs.chunk01316)) (.fork 1317 (.one 1317 Outputs.chunk01317) (.one 1318 Outputs.chunk01318)))))) (.fork 1344
    (.fork 1328 (.fork 1323 (.fork 1321 (.fork 1320 (.fork 1319 (.one 1319 Outputs.chunk01319) (.one 1320
    Outputs.chunk01320)) (.one 1321 Outputs.chunk01321)) (.fork 1322 (.one 1322 Outputs.chunk01322) (.one 1323
    Outputs.chunk01323))) (.fork 1326 (.fork 1325 (.fork 1324 (.one 1324 Outputs.chunk01324) (.one 1325
    Outputs.chunk01325)) (.one 1326 Outputs.chunk01326)) (.fork 1327 (.one 1327 Outputs.chunk01327) (.one 1328
    Outputs.chunk01328)))) (.fork 1333 (.fork 1331 (.fork 1330 (.fork 1329 (.one 1329 Outputs.chunk01329) (.one 1330
    Outputs.chunk01330)) (.one 1331 Outputs.chunk01331)) (.fork 1332 (.one 1332 Outputs.chunk01332) (.one 1333
    Outputs.chunk01333))) (.fork 1336 (.fork 1335 (.fork 1334 (.one 1334 Outputs.chunk01334) (.one 1335
    Outputs.chunk01335)) (.one 1336 Outputs.chunk01336)) (.fork 1337 (.one 1337 Outputs.chunk01337) (.one 1344
    Outputs.chunk01344))))) (.fork 2387 (.fork 2382 (.fork 2380 (.fork 2379 (.fork 2378 (.one 2378
    Outputs.chunk02378) (.one 2379 Outputs.chunk02379)) (.one 2380 Outputs.chunk02380)) (.fork 2381 (.one 2381
    Outputs.chunk02381) (.one 2382 Outputs.chunk02382))) (.fork 2385 (.fork 2384 (.fork 2383 (.one 2383
    Outputs.chunk02383) (.one 2384 Outputs.chunk02384)) (.one 2385 Outputs.chunk02385)) (.fork 2386 (.one 2386
    Outputs.chunk02386) (.one 2387 Outputs.chunk02387)))) (.fork 2392 (.fork 2390 (.fork 2389 (.fork 2388 (.one 2388
    Outputs.chunk02388) (.one 2389 Outputs.chunk02389)) (.one 2390 Outputs.chunk02390)) (.fork 2391 (.one 2391
    Outputs.chunk02391) (.one 2392 Outputs.chunk02392))) (.fork 2395 (.fork 2394 (.fork 2393 (.one 2393
    Outputs.chunk02393) (.one 2394 Outputs.chunk02394)) (.one 2395 Outputs.chunk02395)) (.fork 2396 (.one 2396
    Outputs.chunk02396) (.one 2397 Outputs.chunk02397))))))))
  cstart := ChunkTree.get (.fork 13 (.fork 5 (.one 5 CopyStarts.chunk00005) (.one 13 CopyStarts.chunk00013)) (.one 14
    CopyStarts.chunk00014))
  copy := ChunkTree.get (.fork 185 (.fork 184 (.one 184 Copies.chunk00184) (.one 185 Copies.chunk00185)) (.one 186
    Copies.chunk00186))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 27648 to 27655. -/
theorem rows000 : run test 27648 8 = true := by decide +kernel
/-- Rows 27656 to 27663. -/
theorem rows001 : run test 27656 8 = true := by decide +kernel
/-- Rows 27664 to 27671. -/
theorem rows002 : run test 27664 8 = true := by decide +kernel
/-- Rows 27672 to 27679. -/
theorem rows003 : run test 27672 8 = true := by decide +kernel
/-- Rows 27680 to 27687. -/
theorem rows004 : run test 27680 8 = true := by decide +kernel
/-- Rows 27688 to 27695. -/
theorem rows005 : run test 27688 8 = true := by decide +kernel
/-- Rows 27696 to 27703. -/
theorem rows006 : run test 27696 8 = true := by decide +kernel
/-- Rows 27704 to 27711. -/
theorem rows007 : run test 27704 8 = true := by decide +kernel
/-- Rows 27712 to 27719. -/
theorem rows008 : run test 27712 8 = true := by decide +kernel
/-- Rows 27720 to 27727. -/
theorem rows009 : run test 27720 8 = true := by decide +kernel
/-- Rows 27728 to 27735. -/
theorem rows010 : run test 27728 8 = true := by decide +kernel
/-- Rows 27736 to 27743. -/
theorem rows011 : run test 27736 8 = true := by decide +kernel
/-- Rows 27744 to 27751. -/
theorem rows012 : run test 27744 8 = true := by decide +kernel
/-- Rows 27752 to 27759. -/
theorem rows013 : run test 27752 8 = true := by decide +kernel
/-- Rows 27760 to 27767. -/
theorem rows014 : run test 27760 8 = true := by decide +kernel
/-- Rows 27768 to 27775. -/
theorem rows015 : run test 27768 8 = true := by decide +kernel
/-- Rows 27776 to 27783. -/
theorem rows016 : run test 27776 8 = true := by decide +kernel
/-- Rows 27784 to 27791. -/
theorem rows017 : run test 27784 8 = true := by decide +kernel
/-- Rows 27792 to 27799. -/
theorem rows018 : run test 27792 8 = true := by decide +kernel
/-- Rows 27800 to 27807. -/
theorem rows019 : run test 27800 8 = true := by decide +kernel
/-- Rows 27808 to 27815. -/
theorem rows020 : run test 27808 8 = true := by decide +kernel
/-- Rows 27816 to 27823. -/
theorem rows021 : run test 27816 8 = true := by decide +kernel
/-- Rows 27824 to 27831. -/
theorem rows022 : run test 27824 8 = true := by decide +kernel
/-- Rows 27832 to 27839. -/
theorem rows023 : run test 27832 8 = true := by decide +kernel
/-- Rows 27840 to 27847. -/
theorem rows024 : run test 27840 8 = true := by decide +kernel
/-- Rows 27848 to 27855. -/
theorem rows025 : run test 27848 8 = true := by decide +kernel
/-- Rows 27856 to 27863. -/
theorem rows026 : run test 27856 8 = true := by decide +kernel
/-- Rows 27864 to 27871. -/
theorem rows027 : run test 27864 8 = true := by decide +kernel
/-- Rows 27872 to 27879. -/
theorem rows028 : run test 27872 8 = true := by decide +kernel
/-- Rows 27880 to 27887. -/
theorem rows029 : run test 27880 8 = true := by decide +kernel
/-- Rows 27888 to 27895. -/
theorem rows030 : run test 27888 8 = true := by decide +kernel
/-- Rows 27896 to 27903. -/
theorem rows031 : run test 27896 8 = true := by decide +kernel
/-- Rows 27904 to 27911. -/
theorem rows032 : run test 27904 8 = true := by decide +kernel
/-- Rows 27912 to 27919. -/
theorem rows033 : run test 27912 8 = true := by decide +kernel
/-- Rows 27920 to 27927. -/
theorem rows034 : run test 27920 8 = true := by decide +kernel
/-- Rows 27928 to 27935. -/
theorem rows035 : run test 27928 8 = true := by decide +kernel
/-- Rows 27936 to 27943. -/
theorem rows036 : run test 27936 8 = true := by decide +kernel
/-- Rows 27944 to 27951. -/
theorem rows037 : run test 27944 8 = true := by decide +kernel
/-- Rows 27952 to 27959. -/
theorem rows038 : run test 27952 8 = true := by decide +kernel
/-- Rows 27960 to 27967. -/
theorem rows039 : run test 27960 8 = true := by decide +kernel
/-- Rows 27968 to 27975. -/
theorem rows040 : run test 27968 8 = true := by decide +kernel
/-- Rows 27976 to 27983. -/
theorem rows041 : run test 27976 8 = true := by decide +kernel
/-- Rows 27984 to 27991. -/
theorem rows042 : run test 27984 8 = true := by decide +kernel
/-- Rows 27992 to 27999. -/
theorem rows043 : run test 27992 8 = true := by decide +kernel
/-- Rows 28000 to 28007. -/
theorem rows044 : run test 28000 8 = true := by decide +kernel
/-- Rows 28008 to 28015. -/
theorem rows045 : run test 28008 8 = true := by decide +kernel
/-- Rows 28016 to 28023. -/
theorem rows046 : run test 28016 8 = true := by decide +kernel
/-- Rows 28024 to 28031. -/
theorem rows047 : run test 28024 8 = true := by decide +kernel
/-- Rows 28032 to 28039. -/
theorem rows048 : run test 28032 8 = true := by decide +kernel
/-- Rows 28040 to 28047. -/
theorem rows049 : run test 28040 8 = true := by decide +kernel
/-- Rows 28048 to 28055. -/
theorem rows050 : run test 28048 8 = true := by decide +kernel
/-- Rows 28056 to 28063. -/
theorem rows051 : run test 28056 8 = true := by decide +kernel
/-- Rows 28064 to 28071. -/
theorem rows052 : run test 28064 8 = true := by decide +kernel
/-- Rows 28072 to 28079. -/
theorem rows053 : run test 28072 8 = true := by decide +kernel
/-- Rows 28080 to 28087. -/
theorem rows054 : run test 28080 8 = true := by decide +kernel
/-- Rows 28088 to 28095. -/
theorem rows055 : run test 28088 8 = true := by decide +kernel
/-- Rows 28096 to 28103. -/
theorem rows056 : run test 28096 8 = true := by decide +kernel
/-- Rows 28104 to 28111. -/
theorem rows057 : run test 28104 8 = true := by decide +kernel
/-- Rows 28112 to 28119. -/
theorem rows058 : run test 28112 8 = true := by decide +kernel
/-- Rows 28120 to 28127. -/
theorem rows059 : run test 28120 8 = true := by decide +kernel
/-- Rows 28128 to 28135. -/
theorem rows060 : run test 28128 8 = true := by decide +kernel
/-- Rows 28136 to 28143. -/
theorem rows061 : run test 28136 8 = true := by decide +kernel
/-- Rows 28144 to 28151. -/
theorem rows062 : run test 28144 8 = true := by decide +kernel
/-- Rows 28152 to 28159. -/
theorem rows063 : run test 28152 8 = true := by decide +kernel
/-- Rows 28160 to 28167. -/
theorem rows064 : run test 28160 8 = true := by decide +kernel
/-- Rows 28168 to 28175. -/
theorem rows065 : run test 28168 8 = true := by decide +kernel
/-- Rows 28176 to 28183. -/
theorem rows066 : run test 28176 8 = true := by decide +kernel
/-- Rows 28184 to 28191. -/
theorem rows067 : run test 28184 8 = true := by decide +kernel
/-- Rows 28192 to 28199. -/
theorem rows068 : run test 28192 8 = true := by decide +kernel
/-- Rows 28200 to 28207. -/
theorem rows069 : run test 28200 8 = true := by decide +kernel
/-- Rows 28208 to 28215. -/
theorem rows070 : run test 28208 8 = true := by decide +kernel
/-- Rows 28216 to 28223. -/
theorem rows071 : run test 28216 8 = true := by decide +kernel
/-- Rows 28224 to 28231. -/
theorem rows072 : run test 28224 8 = true := by decide +kernel
/-- Rows 28232 to 28239. -/
theorem rows073 : run test 28232 8 = true := by decide +kernel
/-- Rows 28240 to 28247. -/
theorem rows074 : run test 28240 8 = true := by decide +kernel
/-- Rows 28248 to 28255. -/
theorem rows075 : run test 28248 8 = true := by decide +kernel
/-- Rows 28256 to 28263. -/
theorem rows076 : run test 28256 8 = true := by decide +kernel
/-- Rows 28264 to 28271. -/
theorem rows077 : run test 28264 8 = true := by decide +kernel
/-- Rows 28272 to 28279. -/
theorem rows078 : run test 28272 8 = true := by decide +kernel
/-- Rows 28280 to 28287. -/
theorem rows079 : run test 28280 8 = true := by decide +kernel
/-- Rows 28288 to 28295. -/
theorem rows080 : run test 28288 8 = true := by decide +kernel
/-- Rows 28296 to 28303. -/
theorem rows081 : run test 28296 8 = true := by decide +kernel
/-- Rows 28304 to 28311. -/
theorem rows082 : run test 28304 8 = true := by decide +kernel
/-- Rows 28312 to 28319. -/
theorem rows083 : run test 28312 8 = true := by decide +kernel
/-- Rows 28320 to 28327. -/
theorem rows084 : run test 28320 8 = true := by decide +kernel
/-- Rows 28328 to 28335. -/
theorem rows085 : run test 28328 8 = true := by decide +kernel
/-- Rows 28336 to 28343. -/
theorem rows086 : run test 28336 8 = true := by decide +kernel
/-- Rows 28344 to 28351. -/
theorem rows087 : run test 28344 8 = true := by decide +kernel
/-- Rows 28352 to 28359. -/
theorem rows088 : run test 28352 8 = true := by decide +kernel
/-- Rows 28360 to 28367. -/
theorem rows089 : run test 28360 8 = true := by decide +kernel
/-- Rows 28368 to 28375. -/
theorem rows090 : run test 28368 8 = true := by decide +kernel
/-- Rows 28376 to 28383. -/
theorem rows091 : run test 28376 8 = true := by decide +kernel
/-- Rows 28384 to 28391. -/
theorem rows092 : run test 28384 8 = true := by decide +kernel
/-- Rows 28392 to 28399. -/
theorem rows093 : run test 28392 8 = true := by decide +kernel
/-- Rows 28400 to 28407. -/
theorem rows094 : run test 28400 8 = true := by decide +kernel
/-- Rows 28408 to 28415. -/
theorem rows095 : run test 28408 8 = true := by decide +kernel
/-- Rows 28416 to 28423. -/
theorem rows096 : run test 28416 8 = true := by decide +kernel
/-- Rows 28424 to 28431. -/
theorem rows097 : run test 28424 8 = true := by decide +kernel
/-- Rows 28432 to 28439. -/
theorem rows098 : run test 28432 8 = true := by decide +kernel
/-- Rows 28440 to 28447. -/
theorem rows099 : run test 28440 8 = true := by decide +kernel
/-- Rows 28448 to 28455. -/
theorem rows100 : run test 28448 8 = true := by decide +kernel
/-- Rows 28456 to 28463. -/
theorem rows101 : run test 28456 8 = true := by decide +kernel
/-- Rows 28464 to 28471. -/
theorem rows102 : run test 28464 8 = true := by decide +kernel
/-- Rows 28472 to 28479. -/
theorem rows103 : run test 28472 8 = true := by decide +kernel
/-- Rows 28480 to 28487. -/
theorem rows104 : run test 28480 8 = true := by decide +kernel
/-- Rows 28488 to 28495. -/
theorem rows105 : run test 28488 8 = true := by decide +kernel
/-- Rows 28496 to 28503. -/
theorem rows106 : run test 28496 8 = true := by decide +kernel
/-- Rows 28504 to 28511. -/
theorem rows107 : run test 28504 8 = true := by decide +kernel
/-- Rows 28512 to 28519. -/
theorem rows108 : run test 28512 8 = true := by decide +kernel
/-- Rows 28520 to 28527. -/
theorem rows109 : run test 28520 8 = true := by decide +kernel
/-- Rows 28528 to 28535. -/
theorem rows110 : run test 28528 8 = true := by decide +kernel
/-- Rows 28536 to 28543. -/
theorem rows111 : run test 28536 8 = true := by decide +kernel
/-- Rows 28544 to 28551. -/
theorem rows112 : run test 28544 8 = true := by decide +kernel
/-- Rows 28552 to 28559. -/
theorem rows113 : run test 28552 8 = true := by decide +kernel
/-- Rows 28560 to 28567. -/
theorem rows114 : run test 28560 8 = true := by decide +kernel
/-- Rows 28568 to 28575. -/
theorem rows115 : run test 28568 8 = true := by decide +kernel
/-- Rows 28576 to 28583. -/
theorem rows116 : run test 28576 8 = true := by decide +kernel
/-- Rows 28584 to 28591. -/
theorem rows117 : run test 28584 8 = true := by decide +kernel
/-- Rows 28592 to 28599. -/
theorem rows118 : run test 28592 8 = true := by decide +kernel
/-- Rows 28600 to 28607. -/
theorem rows119 : run test 28600 8 = true := by decide +kernel
/-- Rows 28608 to 28615. -/
theorem rows120 : run test 28608 8 = true := by decide +kernel
/-- Rows 28616 to 28623. -/
theorem rows121 : run test 28616 8 = true := by decide +kernel
/-- Rows 28624 to 28631. -/
theorem rows122 : run test 28624 8 = true := by decide +kernel
/-- Rows 28632 to 28639. -/
theorem rows123 : run test 28632 8 = true := by decide +kernel
/-- Rows 28640 to 28647. -/
theorem rows124 : run test 28640 8 = true := by decide +kernel
/-- Rows 28648 to 28655. -/
theorem rows125 : run test 28648 8 = true := by decide +kernel
/-- Rows 28656 to 28663. -/
theorem rows126 : run test 28656 8 = true := by decide +kernel
/-- Rows 28664 to 28671. -/
theorem rows127 : run test 28664 8 = true := by decide +kernel

/-- Rows 27648 to 27775 pass. -/
theorem upto0016 : Upto test 27648 128 :=
  Upto.nil (p := test) (a := 27648) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 27648 to 27903 pass. -/
theorem upto0032 : Upto test 27648 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 27648 to 28031 pass. -/
theorem upto0048 : Upto test 27648 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 27648 to 28159 pass. -/
theorem upto0064 : Upto test 27648 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 27648 to 28287 pass. -/
theorem upto0080 : Upto test 27648 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 27648 to 28415 pass. -/
theorem upto0096 : Upto test 27648 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 27648 to 28543 pass. -/
theorem upto0112 : Upto test 27648 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 27648 to 28671 pass. -/
theorem rows : Upto test 27648 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part027
