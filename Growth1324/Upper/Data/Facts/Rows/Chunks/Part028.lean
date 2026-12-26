import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part001
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part009
import Growth1324.Upper.Data.Rows.Outputs.Part010
import Growth1324.Upper.Data.Rows.Outputs.Part011
import Growth1324.Upper.Data.Rows.Outputs.Part016
import Growth1324.Upper.Data.Rows.Outputs.Part017
import Growth1324.Upper.Data.Rows.Outputs.Part018
import Growth1324.Upper.Data.Rows.Outputs.Part030

/-! Rows 28672 to 29695 of the row test, window 28 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part028` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part028
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[23,24,25,26,27,40,41,42,43,44,110,111,112,113,114,115],[28],[2,3,5,
    13,14],[744,745,746,747,748,749,750,792,793,794,795,796,797,798,799,800,801,802,803,804,805,806,807,808,809,810,
    811,812,813,814,815,816,817,818,819,820,821,822,823,824,825,826,827,828,829,830,831,832,833,834,835,836,837,838,
    839,840,841,847,848,849,850,851,852,853,854,855,856,857,858,859,860,861,862,863,864,865,866,867,868,869,870,871,
    872,1300,1301,1302,1303,1304,1305,1306,1307,1313,1314,1315,1316,1319,1322,1323,1324,1325,1326,1327,1328,1329,1330,
    1331,1332,1333,1334,1335,1336,1337,1338,1339,1340,1341,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,
    1353,1354,1355,1356,1357,1358,1359,1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371,1372,1373,1374,
    1375,1376,1377,1378,1379,1380,1381,1382,1383,1384,1385,1386,1387,1388,1389,1390,1391,1392,1393,1394,1395,1396,
    1397,1398,1399,1400,1401,1402,1403,1404,1405,1406,1407,1415,2393,2394,2395,2396,2397,2398,2399,2400,2401,2402,
    2403,2404,2405,2406,2407,2408,2409,2410,2411,2412,2413],[5,14],[186,187],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 42 (.fork 26 (.fork 24 (.fork 23 (.one 23 Edges.chunk00023) (.one 24
    Edges.chunk00024)) (.fork 25 (.one 25 Edges.chunk00025) (.one 26 Edges.chunk00026))) (.fork 40 (.fork 27 (.one 27
    Edges.chunk00027) (.one 40 Edges.chunk00040)) (.fork 41 (.one 41 Edges.chunk00041) (.one 42 Edges.chunk00042))))
    (.fork 111 (.fork 44 (.fork 43 (.one 43 Edges.chunk00043) (.one 44 Edges.chunk00044)) (.fork 110 (.one 110
    Edges.chunk00110) (.one 111 Edges.chunk00111))) (.fork 113 (.fork 112 (.one 112 Edges.chunk00112) (.one 113
    Edges.chunk00113)) (.fork 114 (.one 114 Edges.chunk00114) (.one 115 Edges.chunk00115)))))
  gauge := ChunkTree.get (.one 28 Gauges.chunk00028)
  start := ChunkTree.get (.fork 5 (.fork 3 (.fork 2 (.one 2 OutputStarts.chunk00002) (.one 3
    OutputStarts.chunk00003)) (.one 5 OutputStarts.chunk00005)) (.fork 13 (.one 13 OutputStarts.chunk00013) (.one 14
    OutputStarts.chunk00014)))
  out := ChunkTree.get (.fork 1327 (.fork 835 (.fork 810 (.fork 797 (.fork 750 (.fork 747 (.fork 745 (.fork 744
    (.one 744 Outputs.chunk00744) (.one 745 Outputs.chunk00745)) (.fork 746 (.one 746 Outputs.chunk00746) (.one 747
    Outputs.chunk00747))) (.fork 749 (.fork 748 (.one 748 Outputs.chunk00748) (.one 749 Outputs.chunk00749))
    (.one 750 Outputs.chunk00750))) (.fork 794 (.fork 793 (.fork 792 (.one 792 Outputs.chunk00792) (.one 793
    Outputs.chunk00793)) (.one 794 Outputs.chunk00794)) (.fork 796 (.fork 795 (.one 795 Outputs.chunk00795) (.one 796
    Outputs.chunk00796)) (.one 797 Outputs.chunk00797)))) (.fork 804 (.fork 801 (.fork 799 (.fork 798 (.one 798
    Outputs.chunk00798) (.one 799 Outputs.chunk00799)) (.fork 800 (.one 800 Outputs.chunk00800) (.one 801
    Outputs.chunk00801))) (.fork 803 (.fork 802 (.one 802 Outputs.chunk00802) (.one 803 Outputs.chunk00803))
    (.one 804 Outputs.chunk00804))) (.fork 807 (.fork 806 (.fork 805 (.one 805 Outputs.chunk00805) (.one 806
    Outputs.chunk00806)) (.one 807 Outputs.chunk00807)) (.fork 809 (.fork 808 (.one 808 Outputs.chunk00808) (.one 809
    Outputs.chunk00809)) (.one 810 Outputs.chunk00810))))) (.fork 823 (.fork 817 (.fork 814 (.fork 812 (.fork 811
    (.one 811 Outputs.chunk00811) (.one 812 Outputs.chunk00812)) (.fork 813 (.one 813 Outputs.chunk00813) (.one 814
    Outputs.chunk00814))) (.fork 816 (.fork 815 (.one 815 Outputs.chunk00815) (.one 816 Outputs.chunk00816))
    (.one 817 Outputs.chunk00817))) (.fork 820 (.fork 819 (.fork 818 (.one 818 Outputs.chunk00818) (.one 819
    Outputs.chunk00819)) (.one 820 Outputs.chunk00820)) (.fork 822 (.fork 821 (.one 821 Outputs.chunk00821) (.one 822
    Outputs.chunk00822)) (.one 823 Outputs.chunk00823)))) (.fork 829 (.fork 826 (.fork 825 (.fork 824 (.one 824
    Outputs.chunk00824) (.one 825 Outputs.chunk00825)) (.one 826 Outputs.chunk00826)) (.fork 828 (.fork 827 (.one 827
    Outputs.chunk00827) (.one 828 Outputs.chunk00828)) (.one 829 Outputs.chunk00829))) (.fork 832 (.fork 831
    (.fork 830 (.one 830 Outputs.chunk00830) (.one 831 Outputs.chunk00831)) (.one 832 Outputs.chunk00832)) (.fork 834
    (.fork 833 (.one 833 Outputs.chunk00833) (.one 834 Outputs.chunk00834)) (.one 835 Outputs.chunk00835))))))
    (.fork 866 (.fork 853 (.fork 847 (.fork 839 (.fork 837 (.fork 836 (.one 836 Outputs.chunk00836) (.one 837
    Outputs.chunk00837)) (.fork 838 (.one 838 Outputs.chunk00838) (.one 839 Outputs.chunk00839))) (.fork 841
    (.fork 840 (.one 840 Outputs.chunk00840) (.one 841 Outputs.chunk00841)) (.one 847 Outputs.chunk00847)))
    (.fork 850 (.fork 849 (.fork 848 (.one 848 Outputs.chunk00848) (.one 849 Outputs.chunk00849)) (.one 850
    Outputs.chunk00850)) (.fork 852 (.fork 851 (.one 851 Outputs.chunk00851) (.one 852 Outputs.chunk00852)) (.one 853
    Outputs.chunk00853)))) (.fork 860 (.fork 857 (.fork 855 (.fork 854 (.one 854 Outputs.chunk00854) (.one 855
    Outputs.chunk00855)) (.fork 856 (.one 856 Outputs.chunk00856) (.one 857 Outputs.chunk00857))) (.fork 859
    (.fork 858 (.one 858 Outputs.chunk00858) (.one 859 Outputs.chunk00859)) (.one 860 Outputs.chunk00860)))
    (.fork 863 (.fork 862 (.fork 861 (.one 861 Outputs.chunk00861) (.one 862 Outputs.chunk00862)) (.one 863
    Outputs.chunk00863)) (.fork 865 (.fork 864 (.one 864 Outputs.chunk00864) (.one 865 Outputs.chunk00865)) (.one 866
    Outputs.chunk00866))))) (.fork 1306 (.fork 1300 (.fork 870 (.fork 868 (.fork 867 (.one 867 Outputs.chunk00867)
    (.one 868 Outputs.chunk00868)) (.fork 869 (.one 869 Outputs.chunk00869) (.one 870 Outputs.chunk00870)))
    (.fork 872 (.fork 871 (.one 871 Outputs.chunk00871) (.one 872 Outputs.chunk00872)) (.one 1300
    Outputs.chunk01300))) (.fork 1303 (.fork 1302 (.fork 1301 (.one 1301 Outputs.chunk01301) (.one 1302
    Outputs.chunk01302)) (.one 1303 Outputs.chunk01303)) (.fork 1305 (.fork 1304 (.one 1304 Outputs.chunk01304)
    (.one 1305 Outputs.chunk01305)) (.one 1306 Outputs.chunk01306)))) (.fork 1319 (.fork 1314 (.fork 1313 (.fork 1307
    (.one 1307 Outputs.chunk01307) (.one 1313 Outputs.chunk01313)) (.one 1314 Outputs.chunk01314)) (.fork 1316
    (.fork 1315 (.one 1315 Outputs.chunk01315) (.one 1316 Outputs.chunk01316)) (.one 1319 Outputs.chunk01319)))
    (.fork 1324 (.fork 1323 (.fork 1322 (.one 1322 Outputs.chunk01322) (.one 1323 Outputs.chunk01323)) (.one 1324
    Outputs.chunk01324)) (.fork 1326 (.fork 1325 (.one 1325 Outputs.chunk01325) (.one 1326 Outputs.chunk01326))
    (.one 1327 Outputs.chunk01327))))))) (.fork 1378 (.fork 1353 (.fork 1340 (.fork 1334 (.fork 1331 (.fork 1329
    (.fork 1328 (.one 1328 Outputs.chunk01328) (.one 1329 Outputs.chunk01329)) (.fork 1330 (.one 1330
    Outputs.chunk01330) (.one 1331 Outputs.chunk01331))) (.fork 1333 (.fork 1332 (.one 1332 Outputs.chunk01332)
    (.one 1333 Outputs.chunk01333)) (.one 1334 Outputs.chunk01334))) (.fork 1337 (.fork 1336 (.fork 1335 (.one 1335
    Outputs.chunk01335) (.one 1336 Outputs.chunk01336)) (.one 1337 Outputs.chunk01337)) (.fork 1339 (.fork 1338
    (.one 1338 Outputs.chunk01338) (.one 1339 Outputs.chunk01339)) (.one 1340 Outputs.chunk01340)))) (.fork 1347
    (.fork 1344 (.fork 1342 (.fork 1341 (.one 1341 Outputs.chunk01341) (.one 1342 Outputs.chunk01342)) (.fork 1343
    (.one 1343 Outputs.chunk01343) (.one 1344 Outputs.chunk01344))) (.fork 1346 (.fork 1345 (.one 1345
    Outputs.chunk01345) (.one 1346 Outputs.chunk01346)) (.one 1347 Outputs.chunk01347))) (.fork 1350 (.fork 1349
    (.fork 1348 (.one 1348 Outputs.chunk01348) (.one 1349 Outputs.chunk01349)) (.one 1350 Outputs.chunk01350))
    (.fork 1352 (.fork 1351 (.one 1351 Outputs.chunk01351) (.one 1352 Outputs.chunk01352)) (.one 1353
    Outputs.chunk01353))))) (.fork 1366 (.fork 1360 (.fork 1357 (.fork 1355 (.fork 1354 (.one 1354
    Outputs.chunk01354) (.one 1355 Outputs.chunk01355)) (.fork 1356 (.one 1356 Outputs.chunk01356) (.one 1357
    Outputs.chunk01357))) (.fork 1359 (.fork 1358 (.one 1358 Outputs.chunk01358) (.one 1359 Outputs.chunk01359))
    (.one 1360 Outputs.chunk01360))) (.fork 1363 (.fork 1362 (.fork 1361 (.one 1361 Outputs.chunk01361) (.one 1362
    Outputs.chunk01362)) (.one 1363 Outputs.chunk01363)) (.fork 1365 (.fork 1364 (.one 1364 Outputs.chunk01364)
    (.one 1365 Outputs.chunk01365)) (.one 1366 Outputs.chunk01366)))) (.fork 1372 (.fork 1369 (.fork 1368 (.fork 1367
    (.one 1367 Outputs.chunk01367) (.one 1368 Outputs.chunk01368)) (.one 1369 Outputs.chunk01369)) (.fork 1371
    (.fork 1370 (.one 1370 Outputs.chunk01370) (.one 1371 Outputs.chunk01371)) (.one 1372 Outputs.chunk01372)))
    (.fork 1375 (.fork 1374 (.fork 1373 (.one 1373 Outputs.chunk01373) (.one 1374 Outputs.chunk01374)) (.one 1375
    Outputs.chunk01375)) (.fork 1377 (.fork 1376 (.one 1376 Outputs.chunk01376) (.one 1377 Outputs.chunk01377))
    (.one 1378 Outputs.chunk01378)))))) (.fork 1404 (.fork 1391 (.fork 1385 (.fork 1382 (.fork 1380 (.fork 1379
    (.one 1379 Outputs.chunk01379) (.one 1380 Outputs.chunk01380)) (.fork 1381 (.one 1381 Outputs.chunk01381)
    (.one 1382 Outputs.chunk01382))) (.fork 1384 (.fork 1383 (.one 1383 Outputs.chunk01383) (.one 1384
    Outputs.chunk01384)) (.one 1385 Outputs.chunk01385))) (.fork 1388 (.fork 1387 (.fork 1386 (.one 1386
    Outputs.chunk01386) (.one 1387 Outputs.chunk01387)) (.one 1388 Outputs.chunk01388)) (.fork 1390 (.fork 1389
    (.one 1389 Outputs.chunk01389) (.one 1390 Outputs.chunk01390)) (.one 1391 Outputs.chunk01391)))) (.fork 1398
    (.fork 1395 (.fork 1393 (.fork 1392 (.one 1392 Outputs.chunk01392) (.one 1393 Outputs.chunk01393)) (.fork 1394
    (.one 1394 Outputs.chunk01394) (.one 1395 Outputs.chunk01395))) (.fork 1397 (.fork 1396 (.one 1396
    Outputs.chunk01396) (.one 1397 Outputs.chunk01397)) (.one 1398 Outputs.chunk01398))) (.fork 1401 (.fork 1400
    (.fork 1399 (.one 1399 Outputs.chunk01399) (.one 1400 Outputs.chunk01400)) (.one 1401 Outputs.chunk01401))
    (.fork 1403 (.fork 1402 (.one 1402 Outputs.chunk01402) (.one 1403 Outputs.chunk01403)) (.one 1404
    Outputs.chunk01404))))) (.fork 2401 (.fork 2395 (.fork 1415 (.fork 1406 (.fork 1405 (.one 1405
    Outputs.chunk01405) (.one 1406 Outputs.chunk01406)) (.fork 1407 (.one 1407 Outputs.chunk01407) (.one 1415
    Outputs.chunk01415))) (.fork 2394 (.fork 2393 (.one 2393 Outputs.chunk02393) (.one 2394 Outputs.chunk02394))
    (.one 2395 Outputs.chunk02395))) (.fork 2398 (.fork 2397 (.fork 2396 (.one 2396 Outputs.chunk02396) (.one 2397
    Outputs.chunk02397)) (.one 2398 Outputs.chunk02398)) (.fork 2400 (.fork 2399 (.one 2399 Outputs.chunk02399)
    (.one 2400 Outputs.chunk02400)) (.one 2401 Outputs.chunk02401)))) (.fork 2407 (.fork 2404 (.fork 2403 (.fork 2402
    (.one 2402 Outputs.chunk02402) (.one 2403 Outputs.chunk02403)) (.one 2404 Outputs.chunk02404)) (.fork 2406
    (.fork 2405 (.one 2405 Outputs.chunk02405) (.one 2406 Outputs.chunk02406)) (.one 2407 Outputs.chunk02407)))
    (.fork 2410 (.fork 2409 (.fork 2408 (.one 2408 Outputs.chunk02408) (.one 2409 Outputs.chunk02409)) (.one 2410
    Outputs.chunk02410)) (.fork 2412 (.fork 2411 (.one 2411 Outputs.chunk02411) (.one 2412 Outputs.chunk02412))
    (.one 2413 Outputs.chunk02413))))))))
  cstart := ChunkTree.get (.fork 5 (.one 5 CopyStarts.chunk00005) (.one 14 CopyStarts.chunk00014))
  copy := ChunkTree.get (.fork 186 (.one 186 Copies.chunk00186) (.one 187 Copies.chunk00187))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 28672 to 28679. -/
theorem rows000 : run test 28672 8 = true := by decide +kernel
/-- Rows 28680 to 28687. -/
theorem rows001 : run test 28680 8 = true := by decide +kernel
/-- Rows 28688 to 28695. -/
theorem rows002 : run test 28688 8 = true := by decide +kernel
/-- Rows 28696 to 28703. -/
theorem rows003 : run test 28696 8 = true := by decide +kernel
/-- Rows 28704 to 28711. -/
theorem rows004 : run test 28704 8 = true := by decide +kernel
/-- Rows 28712 to 28719. -/
theorem rows005 : run test 28712 8 = true := by decide +kernel
/-- Rows 28720 to 28727. -/
theorem rows006 : run test 28720 8 = true := by decide +kernel
/-- Rows 28728 to 28735. -/
theorem rows007 : run test 28728 8 = true := by decide +kernel
/-- Rows 28736 to 28743. -/
theorem rows008 : run test 28736 8 = true := by decide +kernel
/-- Rows 28744 to 28751. -/
theorem rows009 : run test 28744 8 = true := by decide +kernel
/-- Rows 28752 to 28759. -/
theorem rows010 : run test 28752 8 = true := by decide +kernel
/-- Rows 28760 to 28767. -/
theorem rows011 : run test 28760 8 = true := by decide +kernel
/-- Rows 28768 to 28775. -/
theorem rows012 : run test 28768 8 = true := by decide +kernel
/-- Rows 28776 to 28783. -/
theorem rows013 : run test 28776 8 = true := by decide +kernel
/-- Rows 28784 to 28791. -/
theorem rows014 : run test 28784 8 = true := by decide +kernel
/-- Rows 28792 to 28799. -/
theorem rows015 : run test 28792 8 = true := by decide +kernel
/-- Rows 28800 to 28807. -/
theorem rows016 : run test 28800 8 = true := by decide +kernel
/-- Rows 28808 to 28815. -/
theorem rows017 : run test 28808 8 = true := by decide +kernel
/-- Rows 28816 to 28823. -/
theorem rows018 : run test 28816 8 = true := by decide +kernel
/-- Rows 28824 to 28831. -/
theorem rows019 : run test 28824 8 = true := by decide +kernel
/-- Rows 28832 to 28839. -/
theorem rows020 : run test 28832 8 = true := by decide +kernel
/-- Rows 28840 to 28847. -/
theorem rows021 : run test 28840 8 = true := by decide +kernel
/-- Rows 28848 to 28855. -/
theorem rows022 : run test 28848 8 = true := by decide +kernel
/-- Rows 28856 to 28863. -/
theorem rows023 : run test 28856 8 = true := by decide +kernel
/-- Rows 28864 to 28871. -/
theorem rows024 : run test 28864 8 = true := by decide +kernel
/-- Rows 28872 to 28879. -/
theorem rows025 : run test 28872 8 = true := by decide +kernel
/-- Rows 28880 to 28887. -/
theorem rows026 : run test 28880 8 = true := by decide +kernel
/-- Rows 28888 to 28895. -/
theorem rows027 : run test 28888 8 = true := by decide +kernel
/-- Rows 28896 to 28903. -/
theorem rows028 : run test 28896 8 = true := by decide +kernel
/-- Rows 28904 to 28911. -/
theorem rows029 : run test 28904 8 = true := by decide +kernel
/-- Rows 28912 to 28919. -/
theorem rows030 : run test 28912 8 = true := by decide +kernel
/-- Rows 28920 to 28927. -/
theorem rows031 : run test 28920 8 = true := by decide +kernel
/-- Rows 28928 to 28935. -/
theorem rows032 : run test 28928 8 = true := by decide +kernel
/-- Rows 28936 to 28943. -/
theorem rows033 : run test 28936 8 = true := by decide +kernel
/-- Rows 28944 to 28951. -/
theorem rows034 : run test 28944 8 = true := by decide +kernel
/-- Rows 28952 to 28959. -/
theorem rows035 : run test 28952 8 = true := by decide +kernel
/-- Rows 28960 to 28967. -/
theorem rows036 : run test 28960 8 = true := by decide +kernel
/-- Rows 28968 to 28975. -/
theorem rows037 : run test 28968 8 = true := by decide +kernel
/-- Rows 28976 to 28983. -/
theorem rows038 : run test 28976 8 = true := by decide +kernel
/-- Rows 28984 to 28991. -/
theorem rows039 : run test 28984 8 = true := by decide +kernel
/-- Rows 28992 to 28999. -/
theorem rows040 : run test 28992 8 = true := by decide +kernel
/-- Rows 29000 to 29007. -/
theorem rows041 : run test 29000 8 = true := by decide +kernel
/-- Rows 29008 to 29015. -/
theorem rows042 : run test 29008 8 = true := by decide +kernel
/-- Rows 29016 to 29023. -/
theorem rows043 : run test 29016 8 = true := by decide +kernel
/-- Rows 29024 to 29031. -/
theorem rows044 : run test 29024 8 = true := by decide +kernel
/-- Rows 29032 to 29039. -/
theorem rows045 : run test 29032 8 = true := by decide +kernel
/-- Rows 29040 to 29047. -/
theorem rows046 : run test 29040 8 = true := by decide +kernel
/-- Rows 29048 to 29055. -/
theorem rows047 : run test 29048 8 = true := by decide +kernel
/-- Rows 29056 to 29063. -/
theorem rows048 : run test 29056 8 = true := by decide +kernel
/-- Rows 29064 to 29071. -/
theorem rows049 : run test 29064 8 = true := by decide +kernel
/-- Rows 29072 to 29079. -/
theorem rows050 : run test 29072 8 = true := by decide +kernel
/-- Rows 29080 to 29087. -/
theorem rows051 : run test 29080 8 = true := by decide +kernel
/-- Rows 29088 to 29095. -/
theorem rows052 : run test 29088 8 = true := by decide +kernel
/-- Rows 29096 to 29103. -/
theorem rows053 : run test 29096 8 = true := by decide +kernel
/-- Rows 29104 to 29111. -/
theorem rows054 : run test 29104 8 = true := by decide +kernel
/-- Rows 29112 to 29119. -/
theorem rows055 : run test 29112 8 = true := by decide +kernel
/-- Rows 29120 to 29127. -/
theorem rows056 : run test 29120 8 = true := by decide +kernel
/-- Rows 29128 to 29135. -/
theorem rows057 : run test 29128 8 = true := by decide +kernel
/-- Rows 29136 to 29143. -/
theorem rows058 : run test 29136 8 = true := by decide +kernel
/-- Rows 29144 to 29151. -/
theorem rows059 : run test 29144 8 = true := by decide +kernel
/-- Rows 29152 to 29159. -/
theorem rows060 : run test 29152 8 = true := by decide +kernel
/-- Rows 29160 to 29167. -/
theorem rows061 : run test 29160 8 = true := by decide +kernel
/-- Rows 29168 to 29175. -/
theorem rows062 : run test 29168 8 = true := by decide +kernel
/-- Rows 29176 to 29183. -/
theorem rows063 : run test 29176 8 = true := by decide +kernel
/-- Rows 29184 to 29191. -/
theorem rows064 : run test 29184 8 = true := by decide +kernel
/-- Rows 29192 to 29199. -/
theorem rows065 : run test 29192 8 = true := by decide +kernel
/-- Rows 29200 to 29207. -/
theorem rows066 : run test 29200 8 = true := by decide +kernel
/-- Rows 29208 to 29215. -/
theorem rows067 : run test 29208 8 = true := by decide +kernel
/-- Rows 29216 to 29223. -/
theorem rows068 : run test 29216 8 = true := by decide +kernel
/-- Rows 29224 to 29231. -/
theorem rows069 : run test 29224 8 = true := by decide +kernel
/-- Rows 29232 to 29239. -/
theorem rows070 : run test 29232 8 = true := by decide +kernel
/-- Rows 29240 to 29247. -/
theorem rows071 : run test 29240 8 = true := by decide +kernel
/-- Rows 29248 to 29255. -/
theorem rows072 : run test 29248 8 = true := by decide +kernel
/-- Rows 29256 to 29263. -/
theorem rows073 : run test 29256 8 = true := by decide +kernel
/-- Rows 29264 to 29271. -/
theorem rows074 : run test 29264 8 = true := by decide +kernel
/-- Rows 29272 to 29279. -/
theorem rows075 : run test 29272 8 = true := by decide +kernel
/-- Rows 29280 to 29287. -/
theorem rows076 : run test 29280 8 = true := by decide +kernel
/-- Rows 29288 to 29295. -/
theorem rows077 : run test 29288 8 = true := by decide +kernel
/-- Rows 29296 to 29303. -/
theorem rows078 : run test 29296 8 = true := by decide +kernel
/-- Rows 29304 to 29311. -/
theorem rows079 : run test 29304 8 = true := by decide +kernel
/-- Rows 29312 to 29319. -/
theorem rows080 : run test 29312 8 = true := by decide +kernel
/-- Rows 29320 to 29327. -/
theorem rows081 : run test 29320 8 = true := by decide +kernel
/-- Rows 29328 to 29335. -/
theorem rows082 : run test 29328 8 = true := by decide +kernel
/-- Rows 29336 to 29343. -/
theorem rows083 : run test 29336 8 = true := by decide +kernel
/-- Rows 29344 to 29351. -/
theorem rows084 : run test 29344 8 = true := by decide +kernel
/-- Rows 29352 to 29359. -/
theorem rows085 : run test 29352 8 = true := by decide +kernel
/-- Rows 29360 to 29367. -/
theorem rows086 : run test 29360 8 = true := by decide +kernel
/-- Rows 29368 to 29375. -/
theorem rows087 : run test 29368 8 = true := by decide +kernel
/-- Rows 29376 to 29383. -/
theorem rows088 : run test 29376 8 = true := by decide +kernel
/-- Rows 29384 to 29391. -/
theorem rows089 : run test 29384 8 = true := by decide +kernel
/-- Rows 29392 to 29399. -/
theorem rows090 : run test 29392 8 = true := by decide +kernel
/-- Rows 29400 to 29407. -/
theorem rows091 : run test 29400 8 = true := by decide +kernel
/-- Rows 29408 to 29415. -/
theorem rows092 : run test 29408 8 = true := by decide +kernel
/-- Rows 29416 to 29423. -/
theorem rows093 : run test 29416 8 = true := by decide +kernel
/-- Rows 29424 to 29431. -/
theorem rows094 : run test 29424 8 = true := by decide +kernel
/-- Rows 29432 to 29439. -/
theorem rows095 : run test 29432 8 = true := by decide +kernel
/-- Rows 29440 to 29447. -/
theorem rows096 : run test 29440 8 = true := by decide +kernel
/-- Rows 29448 to 29455. -/
theorem rows097 : run test 29448 8 = true := by decide +kernel
/-- Rows 29456 to 29463. -/
theorem rows098 : run test 29456 8 = true := by decide +kernel
/-- Rows 29464 to 29471. -/
theorem rows099 : run test 29464 8 = true := by decide +kernel
/-- Rows 29472 to 29479. -/
theorem rows100 : run test 29472 8 = true := by decide +kernel
/-- Rows 29480 to 29487. -/
theorem rows101 : run test 29480 8 = true := by decide +kernel
/-- Rows 29488 to 29495. -/
theorem rows102 : run test 29488 8 = true := by decide +kernel
/-- Rows 29496 to 29503. -/
theorem rows103 : run test 29496 8 = true := by decide +kernel
/-- Rows 29504 to 29511. -/
theorem rows104 : run test 29504 8 = true := by decide +kernel
/-- Rows 29512 to 29519. -/
theorem rows105 : run test 29512 8 = true := by decide +kernel
/-- Rows 29520 to 29527. -/
theorem rows106 : run test 29520 8 = true := by decide +kernel
/-- Rows 29528 to 29535. -/
theorem rows107 : run test 29528 8 = true := by decide +kernel
/-- Rows 29536 to 29543. -/
theorem rows108 : run test 29536 8 = true := by decide +kernel
/-- Rows 29544 to 29551. -/
theorem rows109 : run test 29544 8 = true := by decide +kernel
/-- Rows 29552 to 29559. -/
theorem rows110 : run test 29552 8 = true := by decide +kernel
/-- Rows 29560 to 29567. -/
theorem rows111 : run test 29560 8 = true := by decide +kernel
/-- Rows 29568 to 29575. -/
theorem rows112 : run test 29568 8 = true := by decide +kernel
/-- Rows 29576 to 29583. -/
theorem rows113 : run test 29576 8 = true := by decide +kernel
/-- Rows 29584 to 29591. -/
theorem rows114 : run test 29584 8 = true := by decide +kernel
/-- Rows 29592 to 29599. -/
theorem rows115 : run test 29592 8 = true := by decide +kernel
/-- Rows 29600 to 29607. -/
theorem rows116 : run test 29600 8 = true := by decide +kernel
/-- Rows 29608 to 29615. -/
theorem rows117 : run test 29608 8 = true := by decide +kernel
/-- Rows 29616 to 29623. -/
theorem rows118 : run test 29616 8 = true := by decide +kernel
/-- Rows 29624 to 29631. -/
theorem rows119 : run test 29624 8 = true := by decide +kernel
/-- Rows 29632 to 29639. -/
theorem rows120 : run test 29632 8 = true := by decide +kernel
/-- Rows 29640 to 29647. -/
theorem rows121 : run test 29640 8 = true := by decide +kernel
/-- Rows 29648 to 29655. -/
theorem rows122 : run test 29648 8 = true := by decide +kernel
/-- Rows 29656 to 29663. -/
theorem rows123 : run test 29656 8 = true := by decide +kernel
/-- Rows 29664 to 29671. -/
theorem rows124 : run test 29664 8 = true := by decide +kernel
/-- Rows 29672 to 29679. -/
theorem rows125 : run test 29672 8 = true := by decide +kernel
/-- Rows 29680 to 29687. -/
theorem rows126 : run test 29680 8 = true := by decide +kernel
/-- Rows 29688 to 29695. -/
theorem rows127 : run test 29688 8 = true := by decide +kernel

/-- Rows 28672 to 28799 pass. -/
theorem upto0016 : Upto test 28672 128 :=
  Upto.nil (p := test) (a := 28672) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 28672 to 28927 pass. -/
theorem upto0032 : Upto test 28672 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 28672 to 29055 pass. -/
theorem upto0048 : Upto test 28672 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 28672 to 29183 pass. -/
theorem upto0064 : Upto test 28672 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 28672 to 29311 pass. -/
theorem upto0080 : Upto test 28672 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 28672 to 29439 pass. -/
theorem upto0096 : Upto test 28672 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 28672 to 29567 pass. -/
theorem upto0112 : Upto test 28672 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 28672 to 29695 pass. -/
theorem rows : Upto test 28672 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part028
