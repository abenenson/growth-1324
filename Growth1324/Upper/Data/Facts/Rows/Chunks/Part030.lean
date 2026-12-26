import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part001
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part012
import Growth1324.Upper.Data.Rows.Outputs.Part013
import Growth1324.Upper.Data.Rows.Outputs.Part014
import Growth1324.Upper.Data.Rows.Outputs.Part017
import Growth1324.Upper.Data.Rows.Outputs.Part018
import Growth1324.Upper.Data.Rows.Outputs.Part031

/-! Rows 30720 to 31743 of the row test, window 30 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part030` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part030
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[31,32,33,34,41,42,43,44,45,119,120,121,122,123],[30],[3,4,5,14,15],
    [1000,1001,1002,1003,1004,1005,1006,1007,1008,1009,1010,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,
    1022,1023,1024,1025,1026,1027,1028,1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1039,1040,1041,1042,1043,
    1044,1045,1046,1047,1048,1049,1050,1051,1052,1053,1054,1055,1056,1057,1058,1059,1060,1061,1062,1063,1064,1065,
    1066,1067,1068,1069,1070,1071,1072,1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,1085,1086,1087,
    1088,1089,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1337,1338,1339,1340,1341,1342,1343,1344,1345,1346,
    1347,1348,1349,1350,1351,1356,1357,1358,1359,1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371,1372,
    1373,1374,1375,1376,1377,1378,1379,1409,1410,1411,1412,1413,1414,1416,1417,1418,1419,1420,1421,1422,1423,1424,
    1425,1426,1427,1428,1429,1431,1432,1433,1434,1435,1436,1437,1438,1439,1440,1441,1442,1443,1445,1446,1447,1448,
    1449,1450,1451,1452,1453,1454,1455,1456,1457,1458,1459,1460,1461,1462,1463,1464,1465,1466,2429,2430,2431,2432,
    2433,2434,2435,2436,2437,2438,2439,2440,2441,2442,2443,2444,2445],[5,15],[187,188,189],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 43 (.fork 34 (.fork 32 (.fork 31 (.one 31 Edges.chunk00031) (.one 32
    Edges.chunk00032)) (.fork 33 (.one 33 Edges.chunk00033) (.one 34 Edges.chunk00034))) (.fork 42 (.fork 41 (.one 41
    Edges.chunk00041) (.one 42 Edges.chunk00042)) (.one 43 Edges.chunk00043))) (.fork 120 (.fork 45 (.fork 44
    (.one 44 Edges.chunk00044) (.one 45 Edges.chunk00045)) (.fork 119 (.one 119 Edges.chunk00119) (.one 120
    Edges.chunk00120))) (.fork 122 (.fork 121 (.one 121 Edges.chunk00121) (.one 122 Edges.chunk00122)) (.one 123
    Edges.chunk00123))))
  gauge := ChunkTree.get (.one 30 Gauges.chunk00030)
  start := ChunkTree.get (.fork 5 (.fork 4 (.fork 3 (.one 3 OutputStarts.chunk00003) (.one 4
    OutputStarts.chunk00004)) (.one 5 OutputStarts.chunk00005)) (.fork 14 (.one 14 OutputStarts.chunk00014) (.one 15
    OutputStarts.chunk00015)))
  out := ChunkTree.get (.fork 1342 (.fork 1052 (.fork 1026 (.fork 1013 (.fork 1006 (.fork 1003 (.fork 1001
    (.fork 1000 (.one 1000 Outputs.chunk01000) (.one 1001 Outputs.chunk01001)) (.fork 1002 (.one 1002
    Outputs.chunk01002) (.one 1003 Outputs.chunk01003))) (.fork 1005 (.fork 1004 (.one 1004 Outputs.chunk01004)
    (.one 1005 Outputs.chunk01005)) (.one 1006 Outputs.chunk01006))) (.fork 1010 (.fork 1008 (.fork 1007 (.one 1007
    Outputs.chunk01007) (.one 1008 Outputs.chunk01008)) (.fork 1009 (.one 1009 Outputs.chunk01009) (.one 1010
    Outputs.chunk01010))) (.fork 1012 (.fork 1011 (.one 1011 Outputs.chunk01011) (.one 1012 Outputs.chunk01012))
    (.one 1013 Outputs.chunk01013)))) (.fork 1020 (.fork 1017 (.fork 1015 (.fork 1014 (.one 1014 Outputs.chunk01014)
    (.one 1015 Outputs.chunk01015)) (.fork 1016 (.one 1016 Outputs.chunk01016) (.one 1017 Outputs.chunk01017)))
    (.fork 1019 (.fork 1018 (.one 1018 Outputs.chunk01018) (.one 1019 Outputs.chunk01019)) (.one 1020
    Outputs.chunk01020))) (.fork 1023 (.fork 1022 (.fork 1021 (.one 1021 Outputs.chunk01021) (.one 1022
    Outputs.chunk01022)) (.one 1023 Outputs.chunk01023)) (.fork 1025 (.fork 1024 (.one 1024 Outputs.chunk01024)
    (.one 1025 Outputs.chunk01025)) (.one 1026 Outputs.chunk01026))))) (.fork 1039 (.fork 1033 (.fork 1030
    (.fork 1028 (.fork 1027 (.one 1027 Outputs.chunk01027) (.one 1028 Outputs.chunk01028)) (.fork 1029 (.one 1029
    Outputs.chunk01029) (.one 1030 Outputs.chunk01030))) (.fork 1032 (.fork 1031 (.one 1031 Outputs.chunk01031)
    (.one 1032 Outputs.chunk01032)) (.one 1033 Outputs.chunk01033))) (.fork 1036 (.fork 1035 (.fork 1034 (.one 1034
    Outputs.chunk01034) (.one 1035 Outputs.chunk01035)) (.one 1036 Outputs.chunk01036)) (.fork 1038 (.fork 1037
    (.one 1037 Outputs.chunk01037) (.one 1038 Outputs.chunk01038)) (.one 1039 Outputs.chunk01039)))) (.fork 1046
    (.fork 1043 (.fork 1041 (.fork 1040 (.one 1040 Outputs.chunk01040) (.one 1041 Outputs.chunk01041)) (.fork 1042
    (.one 1042 Outputs.chunk01042) (.one 1043 Outputs.chunk01043))) (.fork 1045 (.fork 1044 (.one 1044
    Outputs.chunk01044) (.one 1045 Outputs.chunk01045)) (.one 1046 Outputs.chunk01046))) (.fork 1049 (.fork 1048
    (.fork 1047 (.one 1047 Outputs.chunk01047) (.one 1048 Outputs.chunk01048)) (.one 1049 Outputs.chunk01049))
    (.fork 1051 (.fork 1050 (.one 1050 Outputs.chunk01050) (.one 1051 Outputs.chunk01051)) (.one 1052
    Outputs.chunk01052)))))) (.fork 1079 (.fork 1066 (.fork 1059 (.fork 1056 (.fork 1054 (.fork 1053 (.one 1053
    Outputs.chunk01053) (.one 1054 Outputs.chunk01054)) (.fork 1055 (.one 1055 Outputs.chunk01055) (.one 1056
    Outputs.chunk01056))) (.fork 1058 (.fork 1057 (.one 1057 Outputs.chunk01057) (.one 1058 Outputs.chunk01058))
    (.one 1059 Outputs.chunk01059))) (.fork 1063 (.fork 1061 (.fork 1060 (.one 1060 Outputs.chunk01060) (.one 1061
    Outputs.chunk01061)) (.fork 1062 (.one 1062 Outputs.chunk01062) (.one 1063 Outputs.chunk01063))) (.fork 1065
    (.fork 1064 (.one 1064 Outputs.chunk01064) (.one 1065 Outputs.chunk01065)) (.one 1066 Outputs.chunk01066))))
    (.fork 1073 (.fork 1070 (.fork 1068 (.fork 1067 (.one 1067 Outputs.chunk01067) (.one 1068 Outputs.chunk01068))
    (.fork 1069 (.one 1069 Outputs.chunk01069) (.one 1070 Outputs.chunk01070))) (.fork 1072 (.fork 1071 (.one 1071
    Outputs.chunk01071) (.one 1072 Outputs.chunk01072)) (.one 1073 Outputs.chunk01073))) (.fork 1076 (.fork 1075
    (.fork 1074 (.one 1074 Outputs.chunk01074) (.one 1075 Outputs.chunk01075)) (.one 1076 Outputs.chunk01076))
    (.fork 1078 (.fork 1077 (.one 1077 Outputs.chunk01077) (.one 1078 Outputs.chunk01078)) (.one 1079
    Outputs.chunk01079))))) (.fork 1092 (.fork 1086 (.fork 1083 (.fork 1081 (.fork 1080 (.one 1080
    Outputs.chunk01080) (.one 1081 Outputs.chunk01081)) (.fork 1082 (.one 1082 Outputs.chunk01082) (.one 1083
    Outputs.chunk01083))) (.fork 1085 (.fork 1084 (.one 1084 Outputs.chunk01084) (.one 1085 Outputs.chunk01085))
    (.one 1086 Outputs.chunk01086))) (.fork 1089 (.fork 1088 (.fork 1087 (.one 1087 Outputs.chunk01087) (.one 1088
    Outputs.chunk01088)) (.one 1089 Outputs.chunk01089)) (.fork 1091 (.fork 1090 (.one 1090 Outputs.chunk01090)
    (.one 1091 Outputs.chunk01091)) (.one 1092 Outputs.chunk01092)))) (.fork 1099 (.fork 1096 (.fork 1094 (.fork 1093
    (.one 1093 Outputs.chunk01093) (.one 1094 Outputs.chunk01094)) (.fork 1095 (.one 1095 Outputs.chunk01095)
    (.one 1096 Outputs.chunk01096))) (.fork 1098 (.fork 1097 (.one 1097 Outputs.chunk01097) (.one 1098
    Outputs.chunk01098)) (.one 1099 Outputs.chunk01099))) (.fork 1339 (.fork 1338 (.fork 1337 (.one 1337
    Outputs.chunk01337) (.one 1338 Outputs.chunk01338)) (.one 1339 Outputs.chunk01339)) (.fork 1341 (.fork 1340
    (.one 1340 Outputs.chunk01340) (.one 1341 Outputs.chunk01341)) (.one 1342 Outputs.chunk01342))))))) (.fork 1429
    (.fork 1373 (.fork 1360 (.fork 1349 (.fork 1346 (.fork 1344 (.fork 1343 (.one 1343 Outputs.chunk01343) (.one 1344
    Outputs.chunk01344)) (.fork 1345 (.one 1345 Outputs.chunk01345) (.one 1346 Outputs.chunk01346))) (.fork 1348
    (.fork 1347 (.one 1347 Outputs.chunk01347) (.one 1348 Outputs.chunk01348)) (.one 1349 Outputs.chunk01349)))
    (.fork 1357 (.fork 1351 (.fork 1350 (.one 1350 Outputs.chunk01350) (.one 1351 Outputs.chunk01351)) (.fork 1356
    (.one 1356 Outputs.chunk01356) (.one 1357 Outputs.chunk01357))) (.fork 1359 (.fork 1358 (.one 1358
    Outputs.chunk01358) (.one 1359 Outputs.chunk01359)) (.one 1360 Outputs.chunk01360)))) (.fork 1367 (.fork 1364
    (.fork 1362 (.fork 1361 (.one 1361 Outputs.chunk01361) (.one 1362 Outputs.chunk01362)) (.fork 1363 (.one 1363
    Outputs.chunk01363) (.one 1364 Outputs.chunk01364))) (.fork 1366 (.fork 1365 (.one 1365 Outputs.chunk01365)
    (.one 1366 Outputs.chunk01366)) (.one 1367 Outputs.chunk01367))) (.fork 1370 (.fork 1369 (.fork 1368 (.one 1368
    Outputs.chunk01368) (.one 1369 Outputs.chunk01369)) (.one 1370 Outputs.chunk01370)) (.fork 1372 (.fork 1371
    (.one 1371 Outputs.chunk01371) (.one 1372 Outputs.chunk01372)) (.one 1373 Outputs.chunk01373))))) (.fork 1416
    (.fork 1409 (.fork 1377 (.fork 1375 (.fork 1374 (.one 1374 Outputs.chunk01374) (.one 1375 Outputs.chunk01375))
    (.fork 1376 (.one 1376 Outputs.chunk01376) (.one 1377 Outputs.chunk01377))) (.fork 1379 (.fork 1378 (.one 1378
    Outputs.chunk01378) (.one 1379 Outputs.chunk01379)) (.one 1409 Outputs.chunk01409))) (.fork 1412 (.fork 1411
    (.fork 1410 (.one 1410 Outputs.chunk01410) (.one 1411 Outputs.chunk01411)) (.one 1412 Outputs.chunk01412))
    (.fork 1414 (.fork 1413 (.one 1413 Outputs.chunk01413) (.one 1414 Outputs.chunk01414)) (.one 1416
    Outputs.chunk01416)))) (.fork 1423 (.fork 1420 (.fork 1418 (.fork 1417 (.one 1417 Outputs.chunk01417) (.one 1418
    Outputs.chunk01418)) (.fork 1419 (.one 1419 Outputs.chunk01419) (.one 1420 Outputs.chunk01420))) (.fork 1422
    (.fork 1421 (.one 1421 Outputs.chunk01421) (.one 1422 Outputs.chunk01422)) (.one 1423 Outputs.chunk01423)))
    (.fork 1426 (.fork 1425 (.fork 1424 (.one 1424 Outputs.chunk01424) (.one 1425 Outputs.chunk01425)) (.one 1426
    Outputs.chunk01426)) (.fork 1428 (.fork 1427 (.one 1427 Outputs.chunk01427) (.one 1428 Outputs.chunk01428))
    (.one 1429 Outputs.chunk01429)))))) (.fork 1457 (.fork 1443 (.fork 1437 (.fork 1434 (.fork 1432 (.fork 1431
    (.one 1431 Outputs.chunk01431) (.one 1432 Outputs.chunk01432)) (.fork 1433 (.one 1433 Outputs.chunk01433)
    (.one 1434 Outputs.chunk01434))) (.fork 1436 (.fork 1435 (.one 1435 Outputs.chunk01435) (.one 1436
    Outputs.chunk01436)) (.one 1437 Outputs.chunk01437))) (.fork 1440 (.fork 1439 (.fork 1438 (.one 1438
    Outputs.chunk01438) (.one 1439 Outputs.chunk01439)) (.one 1440 Outputs.chunk01440)) (.fork 1442 (.fork 1441
    (.one 1441 Outputs.chunk01441) (.one 1442 Outputs.chunk01442)) (.one 1443 Outputs.chunk01443)))) (.fork 1451
    (.fork 1448 (.fork 1446 (.fork 1445 (.one 1445 Outputs.chunk01445) (.one 1446 Outputs.chunk01446)) (.fork 1447
    (.one 1447 Outputs.chunk01447) (.one 1448 Outputs.chunk01448))) (.fork 1450 (.fork 1449 (.one 1449
    Outputs.chunk01449) (.one 1450 Outputs.chunk01450)) (.one 1451 Outputs.chunk01451))) (.fork 1454 (.fork 1453
    (.fork 1452 (.one 1452 Outputs.chunk01452) (.one 1453 Outputs.chunk01453)) (.one 1454 Outputs.chunk01454))
    (.fork 1456 (.fork 1455 (.one 1455 Outputs.chunk01455) (.one 1456 Outputs.chunk01456)) (.one 1457
    Outputs.chunk01457))))) (.fork 2432 (.fork 1464 (.fork 1461 (.fork 1459 (.fork 1458 (.one 1458
    Outputs.chunk01458) (.one 1459 Outputs.chunk01459)) (.fork 1460 (.one 1460 Outputs.chunk01460) (.one 1461
    Outputs.chunk01461))) (.fork 1463 (.fork 1462 (.one 1462 Outputs.chunk01462) (.one 1463 Outputs.chunk01463))
    (.one 1464 Outputs.chunk01464))) (.fork 2429 (.fork 1466 (.fork 1465 (.one 1465 Outputs.chunk01465) (.one 1466
    Outputs.chunk01466)) (.one 2429 Outputs.chunk02429)) (.fork 2431 (.fork 2430 (.one 2430 Outputs.chunk02430)
    (.one 2431 Outputs.chunk02431)) (.one 2432 Outputs.chunk02432)))) (.fork 2439 (.fork 2436 (.fork 2434 (.fork 2433
    (.one 2433 Outputs.chunk02433) (.one 2434 Outputs.chunk02434)) (.fork 2435 (.one 2435 Outputs.chunk02435)
    (.one 2436 Outputs.chunk02436))) (.fork 2438 (.fork 2437 (.one 2437 Outputs.chunk02437) (.one 2438
    Outputs.chunk02438)) (.one 2439 Outputs.chunk02439))) (.fork 2442 (.fork 2441 (.fork 2440 (.one 2440
    Outputs.chunk02440) (.one 2441 Outputs.chunk02441)) (.one 2442 Outputs.chunk02442)) (.fork 2444 (.fork 2443
    (.one 2443 Outputs.chunk02443) (.one 2444 Outputs.chunk02444)) (.one 2445 Outputs.chunk02445))))))))
  cstart := ChunkTree.get (.fork 5 (.one 5 CopyStarts.chunk00005) (.one 15 CopyStarts.chunk00015))
  copy := ChunkTree.get (.fork 188 (.fork 187 (.one 187 Copies.chunk00187) (.one 188 Copies.chunk00188)) (.one 189
    Copies.chunk00189))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 30720 to 30727. -/
theorem rows000 : run test 30720 8 = true := by decide +kernel
/-- Rows 30728 to 30735. -/
theorem rows001 : run test 30728 8 = true := by decide +kernel
/-- Rows 30736 to 30743. -/
theorem rows002 : run test 30736 8 = true := by decide +kernel
/-- Rows 30744 to 30751. -/
theorem rows003 : run test 30744 8 = true := by decide +kernel
/-- Rows 30752 to 30759. -/
theorem rows004 : run test 30752 8 = true := by decide +kernel
/-- Rows 30760 to 30767. -/
theorem rows005 : run test 30760 8 = true := by decide +kernel
/-- Rows 30768 to 30775. -/
theorem rows006 : run test 30768 8 = true := by decide +kernel
/-- Rows 30776 to 30783. -/
theorem rows007 : run test 30776 8 = true := by decide +kernel
/-- Rows 30784 to 30791. -/
theorem rows008 : run test 30784 8 = true := by decide +kernel
/-- Rows 30792 to 30799. -/
theorem rows009 : run test 30792 8 = true := by decide +kernel
/-- Rows 30800 to 30807. -/
theorem rows010 : run test 30800 8 = true := by decide +kernel
/-- Rows 30808 to 30815. -/
theorem rows011 : run test 30808 8 = true := by decide +kernel
/-- Rows 30816 to 30823. -/
theorem rows012 : run test 30816 8 = true := by decide +kernel
/-- Rows 30824 to 30831. -/
theorem rows013 : run test 30824 8 = true := by decide +kernel
/-- Rows 30832 to 30839. -/
theorem rows014 : run test 30832 8 = true := by decide +kernel
/-- Rows 30840 to 30847. -/
theorem rows015 : run test 30840 8 = true := by decide +kernel
/-- Rows 30848 to 30855. -/
theorem rows016 : run test 30848 8 = true := by decide +kernel
/-- Rows 30856 to 30863. -/
theorem rows017 : run test 30856 8 = true := by decide +kernel
/-- Rows 30864 to 30871. -/
theorem rows018 : run test 30864 8 = true := by decide +kernel
/-- Rows 30872 to 30879. -/
theorem rows019 : run test 30872 8 = true := by decide +kernel
/-- Rows 30880 to 30887. -/
theorem rows020 : run test 30880 8 = true := by decide +kernel
/-- Rows 30888 to 30895. -/
theorem rows021 : run test 30888 8 = true := by decide +kernel
/-- Rows 30896 to 30903. -/
theorem rows022 : run test 30896 8 = true := by decide +kernel
/-- Rows 30904 to 30911. -/
theorem rows023 : run test 30904 8 = true := by decide +kernel
/-- Rows 30912 to 30919. -/
theorem rows024 : run test 30912 8 = true := by decide +kernel
/-- Rows 30920 to 30927. -/
theorem rows025 : run test 30920 8 = true := by decide +kernel
/-- Rows 30928 to 30935. -/
theorem rows026 : run test 30928 8 = true := by decide +kernel
/-- Rows 30936 to 30943. -/
theorem rows027 : run test 30936 8 = true := by decide +kernel
/-- Rows 30944 to 30951. -/
theorem rows028 : run test 30944 8 = true := by decide +kernel
/-- Rows 30952 to 30959. -/
theorem rows029 : run test 30952 8 = true := by decide +kernel
/-- Rows 30960 to 30967. -/
theorem rows030 : run test 30960 8 = true := by decide +kernel
/-- Rows 30968 to 30975. -/
theorem rows031 : run test 30968 8 = true := by decide +kernel
/-- Rows 30976 to 30983. -/
theorem rows032 : run test 30976 8 = true := by decide +kernel
/-- Rows 30984 to 30991. -/
theorem rows033 : run test 30984 8 = true := by decide +kernel
/-- Rows 30992 to 30999. -/
theorem rows034 : run test 30992 8 = true := by decide +kernel
/-- Rows 31000 to 31007. -/
theorem rows035 : run test 31000 8 = true := by decide +kernel
/-- Rows 31008 to 31015. -/
theorem rows036 : run test 31008 8 = true := by decide +kernel
/-- Rows 31016 to 31023. -/
theorem rows037 : run test 31016 8 = true := by decide +kernel
/-- Rows 31024 to 31031. -/
theorem rows038 : run test 31024 8 = true := by decide +kernel
/-- Rows 31032 to 31039. -/
theorem rows039 : run test 31032 8 = true := by decide +kernel
/-- Rows 31040 to 31047. -/
theorem rows040 : run test 31040 8 = true := by decide +kernel
/-- Rows 31048 to 31055. -/
theorem rows041 : run test 31048 8 = true := by decide +kernel
/-- Rows 31056 to 31063. -/
theorem rows042 : run test 31056 8 = true := by decide +kernel
/-- Rows 31064 to 31071. -/
theorem rows043 : run test 31064 8 = true := by decide +kernel
/-- Rows 31072 to 31079. -/
theorem rows044 : run test 31072 8 = true := by decide +kernel
/-- Rows 31080 to 31087. -/
theorem rows045 : run test 31080 8 = true := by decide +kernel
/-- Rows 31088 to 31095. -/
theorem rows046 : run test 31088 8 = true := by decide +kernel
/-- Rows 31096 to 31103. -/
theorem rows047 : run test 31096 8 = true := by decide +kernel
/-- Rows 31104 to 31111. -/
theorem rows048 : run test 31104 8 = true := by decide +kernel
/-- Rows 31112 to 31119. -/
theorem rows049 : run test 31112 8 = true := by decide +kernel
/-- Rows 31120 to 31127. -/
theorem rows050 : run test 31120 8 = true := by decide +kernel
/-- Rows 31128 to 31135. -/
theorem rows051 : run test 31128 8 = true := by decide +kernel
/-- Rows 31136 to 31143. -/
theorem rows052 : run test 31136 8 = true := by decide +kernel
/-- Rows 31144 to 31151. -/
theorem rows053 : run test 31144 8 = true := by decide +kernel
/-- Rows 31152 to 31159. -/
theorem rows054 : run test 31152 8 = true := by decide +kernel
/-- Rows 31160 to 31167. -/
theorem rows055 : run test 31160 8 = true := by decide +kernel
/-- Rows 31168 to 31175. -/
theorem rows056 : run test 31168 8 = true := by decide +kernel
/-- Rows 31176 to 31183. -/
theorem rows057 : run test 31176 8 = true := by decide +kernel
/-- Rows 31184 to 31191. -/
theorem rows058 : run test 31184 8 = true := by decide +kernel
/-- Rows 31192 to 31199. -/
theorem rows059 : run test 31192 8 = true := by decide +kernel
/-- Rows 31200 to 31207. -/
theorem rows060 : run test 31200 8 = true := by decide +kernel
/-- Rows 31208 to 31215. -/
theorem rows061 : run test 31208 8 = true := by decide +kernel
/-- Rows 31216 to 31223. -/
theorem rows062 : run test 31216 8 = true := by decide +kernel
/-- Rows 31224 to 31231. -/
theorem rows063 : run test 31224 8 = true := by decide +kernel
/-- Rows 31232 to 31239. -/
theorem rows064 : run test 31232 8 = true := by decide +kernel
/-- Rows 31240 to 31247. -/
theorem rows065 : run test 31240 8 = true := by decide +kernel
/-- Rows 31248 to 31255. -/
theorem rows066 : run test 31248 8 = true := by decide +kernel
/-- Rows 31256 to 31263. -/
theorem rows067 : run test 31256 8 = true := by decide +kernel
/-- Rows 31264 to 31271. -/
theorem rows068 : run test 31264 8 = true := by decide +kernel
/-- Rows 31272 to 31279. -/
theorem rows069 : run test 31272 8 = true := by decide +kernel
/-- Rows 31280 to 31287. -/
theorem rows070 : run test 31280 8 = true := by decide +kernel
/-- Rows 31288 to 31295. -/
theorem rows071 : run test 31288 8 = true := by decide +kernel
/-- Rows 31296 to 31303. -/
theorem rows072 : run test 31296 8 = true := by decide +kernel
/-- Rows 31304 to 31311. -/
theorem rows073 : run test 31304 8 = true := by decide +kernel
/-- Rows 31312 to 31319. -/
theorem rows074 : run test 31312 8 = true := by decide +kernel
/-- Rows 31320 to 31327. -/
theorem rows075 : run test 31320 8 = true := by decide +kernel
/-- Rows 31328 to 31335. -/
theorem rows076 : run test 31328 8 = true := by decide +kernel
/-- Rows 31336 to 31343. -/
theorem rows077 : run test 31336 8 = true := by decide +kernel
/-- Rows 31344 to 31351. -/
theorem rows078 : run test 31344 8 = true := by decide +kernel
/-- Rows 31352 to 31359. -/
theorem rows079 : run test 31352 8 = true := by decide +kernel
/-- Rows 31360 to 31367. -/
theorem rows080 : run test 31360 8 = true := by decide +kernel
/-- Rows 31368 to 31375. -/
theorem rows081 : run test 31368 8 = true := by decide +kernel
/-- Rows 31376 to 31383. -/
theorem rows082 : run test 31376 8 = true := by decide +kernel
/-- Rows 31384 to 31391. -/
theorem rows083 : run test 31384 8 = true := by decide +kernel
/-- Rows 31392 to 31399. -/
theorem rows084 : run test 31392 8 = true := by decide +kernel
/-- Rows 31400 to 31407. -/
theorem rows085 : run test 31400 8 = true := by decide +kernel
/-- Rows 31408 to 31415. -/
theorem rows086 : run test 31408 8 = true := by decide +kernel
/-- Rows 31416 to 31423. -/
theorem rows087 : run test 31416 8 = true := by decide +kernel
/-- Rows 31424 to 31431. -/
theorem rows088 : run test 31424 8 = true := by decide +kernel
/-- Rows 31432 to 31439. -/
theorem rows089 : run test 31432 8 = true := by decide +kernel
/-- Rows 31440 to 31447. -/
theorem rows090 : run test 31440 8 = true := by decide +kernel
/-- Rows 31448 to 31455. -/
theorem rows091 : run test 31448 8 = true := by decide +kernel
/-- Rows 31456 to 31463. -/
theorem rows092 : run test 31456 8 = true := by decide +kernel
/-- Rows 31464 to 31471. -/
theorem rows093 : run test 31464 8 = true := by decide +kernel
/-- Rows 31472 to 31479. -/
theorem rows094 : run test 31472 8 = true := by decide +kernel
/-- Rows 31480 to 31487. -/
theorem rows095 : run test 31480 8 = true := by decide +kernel
/-- Rows 31488 to 31495. -/
theorem rows096 : run test 31488 8 = true := by decide +kernel
/-- Rows 31496 to 31503. -/
theorem rows097 : run test 31496 8 = true := by decide +kernel
/-- Rows 31504 to 31511. -/
theorem rows098 : run test 31504 8 = true := by decide +kernel
/-- Rows 31512 to 31519. -/
theorem rows099 : run test 31512 8 = true := by decide +kernel
/-- Rows 31520 to 31527. -/
theorem rows100 : run test 31520 8 = true := by decide +kernel
/-- Rows 31528 to 31535. -/
theorem rows101 : run test 31528 8 = true := by decide +kernel
/-- Rows 31536 to 31543. -/
theorem rows102 : run test 31536 8 = true := by decide +kernel
/-- Rows 31544 to 31551. -/
theorem rows103 : run test 31544 8 = true := by decide +kernel
/-- Rows 31552 to 31559. -/
theorem rows104 : run test 31552 8 = true := by decide +kernel
/-- Rows 31560 to 31567. -/
theorem rows105 : run test 31560 8 = true := by decide +kernel
/-- Rows 31568 to 31575. -/
theorem rows106 : run test 31568 8 = true := by decide +kernel
/-- Rows 31576 to 31583. -/
theorem rows107 : run test 31576 8 = true := by decide +kernel
/-- Rows 31584 to 31591. -/
theorem rows108 : run test 31584 8 = true := by decide +kernel
/-- Rows 31592 to 31599. -/
theorem rows109 : run test 31592 8 = true := by decide +kernel
/-- Rows 31600 to 31607. -/
theorem rows110 : run test 31600 8 = true := by decide +kernel
/-- Rows 31608 to 31615. -/
theorem rows111 : run test 31608 8 = true := by decide +kernel
/-- Rows 31616 to 31623. -/
theorem rows112 : run test 31616 8 = true := by decide +kernel
/-- Rows 31624 to 31631. -/
theorem rows113 : run test 31624 8 = true := by decide +kernel
/-- Rows 31632 to 31639. -/
theorem rows114 : run test 31632 8 = true := by decide +kernel
/-- Rows 31640 to 31647. -/
theorem rows115 : run test 31640 8 = true := by decide +kernel
/-- Rows 31648 to 31655. -/
theorem rows116 : run test 31648 8 = true := by decide +kernel
/-- Rows 31656 to 31663. -/
theorem rows117 : run test 31656 8 = true := by decide +kernel
/-- Rows 31664 to 31671. -/
theorem rows118 : run test 31664 8 = true := by decide +kernel
/-- Rows 31672 to 31679. -/
theorem rows119 : run test 31672 8 = true := by decide +kernel
/-- Rows 31680 to 31687. -/
theorem rows120 : run test 31680 8 = true := by decide +kernel
/-- Rows 31688 to 31695. -/
theorem rows121 : run test 31688 8 = true := by decide +kernel
/-- Rows 31696 to 31703. -/
theorem rows122 : run test 31696 8 = true := by decide +kernel
/-- Rows 31704 to 31711. -/
theorem rows123 : run test 31704 8 = true := by decide +kernel
/-- Rows 31712 to 31719. -/
theorem rows124 : run test 31712 8 = true := by decide +kernel
/-- Rows 31720 to 31727. -/
theorem rows125 : run test 31720 8 = true := by decide +kernel
/-- Rows 31728 to 31735. -/
theorem rows126 : run test 31728 8 = true := by decide +kernel
/-- Rows 31736 to 31743. -/
theorem rows127 : run test 31736 8 = true := by decide +kernel

/-- Rows 30720 to 30847 pass. -/
theorem upto0016 : Upto test 30720 128 :=
  Upto.nil (p := test) (a := 30720) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 30720 to 30975 pass. -/
theorem upto0032 : Upto test 30720 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 30720 to 31103 pass. -/
theorem upto0048 : Upto test 30720 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 30720 to 31231 pass. -/
theorem upto0064 : Upto test 30720 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 30720 to 31359 pass. -/
theorem upto0080 : Upto test 30720 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 30720 to 31487 pass. -/
theorem upto0096 : Upto test 30720 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 30720 to 31615 pass. -/
theorem upto0112 : Upto test 30720 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 30720 to 31743 pass. -/
theorem rows : Upto test 30720 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part030
