import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Records.Part014
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Blocks.Part015
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part189
import Growth1324.Upper.Data.Rows.Outputs.Part190
import Growth1324.Upper.Data.Rows.Outputs.Part191
import Growth1324.Upper.Data.Rows.Outputs.Part192
import Growth1324.Upper.Data.Rows.Outputs.Part193
import Growth1324.Upper.Data.Rows.Outputs.Part200
import Growth1324.Upper.Data.Rows.Outputs.Part201
import Growth1324.Upper.Data.Rows.Outputs.Part202

/-! Rows 372736 to 373759 of the row test, window 364 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part364` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part364
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[1298,1299,1300,1301,1302,1303,1304,1305,1306,1307,1308,1309,1310,
    1311,1312,1313,1314,1315,1317,1318,1319,1320,1321,1322,1323,1324,1325,1326,1328,1329,1330,1331,1332,1333,1339,
    1340,1341,1342,1343,1344,1345,1346,1347,1348,1350,1351,1352,1353,1354,1435,1436,1437,1438,1439,1440,1441,1442,
    1443,1444,1455,1456,1457,1458,1459],[364],[162,163,164,165,166,167,168,169,179,180,181,182],[14751,14752,14753,
    14754,14755,14756,14757,14758,14759,14760,14761,14764,14766,14767,14768,14770,14771,14772,14774,14775,14776,14777,
    14778,14779,14780,14781,14783,14784,14785,14787,14789,14790,14791,14792,14796,14797,14798,14800,14802,14804,14806,
    14807,14808,14809,14810,14811,14812,14813,14815,14816,14817,14819,14822,14824,14828,14829,14830,14831,14832,14833,
    14834,14837,14838,14839,14841,14843,14844,14845,14846,14850,14852,14853,14854,14856,14857,14858,14859,14867,14868,
    14869,14870,14871,14872,14873,14874,14875,14876,14878,14880,14882,14884,14887,14888,14889,14890,14891,14893,14894,
    14895,14896,14900,14902,14904,14906,14908,14909,14910,14911,14912,14915,14917,14921,14922,14923,14924,14925,14926,
    14928,14930,14939,14940,14941,14943,14944,14945,14947,14948,14949,14950,14951,14954,14955,14956,14960,14961,14962,
    14963,14964,14967,14968,14969,14998,15000,15001,15002,15003,15004,15005,15006,15007,15009,15011,15012,15013,15015,
    15016,15017,15018,15022,15024,15026,15027,15028,15030,15031,15032,15033,15034,15035,15037,15039,15043,15044,15045,
    15046,15047,15048,15050,15052,15061,15063,15064,15065,15066,15067,15069,15070,15071,15072,15073,15074,15076,15078,
    15082,15083,15084,15085,15086,15087,15089,15091,15640,15641,15642,15643,15644,15645,15646,15647,15648,15649,15650,
    15651,15652,15653,15654,15655,15657,15658,15659,15660,15661,15662,15663,15664,15665,15666,15667,15668,15669,15670,
    15671,15675,15676,15677,15678,15679,15680,15681,15682,15683,15684,15685,15686,15687,15750,15751,15752,15753,15754,
    15755,15756,15757,15758,15759,15760,15761,15762,15763,15764,15765,15766],[162,163,164,165,166,167,168,169,182],
    [1043,1044,1045,1046,1047,1048,1049,1050,1051,1052,1053,1054,1055,1056,1057,1058,1059,1060,1061,1062,1063,1064,
    1065,1066,1067,1068,1069,1070,1071,1072,1073,1074,1075,1076,1077,1078],[0],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1331 (.fork 1313 (.fork 1305 (.fork 1301 (.fork 1299 (.fork 1298 (.one 1298
    Edges.chunk01298) (.one 1299 Edges.chunk01299)) (.fork 1300 (.one 1300 Edges.chunk01300) (.one 1301
    Edges.chunk01301))) (.fork 1303 (.fork 1302 (.one 1302 Edges.chunk01302) (.one 1303 Edges.chunk01303))
    (.fork 1304 (.one 1304 Edges.chunk01304) (.one 1305 Edges.chunk01305)))) (.fork 1309 (.fork 1307 (.fork 1306
    (.one 1306 Edges.chunk01306) (.one 1307 Edges.chunk01307)) (.fork 1308 (.one 1308 Edges.chunk01308) (.one 1309
    Edges.chunk01309))) (.fork 1311 (.fork 1310 (.one 1310 Edges.chunk01310) (.one 1311 Edges.chunk01311))
    (.fork 1312 (.one 1312 Edges.chunk01312) (.one 1313 Edges.chunk01313))))) (.fork 1322 (.fork 1318 (.fork 1315
    (.fork 1314 (.one 1314 Edges.chunk01314) (.one 1315 Edges.chunk01315)) (.fork 1317 (.one 1317 Edges.chunk01317)
    (.one 1318 Edges.chunk01318))) (.fork 1320 (.fork 1319 (.one 1319 Edges.chunk01319) (.one 1320 Edges.chunk01320))
    (.fork 1321 (.one 1321 Edges.chunk01321) (.one 1322 Edges.chunk01322)))) (.fork 1326 (.fork 1324 (.fork 1323
    (.one 1323 Edges.chunk01323) (.one 1324 Edges.chunk01324)) (.fork 1325 (.one 1325 Edges.chunk01325) (.one 1326
    Edges.chunk01326))) (.fork 1329 (.fork 1328 (.one 1328 Edges.chunk01328) (.one 1329 Edges.chunk01329))
    (.fork 1330 (.one 1330 Edges.chunk01330) (.one 1331 Edges.chunk01331)))))) (.fork 1353 (.fork 1344 (.fork 1340
    (.fork 1333 (.fork 1332 (.one 1332 Edges.chunk01332) (.one 1333 Edges.chunk01333)) (.fork 1339 (.one 1339
    Edges.chunk01339) (.one 1340 Edges.chunk01340))) (.fork 1342 (.fork 1341 (.one 1341 Edges.chunk01341) (.one 1342
    Edges.chunk01342)) (.fork 1343 (.one 1343 Edges.chunk01343) (.one 1344 Edges.chunk01344)))) (.fork 1348
    (.fork 1346 (.fork 1345 (.one 1345 Edges.chunk01345) (.one 1346 Edges.chunk01346)) (.fork 1347 (.one 1347
    Edges.chunk01347) (.one 1348 Edges.chunk01348))) (.fork 1351 (.fork 1350 (.one 1350 Edges.chunk01350) (.one 1351
    Edges.chunk01351)) (.fork 1352 (.one 1352 Edges.chunk01352) (.one 1353 Edges.chunk01353))))) (.fork 1441
    (.fork 1437 (.fork 1435 (.fork 1354 (.one 1354 Edges.chunk01354) (.one 1435 Edges.chunk01435)) (.fork 1436
    (.one 1436 Edges.chunk01436) (.one 1437 Edges.chunk01437))) (.fork 1439 (.fork 1438 (.one 1438 Edges.chunk01438)
    (.one 1439 Edges.chunk01439)) (.fork 1440 (.one 1440 Edges.chunk01440) (.one 1441 Edges.chunk01441))))
    (.fork 1455 (.fork 1443 (.fork 1442 (.one 1442 Edges.chunk01442) (.one 1443 Edges.chunk01443)) (.fork 1444
    (.one 1444 Edges.chunk01444) (.one 1455 Edges.chunk01455))) (.fork 1457 (.fork 1456 (.one 1456 Edges.chunk01456)
    (.one 1457 Edges.chunk01457)) (.fork 1458 (.one 1458 Edges.chunk01458) (.one 1459 Edges.chunk01459)))))))
  gauge := ChunkTree.get (.one 364 Gauges.chunk00364)
  start := ChunkTree.get (.fork 167 (.fork 164 (.fork 163 (.fork 162 (.one 162 OutputStarts.chunk00162) (.one 163
    OutputStarts.chunk00163)) (.one 164 OutputStarts.chunk00164)) (.fork 166 (.fork 165 (.one 165
    OutputStarts.chunk00165) (.one 166 OutputStarts.chunk00166)) (.one 167 OutputStarts.chunk00167))) (.fork 179
    (.fork 169 (.fork 168 (.one 168 OutputStarts.chunk00168) (.one 169 OutputStarts.chunk00169)) (.one 179
    OutputStarts.chunk00179)) (.fork 181 (.fork 180 (.one 180 OutputStarts.chunk00180) (.one 181
    OutputStarts.chunk00181)) (.one 182 OutputStarts.chunk00182))))
  out := ChunkTree.get (.fork 14954 (.fork 14843 (.fork 14791 (.fork 14771 (.fork 14759 (.fork 14755 (.fork 14753
    (.fork 14752 (.fork 14751 (.one 14751 Outputs.chunk14751) (.one 14752 Outputs.chunk14752)) (.one 14753
    Outputs.chunk14753)) (.fork 14754 (.one 14754 Outputs.chunk14754) (.one 14755 Outputs.chunk14755))) (.fork 14757
    (.fork 14756 (.one 14756 Outputs.chunk14756) (.one 14757 Outputs.chunk14757)) (.fork 14758 (.one 14758
    Outputs.chunk14758) (.one 14759 Outputs.chunk14759)))) (.fork 14766 (.fork 14761 (.fork 14760 (.one 14760
    Outputs.chunk14760) (.one 14761 Outputs.chunk14761)) (.fork 14764 (.one 14764 Outputs.chunk14764) (.one 14766
    Outputs.chunk14766))) (.fork 14768 (.fork 14767 (.one 14767 Outputs.chunk14767) (.one 14768 Outputs.chunk14768))
    (.fork 14770 (.one 14770 Outputs.chunk14770) (.one 14771 Outputs.chunk14771))))) (.fork 14780 (.fork 14776
    (.fork 14774 (.fork 14772 (.one 14772 Outputs.chunk14772) (.one 14774 Outputs.chunk14774)) (.fork 14775
    (.one 14775 Outputs.chunk14775) (.one 14776 Outputs.chunk14776))) (.fork 14778 (.fork 14777 (.one 14777
    Outputs.chunk14777) (.one 14778 Outputs.chunk14778)) (.fork 14779 (.one 14779 Outputs.chunk14779) (.one 14780
    Outputs.chunk14780)))) (.fork 14785 (.fork 14783 (.fork 14781 (.one 14781 Outputs.chunk14781) (.one 14783
    Outputs.chunk14783)) (.fork 14784 (.one 14784 Outputs.chunk14784) (.one 14785 Outputs.chunk14785))) (.fork 14789
    (.fork 14787 (.one 14787 Outputs.chunk14787) (.one 14789 Outputs.chunk14789)) (.fork 14790 (.one 14790
    Outputs.chunk14790) (.one 14791 Outputs.chunk14791)))))) (.fork 14816 (.fork 14807 (.fork 14800 (.fork 14797
    (.fork 14796 (.fork 14792 (.one 14792 Outputs.chunk14792) (.one 14796 Outputs.chunk14796)) (.one 14797
    Outputs.chunk14797)) (.fork 14798 (.one 14798 Outputs.chunk14798) (.one 14800 Outputs.chunk14800))) (.fork 14804
    (.fork 14802 (.one 14802 Outputs.chunk14802) (.one 14804 Outputs.chunk14804)) (.fork 14806 (.one 14806
    Outputs.chunk14806) (.one 14807 Outputs.chunk14807)))) (.fork 14811 (.fork 14809 (.fork 14808 (.one 14808
    Outputs.chunk14808) (.one 14809 Outputs.chunk14809)) (.fork 14810 (.one 14810 Outputs.chunk14810) (.one 14811
    Outputs.chunk14811))) (.fork 14813 (.fork 14812 (.one 14812 Outputs.chunk14812) (.one 14813 Outputs.chunk14813))
    (.fork 14815 (.one 14815 Outputs.chunk14815) (.one 14816 Outputs.chunk14816))))) (.fork 14831 (.fork 14824
    (.fork 14819 (.fork 14817 (.one 14817 Outputs.chunk14817) (.one 14819 Outputs.chunk14819)) (.fork 14822
    (.one 14822 Outputs.chunk14822) (.one 14824 Outputs.chunk14824))) (.fork 14829 (.fork 14828 (.one 14828
    Outputs.chunk14828) (.one 14829 Outputs.chunk14829)) (.fork 14830 (.one 14830 Outputs.chunk14830) (.one 14831
    Outputs.chunk14831)))) (.fork 14837 (.fork 14833 (.fork 14832 (.one 14832 Outputs.chunk14832) (.one 14833
    Outputs.chunk14833)) (.fork 14834 (.one 14834 Outputs.chunk14834) (.one 14837 Outputs.chunk14837))) (.fork 14839
    (.fork 14838 (.one 14838 Outputs.chunk14838) (.one 14839 Outputs.chunk14839)) (.fork 14841 (.one 14841
    Outputs.chunk14841) (.one 14843 Outputs.chunk14843))))))) (.fork 14895 (.fork 14872 (.fork 14857 (.fork 14852
    (.fork 14846 (.fork 14845 (.fork 14844 (.one 14844 Outputs.chunk14844) (.one 14845 Outputs.chunk14845))
    (.one 14846 Outputs.chunk14846)) (.fork 14850 (.one 14850 Outputs.chunk14850) (.one 14852 Outputs.chunk14852)))
    (.fork 14854 (.fork 14853 (.one 14853 Outputs.chunk14853) (.one 14854 Outputs.chunk14854)) (.fork 14856
    (.one 14856 Outputs.chunk14856) (.one 14857 Outputs.chunk14857)))) (.fork 14868 (.fork 14859 (.fork 14858
    (.one 14858 Outputs.chunk14858) (.one 14859 Outputs.chunk14859)) (.fork 14867 (.one 14867 Outputs.chunk14867)
    (.one 14868 Outputs.chunk14868))) (.fork 14870 (.fork 14869 (.one 14869 Outputs.chunk14869) (.one 14870
    Outputs.chunk14870)) (.fork 14871 (.one 14871 Outputs.chunk14871) (.one 14872 Outputs.chunk14872)))))
    (.fork 14884 (.fork 14876 (.fork 14874 (.fork 14873 (.one 14873 Outputs.chunk14873) (.one 14874
    Outputs.chunk14874)) (.fork 14875 (.one 14875 Outputs.chunk14875) (.one 14876 Outputs.chunk14876))) (.fork 14880
    (.fork 14878 (.one 14878 Outputs.chunk14878) (.one 14880 Outputs.chunk14880)) (.fork 14882 (.one 14882
    Outputs.chunk14882) (.one 14884 Outputs.chunk14884)))) (.fork 14890 (.fork 14888 (.fork 14887 (.one 14887
    Outputs.chunk14887) (.one 14888 Outputs.chunk14888)) (.fork 14889 (.one 14889 Outputs.chunk14889) (.one 14890
    Outputs.chunk14890))) (.fork 14893 (.fork 14891 (.one 14891 Outputs.chunk14891) (.one 14893 Outputs.chunk14893))
    (.fork 14894 (.one 14894 Outputs.chunk14894) (.one 14895 Outputs.chunk14895)))))) (.fork 14924 (.fork 14910
    (.fork 14904 (.fork 14900 (.fork 14896 (.one 14896 Outputs.chunk14896) (.one 14900 Outputs.chunk14900))
    (.fork 14902 (.one 14902 Outputs.chunk14902) (.one 14904 Outputs.chunk14904))) (.fork 14908 (.fork 14906
    (.one 14906 Outputs.chunk14906) (.one 14908 Outputs.chunk14908)) (.fork 14909 (.one 14909 Outputs.chunk14909)
    (.one 14910 Outputs.chunk14910)))) (.fork 14917 (.fork 14912 (.fork 14911 (.one 14911 Outputs.chunk14911)
    (.one 14912 Outputs.chunk14912)) (.fork 14915 (.one 14915 Outputs.chunk14915) (.one 14917 Outputs.chunk14917)))
    (.fork 14922 (.fork 14921 (.one 14921 Outputs.chunk14921) (.one 14922 Outputs.chunk14922)) (.fork 14923
    (.one 14923 Outputs.chunk14923) (.one 14924 Outputs.chunk14924))))) (.fork 14943 (.fork 14930 (.fork 14926
    (.fork 14925 (.one 14925 Outputs.chunk14925) (.one 14926 Outputs.chunk14926)) (.fork 14928 (.one 14928
    Outputs.chunk14928) (.one 14930 Outputs.chunk14930))) (.fork 14940 (.fork 14939 (.one 14939 Outputs.chunk14939)
    (.one 14940 Outputs.chunk14940)) (.fork 14941 (.one 14941 Outputs.chunk14941) (.one 14943 Outputs.chunk14943))))
    (.fork 14948 (.fork 14945 (.fork 14944 (.one 14944 Outputs.chunk14944) (.one 14945 Outputs.chunk14945))
    (.fork 14947 (.one 14947 Outputs.chunk14947) (.one 14948 Outputs.chunk14948))) (.fork 14950 (.fork 14949
    (.one 14949 Outputs.chunk14949) (.one 14950 Outputs.chunk14950)) (.fork 14951 (.one 14951 Outputs.chunk14951)
    (.one 14954 Outputs.chunk14954)))))))) (.fork 15085 (.fork 15030 (.fork 15005 (.fork 14968 (.fork 14962
    (.fork 14960 (.fork 14956 (.fork 14955 (.one 14955 Outputs.chunk14955) (.one 14956 Outputs.chunk14956))
    (.one 14960 Outputs.chunk14960)) (.fork 14961 (.one 14961 Outputs.chunk14961) (.one 14962 Outputs.chunk14962)))
    (.fork 14964 (.fork 14963 (.one 14963 Outputs.chunk14963) (.one 14964 Outputs.chunk14964)) (.fork 14967
    (.one 14967 Outputs.chunk14967) (.one 14968 Outputs.chunk14968)))) (.fork 15001 (.fork 14998 (.fork 14969
    (.one 14969 Outputs.chunk14969) (.one 14998 Outputs.chunk14998)) (.fork 15000 (.one 15000 Outputs.chunk15000)
    (.one 15001 Outputs.chunk15001))) (.fork 15003 (.fork 15002 (.one 15002 Outputs.chunk15002) (.one 15003
    Outputs.chunk15003)) (.fork 15004 (.one 15004 Outputs.chunk15004) (.one 15005 Outputs.chunk15005)))))
    (.fork 15016 (.fork 15011 (.fork 15007 (.fork 15006 (.one 15006 Outputs.chunk15006) (.one 15007
    Outputs.chunk15007)) (.fork 15009 (.one 15009 Outputs.chunk15009) (.one 15011 Outputs.chunk15011))) (.fork 15013
    (.fork 15012 (.one 15012 Outputs.chunk15012) (.one 15013 Outputs.chunk15013)) (.fork 15015 (.one 15015
    Outputs.chunk15015) (.one 15016 Outputs.chunk15016)))) (.fork 15024 (.fork 15018 (.fork 15017 (.one 15017
    Outputs.chunk15017) (.one 15018 Outputs.chunk15018)) (.fork 15022 (.one 15022 Outputs.chunk15022) (.one 15024
    Outputs.chunk15024))) (.fork 15027 (.fork 15026 (.one 15026 Outputs.chunk15026) (.one 15027 Outputs.chunk15027))
    (.fork 15028 (.one 15028 Outputs.chunk15028) (.one 15030 Outputs.chunk15030)))))) (.fork 15063 (.fork 15044
    (.fork 15035 (.fork 15033 (.fork 15032 (.fork 15031 (.one 15031 Outputs.chunk15031) (.one 15032
    Outputs.chunk15032)) (.one 15033 Outputs.chunk15033)) (.fork 15034 (.one 15034 Outputs.chunk15034) (.one 15035
    Outputs.chunk15035))) (.fork 15039 (.fork 15037 (.one 15037 Outputs.chunk15037) (.one 15039 Outputs.chunk15039))
    (.fork 15043 (.one 15043 Outputs.chunk15043) (.one 15044 Outputs.chunk15044)))) (.fork 15048 (.fork 15046
    (.fork 15045 (.one 15045 Outputs.chunk15045) (.one 15046 Outputs.chunk15046)) (.fork 15047 (.one 15047
    Outputs.chunk15047) (.one 15048 Outputs.chunk15048))) (.fork 15052 (.fork 15050 (.one 15050 Outputs.chunk15050)
    (.one 15052 Outputs.chunk15052)) (.fork 15061 (.one 15061 Outputs.chunk15061) (.one 15063 Outputs.chunk15063)))))
    (.fork 15072 (.fork 15067 (.fork 15065 (.fork 15064 (.one 15064 Outputs.chunk15064) (.one 15065
    Outputs.chunk15065)) (.fork 15066 (.one 15066 Outputs.chunk15066) (.one 15067 Outputs.chunk15067))) (.fork 15070
    (.fork 15069 (.one 15069 Outputs.chunk15069) (.one 15070 Outputs.chunk15070)) (.fork 15071 (.one 15071
    Outputs.chunk15071) (.one 15072 Outputs.chunk15072)))) (.fork 15078 (.fork 15074 (.fork 15073 (.one 15073
    Outputs.chunk15073) (.one 15074 Outputs.chunk15074)) (.fork 15076 (.one 15076 Outputs.chunk15076) (.one 15078
    Outputs.chunk15078))) (.fork 15083 (.fork 15082 (.one 15082 Outputs.chunk15082) (.one 15083 Outputs.chunk15083))
    (.fork 15084 (.one 15084 Outputs.chunk15084) (.one 15085 Outputs.chunk15085))))))) (.fork 15669 (.fork 15652
    (.fork 15644 (.fork 15640 (.fork 15089 (.fork 15087 (.fork 15086 (.one 15086 Outputs.chunk15086) (.one 15087
    Outputs.chunk15087)) (.one 15089 Outputs.chunk15089)) (.fork 15091 (.one 15091 Outputs.chunk15091) (.one 15640
    Outputs.chunk15640))) (.fork 15642 (.fork 15641 (.one 15641 Outputs.chunk15641) (.one 15642 Outputs.chunk15642))
    (.fork 15643 (.one 15643 Outputs.chunk15643) (.one 15644 Outputs.chunk15644)))) (.fork 15648 (.fork 15646
    (.fork 15645 (.one 15645 Outputs.chunk15645) (.one 15646 Outputs.chunk15646)) (.fork 15647 (.one 15647
    Outputs.chunk15647) (.one 15648 Outputs.chunk15648))) (.fork 15650 (.fork 15649 (.one 15649 Outputs.chunk15649)
    (.one 15650 Outputs.chunk15650)) (.fork 15651 (.one 15651 Outputs.chunk15651) (.one 15652 Outputs.chunk15652)))))
    (.fork 15661 (.fork 15657 (.fork 15654 (.fork 15653 (.one 15653 Outputs.chunk15653) (.one 15654
    Outputs.chunk15654)) (.fork 15655 (.one 15655 Outputs.chunk15655) (.one 15657 Outputs.chunk15657))) (.fork 15659
    (.fork 15658 (.one 15658 Outputs.chunk15658) (.one 15659 Outputs.chunk15659)) (.fork 15660 (.one 15660
    Outputs.chunk15660) (.one 15661 Outputs.chunk15661)))) (.fork 15665 (.fork 15663 (.fork 15662 (.one 15662
    Outputs.chunk15662) (.one 15663 Outputs.chunk15663)) (.fork 15664 (.one 15664 Outputs.chunk15664) (.one 15665
    Outputs.chunk15665))) (.fork 15667 (.fork 15666 (.one 15666 Outputs.chunk15666) (.one 15667 Outputs.chunk15667))
    (.fork 15668 (.one 15668 Outputs.chunk15668) (.one 15669 Outputs.chunk15669)))))) (.fork 15750 (.fork 15680
    (.fork 15676 (.fork 15671 (.fork 15670 (.one 15670 Outputs.chunk15670) (.one 15671 Outputs.chunk15671))
    (.fork 15675 (.one 15675 Outputs.chunk15675) (.one 15676 Outputs.chunk15676))) (.fork 15678 (.fork 15677
    (.one 15677 Outputs.chunk15677) (.one 15678 Outputs.chunk15678)) (.fork 15679 (.one 15679 Outputs.chunk15679)
    (.one 15680 Outputs.chunk15680)))) (.fork 15684 (.fork 15682 (.fork 15681 (.one 15681 Outputs.chunk15681)
    (.one 15682 Outputs.chunk15682)) (.fork 15683 (.one 15683 Outputs.chunk15683) (.one 15684 Outputs.chunk15684)))
    (.fork 15686 (.fork 15685 (.one 15685 Outputs.chunk15685) (.one 15686 Outputs.chunk15686)) (.fork 15687
    (.one 15687 Outputs.chunk15687) (.one 15750 Outputs.chunk15750))))) (.fork 15758 (.fork 15754 (.fork 15752
    (.fork 15751 (.one 15751 Outputs.chunk15751) (.one 15752 Outputs.chunk15752)) (.fork 15753 (.one 15753
    Outputs.chunk15753) (.one 15754 Outputs.chunk15754))) (.fork 15756 (.fork 15755 (.one 15755 Outputs.chunk15755)
    (.one 15756 Outputs.chunk15756)) (.fork 15757 (.one 15757 Outputs.chunk15757) (.one 15758 Outputs.chunk15758))))
    (.fork 15762 (.fork 15760 (.fork 15759 (.one 15759 Outputs.chunk15759) (.one 15760 Outputs.chunk15760))
    (.fork 15761 (.one 15761 Outputs.chunk15761) (.one 15762 Outputs.chunk15762))) (.fork 15764 (.fork 15763
    (.one 15763 Outputs.chunk15763) (.one 15764 Outputs.chunk15764)) (.fork 15765 (.one 15765 Outputs.chunk15765)
    (.one 15766 Outputs.chunk15766)))))))))
  cstart := ChunkTree.get (.fork 166 (.fork 164 (.fork 163 (.fork 162 (.one 162 CopyStarts.chunk00162) (.one 163
    CopyStarts.chunk00163)) (.one 164 CopyStarts.chunk00164)) (.fork 165 (.one 165 CopyStarts.chunk00165) (.one 166
    CopyStarts.chunk00166))) (.fork 168 (.fork 167 (.one 167 CopyStarts.chunk00167) (.one 168 CopyStarts.chunk00168))
    (.fork 169 (.one 169 CopyStarts.chunk00169) (.one 182 CopyStarts.chunk00182))))
  copy := ChunkTree.get (.fork 1060 (.fork 1051 (.fork 1047 (.fork 1045 (.fork 1044 (.fork 1043 (.one 1043
    Copies.chunk01043) (.one 1044 Copies.chunk01044)) (.one 1045 Copies.chunk01045)) (.fork 1046 (.one 1046
    Copies.chunk01046) (.one 1047 Copies.chunk01047))) (.fork 1049 (.fork 1048 (.one 1048 Copies.chunk01048)
    (.one 1049 Copies.chunk01049)) (.fork 1050 (.one 1050 Copies.chunk01050) (.one 1051 Copies.chunk01051))))
    (.fork 1056 (.fork 1054 (.fork 1053 (.fork 1052 (.one 1052 Copies.chunk01052) (.one 1053 Copies.chunk01053))
    (.one 1054 Copies.chunk01054)) (.fork 1055 (.one 1055 Copies.chunk01055) (.one 1056 Copies.chunk01056)))
    (.fork 1058 (.fork 1057 (.one 1057 Copies.chunk01057) (.one 1058 Copies.chunk01058)) (.fork 1059 (.one 1059
    Copies.chunk01059) (.one 1060 Copies.chunk01060))))) (.fork 1069 (.fork 1065 (.fork 1063 (.fork 1062 (.fork 1061
    (.one 1061 Copies.chunk01061) (.one 1062 Copies.chunk01062)) (.one 1063 Copies.chunk01063)) (.fork 1064
    (.one 1064 Copies.chunk01064) (.one 1065 Copies.chunk01065))) (.fork 1067 (.fork 1066 (.one 1066
    Copies.chunk01066) (.one 1067 Copies.chunk01067)) (.fork 1068 (.one 1068 Copies.chunk01068) (.one 1069
    Copies.chunk01069)))) (.fork 1074 (.fork 1072 (.fork 1071 (.fork 1070 (.one 1070 Copies.chunk01070) (.one 1071
    Copies.chunk01071)) (.one 1072 Copies.chunk01072)) (.fork 1073 (.one 1073 Copies.chunk01073) (.one 1074
    Copies.chunk01074))) (.fork 1076 (.fork 1075 (.one 1075 Copies.chunk01075) (.one 1076 Copies.chunk01076))
    (.fork 1077 (.one 1077 Copies.chunk01077) (.one 1078 Copies.chunk01078))))))
  label := ChunkTree.get (.one 0 Labels.chunk00000)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 372736 to 372743. -/
theorem rows000 : run test 372736 8 = true := by decide +kernel
/-- Rows 372744 to 372751. -/
theorem rows001 : run test 372744 8 = true := by decide +kernel
/-- Rows 372752 to 372759. -/
theorem rows002 : run test 372752 8 = true := by decide +kernel
/-- Rows 372760 to 372767. -/
theorem rows003 : run test 372760 8 = true := by decide +kernel
/-- Rows 372768 to 372775. -/
theorem rows004 : run test 372768 8 = true := by decide +kernel
/-- Rows 372776 to 372783. -/
theorem rows005 : run test 372776 8 = true := by decide +kernel
/-- Rows 372784 to 372791. -/
theorem rows006 : run test 372784 8 = true := by decide +kernel
/-- Rows 372792 to 372799. -/
theorem rows007 : run test 372792 8 = true := by decide +kernel
/-- Rows 372800 to 372807. -/
theorem rows008 : run test 372800 8 = true := by decide +kernel
/-- Rows 372808 to 372815. -/
theorem rows009 : run test 372808 8 = true := by decide +kernel
/-- Rows 372816 to 372823. -/
theorem rows010 : run test 372816 8 = true := by decide +kernel
/-- Rows 372824 to 372831. -/
theorem rows011 : run test 372824 8 = true := by decide +kernel
/-- Rows 372832 to 372839. -/
theorem rows012 : run test 372832 8 = true := by decide +kernel
/-- Rows 372840 to 372847. -/
theorem rows013 : run test 372840 8 = true := by decide +kernel
/-- Rows 372848 to 372855. -/
theorem rows014 : run test 372848 8 = true := by decide +kernel
/-- Rows 372856 to 372863. -/
theorem rows015 : run test 372856 8 = true := by decide +kernel
/-- Rows 372864 to 372871. -/
theorem rows016 : run test 372864 8 = true := by decide +kernel
/-- Rows 372872 to 372879. -/
theorem rows017 : run test 372872 8 = true := by decide +kernel
/-- Rows 372880 to 372887. -/
theorem rows018 : run test 372880 8 = true := by decide +kernel
/-- Rows 372888 to 372895. -/
theorem rows019 : run test 372888 8 = true := by decide +kernel
/-- Rows 372896 to 372903. -/
theorem rows020 : run test 372896 8 = true := by decide +kernel
/-- Rows 372904 to 372911. -/
theorem rows021 : run test 372904 8 = true := by decide +kernel
/-- Rows 372912 to 372919. -/
theorem rows022 : run test 372912 8 = true := by decide +kernel
/-- Rows 372920 to 372927. -/
theorem rows023 : run test 372920 8 = true := by decide +kernel
/-- Rows 372928 to 372935. -/
theorem rows024 : run test 372928 8 = true := by decide +kernel
/-- Rows 372936 to 372943. -/
theorem rows025 : run test 372936 8 = true := by decide +kernel
/-- Rows 372944 to 372951. -/
theorem rows026 : run test 372944 8 = true := by decide +kernel
/-- Rows 372952 to 372959. -/
theorem rows027 : run test 372952 8 = true := by decide +kernel
/-- Rows 372960 to 372967. -/
theorem rows028 : run test 372960 8 = true := by decide +kernel
/-- Rows 372968 to 372975. -/
theorem rows029 : run test 372968 8 = true := by decide +kernel
/-- Rows 372976 to 372983. -/
theorem rows030 : run test 372976 8 = true := by decide +kernel
/-- Rows 372984 to 372991. -/
theorem rows031 : run test 372984 8 = true := by decide +kernel
/-- Rows 372992 to 372999. -/
theorem rows032 : run test 372992 8 = true := by decide +kernel
/-- Rows 373000 to 373007. -/
theorem rows033 : run test 373000 8 = true := by decide +kernel
/-- Rows 373008 to 373015. -/
theorem rows034 : run test 373008 8 = true := by decide +kernel
/-- Rows 373016 to 373023. -/
theorem rows035 : run test 373016 8 = true := by decide +kernel
/-- Rows 373024 to 373031. -/
theorem rows036 : run test 373024 8 = true := by decide +kernel
/-- Rows 373032 to 373039. -/
theorem rows037 : run test 373032 8 = true := by decide +kernel
/-- Rows 373040 to 373047. -/
theorem rows038 : run test 373040 8 = true := by decide +kernel
/-- Rows 373048 to 373055. -/
theorem rows039 : run test 373048 8 = true := by decide +kernel
/-- Rows 373056 to 373063. -/
theorem rows040 : run test 373056 8 = true := by decide +kernel
/-- Rows 373064 to 373071. -/
theorem rows041 : run test 373064 8 = true := by decide +kernel
/-- Rows 373072 to 373079. -/
theorem rows042 : run test 373072 8 = true := by decide +kernel
/-- Rows 373080 to 373087. -/
theorem rows043 : run test 373080 8 = true := by decide +kernel
/-- Rows 373088 to 373095. -/
theorem rows044 : run test 373088 8 = true := by decide +kernel
/-- Rows 373096 to 373103. -/
theorem rows045 : run test 373096 8 = true := by decide +kernel
/-- Rows 373104 to 373111. -/
theorem rows046 : run test 373104 8 = true := by decide +kernel
/-- Rows 373112 to 373119. -/
theorem rows047 : run test 373112 8 = true := by decide +kernel
/-- Rows 373120 to 373127. -/
theorem rows048 : run test 373120 8 = true := by decide +kernel
/-- Rows 373128 to 373135. -/
theorem rows049 : run test 373128 8 = true := by decide +kernel
/-- Rows 373136 to 373143. -/
theorem rows050 : run test 373136 8 = true := by decide +kernel
/-- Rows 373144 to 373151. -/
theorem rows051 : run test 373144 8 = true := by decide +kernel
/-- Rows 373152 to 373159. -/
theorem rows052 : run test 373152 8 = true := by decide +kernel
/-- Rows 373160 to 373167. -/
theorem rows053 : run test 373160 8 = true := by decide +kernel
/-- Rows 373168 to 373175. -/
theorem rows054 : run test 373168 8 = true := by decide +kernel
/-- Rows 373176 to 373183. -/
theorem rows055 : run test 373176 8 = true := by decide +kernel
/-- Rows 373184 to 373191. -/
theorem rows056 : run test 373184 8 = true := by decide +kernel
/-- Rows 373192 to 373199. -/
theorem rows057 : run test 373192 8 = true := by decide +kernel
/-- Rows 373200 to 373207. -/
theorem rows058 : run test 373200 8 = true := by decide +kernel
/-- Rows 373208 to 373215. -/
theorem rows059 : run test 373208 8 = true := by decide +kernel
/-- Rows 373216 to 373223. -/
theorem rows060 : run test 373216 8 = true := by decide +kernel
/-- Rows 373224 to 373231. -/
theorem rows061 : run test 373224 8 = true := by decide +kernel
/-- Rows 373232 to 373239. -/
theorem rows062 : run test 373232 8 = true := by decide +kernel
/-- Rows 373240 to 373247. -/
theorem rows063 : run test 373240 8 = true := by decide +kernel
/-- Rows 373248 to 373255. -/
theorem rows064 : run test 373248 8 = true := by decide +kernel
/-- Rows 373256 to 373263. -/
theorem rows065 : run test 373256 8 = true := by decide +kernel
/-- Rows 373264 to 373271. -/
theorem rows066 : run test 373264 8 = true := by decide +kernel
/-- Rows 373272 to 373279. -/
theorem rows067 : run test 373272 8 = true := by decide +kernel
/-- Rows 373280 to 373287. -/
theorem rows068 : run test 373280 8 = true := by decide +kernel
/-- Rows 373288 to 373295. -/
theorem rows069 : run test 373288 8 = true := by decide +kernel
/-- Rows 373296 to 373303. -/
theorem rows070 : run test 373296 8 = true := by decide +kernel
/-- Rows 373304 to 373311. -/
theorem rows071 : run test 373304 8 = true := by decide +kernel
/-- Rows 373312 to 373319. -/
theorem rows072 : run test 373312 8 = true := by decide +kernel
/-- Rows 373320 to 373327. -/
theorem rows073 : run test 373320 8 = true := by decide +kernel
/-- Rows 373328 to 373335. -/
theorem rows074 : run test 373328 8 = true := by decide +kernel
/-- Rows 373336 to 373343. -/
theorem rows075 : run test 373336 8 = true := by decide +kernel
/-- Rows 373344 to 373351. -/
theorem rows076 : run test 373344 8 = true := by decide +kernel
/-- Rows 373352 to 373359. -/
theorem rows077 : run test 373352 8 = true := by decide +kernel
/-- Rows 373360 to 373367. -/
theorem rows078 : run test 373360 8 = true := by decide +kernel
/-- Rows 373368 to 373375. -/
theorem rows079 : run test 373368 8 = true := by decide +kernel
/-- Rows 373376 to 373383. -/
theorem rows080 : run test 373376 8 = true := by decide +kernel
/-- Rows 373384 to 373391. -/
theorem rows081 : run test 373384 8 = true := by decide +kernel
/-- Rows 373392 to 373399. -/
theorem rows082 : run test 373392 8 = true := by decide +kernel
/-- Rows 373400 to 373407. -/
theorem rows083 : run test 373400 8 = true := by decide +kernel
/-- Rows 373408 to 373415. -/
theorem rows084 : run test 373408 8 = true := by decide +kernel
/-- Rows 373416 to 373423. -/
theorem rows085 : run test 373416 8 = true := by decide +kernel
/-- Rows 373424 to 373431. -/
theorem rows086 : run test 373424 8 = true := by decide +kernel
/-- Rows 373432 to 373439. -/
theorem rows087 : run test 373432 8 = true := by decide +kernel
/-- Rows 373440 to 373447. -/
theorem rows088 : run test 373440 8 = true := by decide +kernel
/-- Rows 373448 to 373455. -/
theorem rows089 : run test 373448 8 = true := by decide +kernel
/-- Rows 373456 to 373463. -/
theorem rows090 : run test 373456 8 = true := by decide +kernel
/-- Rows 373464 to 373471. -/
theorem rows091 : run test 373464 8 = true := by decide +kernel
/-- Rows 373472 to 373479. -/
theorem rows092 : run test 373472 8 = true := by decide +kernel
/-- Rows 373480 to 373487. -/
theorem rows093 : run test 373480 8 = true := by decide +kernel
/-- Rows 373488 to 373495. -/
theorem rows094 : run test 373488 8 = true := by decide +kernel
/-- Rows 373496 to 373503. -/
theorem rows095 : run test 373496 8 = true := by decide +kernel
/-- Rows 373504 to 373511. -/
theorem rows096 : run test 373504 8 = true := by decide +kernel
/-- Rows 373512 to 373519. -/
theorem rows097 : run test 373512 8 = true := by decide +kernel
/-- Rows 373520 to 373527. -/
theorem rows098 : run test 373520 8 = true := by decide +kernel
/-- Rows 373528 to 373535. -/
theorem rows099 : run test 373528 8 = true := by decide +kernel
/-- Rows 373536 to 373543. -/
theorem rows100 : run test 373536 8 = true := by decide +kernel
/-- Rows 373544 to 373551. -/
theorem rows101 : run test 373544 8 = true := by decide +kernel
/-- Rows 373552 to 373559. -/
theorem rows102 : run test 373552 8 = true := by decide +kernel
/-- Rows 373560 to 373567. -/
theorem rows103 : run test 373560 8 = true := by decide +kernel
/-- Rows 373568 to 373575. -/
theorem rows104 : run test 373568 8 = true := by decide +kernel
/-- Rows 373576 to 373583. -/
theorem rows105 : run test 373576 8 = true := by decide +kernel
/-- Rows 373584 to 373591. -/
theorem rows106 : run test 373584 8 = true := by decide +kernel
/-- Rows 373592 to 373599. -/
theorem rows107 : run test 373592 8 = true := by decide +kernel
/-- Rows 373600 to 373607. -/
theorem rows108 : run test 373600 8 = true := by decide +kernel
/-- Rows 373608 to 373615. -/
theorem rows109 : run test 373608 8 = true := by decide +kernel
/-- Rows 373616 to 373623. -/
theorem rows110 : run test 373616 8 = true := by decide +kernel
/-- Rows 373624 to 373631. -/
theorem rows111 : run test 373624 8 = true := by decide +kernel
/-- Rows 373632 to 373639. -/
theorem rows112 : run test 373632 8 = true := by decide +kernel
/-- Rows 373640 to 373647. -/
theorem rows113 : run test 373640 8 = true := by decide +kernel
/-- Rows 373648 to 373655. -/
theorem rows114 : run test 373648 8 = true := by decide +kernel
/-- Rows 373656 to 373663. -/
theorem rows115 : run test 373656 8 = true := by decide +kernel
/-- Rows 373664 to 373671. -/
theorem rows116 : run test 373664 8 = true := by decide +kernel
/-- Rows 373672 to 373679. -/
theorem rows117 : run test 373672 8 = true := by decide +kernel
/-- Rows 373680 to 373687. -/
theorem rows118 : run test 373680 8 = true := by decide +kernel
/-- Rows 373688 to 373695. -/
theorem rows119 : run test 373688 8 = true := by decide +kernel
/-- Rows 373696 to 373703. -/
theorem rows120 : run test 373696 8 = true := by decide +kernel
/-- Rows 373704 to 373711. -/
theorem rows121 : run test 373704 8 = true := by decide +kernel
/-- Rows 373712 to 373719. -/
theorem rows122 : run test 373712 8 = true := by decide +kernel
/-- Rows 373720 to 373727. -/
theorem rows123 : run test 373720 8 = true := by decide +kernel
/-- Rows 373728 to 373735. -/
theorem rows124 : run test 373728 8 = true := by decide +kernel
/-- Rows 373736 to 373743. -/
theorem rows125 : run test 373736 8 = true := by decide +kernel
/-- Rows 373744 to 373751. -/
theorem rows126 : run test 373744 8 = true := by decide +kernel
/-- Rows 373752 to 373759. -/
theorem rows127 : run test 373752 8 = true := by decide +kernel

/-- Rows 372736 to 372863 pass. -/
theorem upto0016 : Upto test 372736 128 :=
  Upto.nil (p := test) (a := 372736) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 372736 to 372991 pass. -/
theorem upto0032 : Upto test 372736 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 372736 to 373119 pass. -/
theorem upto0048 : Upto test 372736 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 372736 to 373247 pass. -/
theorem upto0064 : Upto test 372736 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 372736 to 373375 pass. -/
theorem upto0080 : Upto test 372736 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 372736 to 373503 pass. -/
theorem upto0096 : Upto test 372736 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 372736 to 373631 pass. -/
theorem upto0112 : Upto test 372736 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 372736 to 373759 pass. -/
theorem rows : Upto test 372736 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part364
