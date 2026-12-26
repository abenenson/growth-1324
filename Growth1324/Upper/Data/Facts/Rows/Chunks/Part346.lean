import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Records.Part014
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part040
import Growth1324.Upper.Data.Rows.Outputs.Part189
import Growth1324.Upper.Data.Rows.Outputs.Part190
import Growth1324.Upper.Data.Rows.Outputs.Part191
import Growth1324.Upper.Data.Rows.Outputs.Part192
import Growth1324.Upper.Data.Rows.Outputs.Part193
import Growth1324.Upper.Data.Rows.Outputs.Part196
import Growth1324.Upper.Data.Rows.Outputs.Part197

/-! Rows 354304 to 355327 of the row test, window 346 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part346` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part346
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[294,1298,1299,1300,1301,1302,1303,1304,1305,1306,1307,1308,1309,1310,
    1311,1312,1313,1314,1315,1317,1318,1319,1320,1321,1322,1323,1324,1325,1326,1328,1329,1330,1331,1332,1333,1340,
    1341,1342,1343,1344,1345,1346,1347,1348,1350,1351,1352,1353,1354,1383,1384,1385,1386,1387],[346],[36,162,163,164,
    165,166,167,168,169,172,173],[3131,3132,14753,14754,14755,14756,14757,14758,14759,14760,14761,14764,14766,14767,
    14768,14770,14771,14772,14774,14775,14776,14777,14778,14779,14780,14781,14783,14785,14787,14789,14790,14791,14792,
    14796,14797,14798,14800,14802,14804,14806,14807,14808,14809,14810,14811,14812,14813,14815,14816,14817,14818,14819,
    14822,14824,14828,14829,14830,14831,14832,14833,14834,14835,14837,14838,14839,14841,14843,14844,14845,14846,14850,
    14852,14853,14854,14856,14857,14858,14859,14867,14868,14869,14870,14871,14872,14873,14874,14875,14876,14878,14880,
    14882,14884,14887,14888,14889,14890,14891,14893,14894,14895,14896,14900,14902,14903,14904,14906,14908,14909,14910,
    14911,14912,14913,14915,14917,14921,14922,14923,14924,14925,14926,14928,14930,14939,14941,14942,14943,14944,14945,
    14947,14948,14949,14950,14951,14954,14955,14956,14960,14961,14962,14963,14964,14965,14967,14968,14969,15001,15002,
    15003,15004,15005,15006,15007,15009,15011,15012,15013,15015,15016,15017,15018,15022,15024,15026,15027,15028,15030,
    15031,15032,15033,15034,15035,15037,15039,15043,15044,15045,15046,15047,15048,15050,15051,15052,15061,15063,15064,
    15065,15066,15067,15069,15070,15071,15072,15073,15074,15076,15078,15082,15083,15084,15085,15086,15087,15089,15091,
    15352,15353,15354,15355,15356,15357,15358,15359,15360,15361,15362,15363,15364,15365,15366,15367,15368],[36,162,
    163,164,165,166,167,168,169,173],[253,1043,1044,1045,1046,1047,1048,1049,1050,1051,1052,1053,1054,1055,1056,1057,
    1058,1059,1060,1061,1062,1063,1064,1065,1066,1067,1068,1069,1070,1071,1072,1073,1074,1075,1076,1077,1078,1120],
    [76],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1324 (.fork 1310 (.fork 1303 (.fork 1300 (.fork 1298 (.fork 294 (.one 294
    Edges.chunk00294) (.one 1298 Edges.chunk01298)) (.fork 1299 (.one 1299 Edges.chunk01299) (.one 1300
    Edges.chunk01300))) (.fork 1302 (.fork 1301 (.one 1301 Edges.chunk01301) (.one 1302 Edges.chunk01302)) (.one 1303
    Edges.chunk01303))) (.fork 1307 (.fork 1305 (.fork 1304 (.one 1304 Edges.chunk01304) (.one 1305
    Edges.chunk01305)) (.fork 1306 (.one 1306 Edges.chunk01306) (.one 1307 Edges.chunk01307))) (.fork 1309
    (.fork 1308 (.one 1308 Edges.chunk01308) (.one 1309 Edges.chunk01309)) (.one 1310 Edges.chunk01310))))
    (.fork 1318 (.fork 1314 (.fork 1312 (.fork 1311 (.one 1311 Edges.chunk01311) (.one 1312 Edges.chunk01312))
    (.fork 1313 (.one 1313 Edges.chunk01313) (.one 1314 Edges.chunk01314))) (.fork 1317 (.fork 1315 (.one 1315
    Edges.chunk01315) (.one 1317 Edges.chunk01317)) (.one 1318 Edges.chunk01318))) (.fork 1321 (.fork 1320
    (.fork 1319 (.one 1319 Edges.chunk01319) (.one 1320 Edges.chunk01320)) (.one 1321 Edges.chunk01321)) (.fork 1323
    (.fork 1322 (.one 1322 Edges.chunk01322) (.one 1323 Edges.chunk01323)) (.one 1324 Edges.chunk01324)))))
    (.fork 1345 (.fork 1332 (.fork 1329 (.fork 1326 (.fork 1325 (.one 1325 Edges.chunk01325) (.one 1326
    Edges.chunk01326)) (.fork 1328 (.one 1328 Edges.chunk01328) (.one 1329 Edges.chunk01329))) (.fork 1331
    (.fork 1330 (.one 1330 Edges.chunk01330) (.one 1331 Edges.chunk01331)) (.one 1332 Edges.chunk01332))) (.fork 1342
    (.fork 1340 (.fork 1333 (.one 1333 Edges.chunk01333) (.one 1340 Edges.chunk01340)) (.fork 1341 (.one 1341
    Edges.chunk01341) (.one 1342 Edges.chunk01342))) (.fork 1344 (.fork 1343 (.one 1343 Edges.chunk01343) (.one 1344
    Edges.chunk01344)) (.one 1345 Edges.chunk01345)))) (.fork 1353 (.fork 1350 (.fork 1347 (.fork 1346 (.one 1346
    Edges.chunk01346) (.one 1347 Edges.chunk01347)) (.fork 1348 (.one 1348 Edges.chunk01348) (.one 1350
    Edges.chunk01350))) (.fork 1352 (.fork 1351 (.one 1351 Edges.chunk01351) (.one 1352 Edges.chunk01352)) (.one 1353
    Edges.chunk01353))) (.fork 1384 (.fork 1383 (.fork 1354 (.one 1354 Edges.chunk01354) (.one 1383
    Edges.chunk01383)) (.one 1384 Edges.chunk01384)) (.fork 1386 (.fork 1385 (.one 1385 Edges.chunk01385) (.one 1386
    Edges.chunk01386)) (.one 1387 Edges.chunk01387))))))
  gauge := ChunkTree.get (.one 346 Gauges.chunk00346)
  start := ChunkTree.get (.fork 166 (.fork 163 (.fork 162 (.fork 36 (.one 36 OutputStarts.chunk00036) (.one 162
    OutputStarts.chunk00162)) (.one 163 OutputStarts.chunk00163)) (.fork 165 (.fork 164 (.one 164
    OutputStarts.chunk00164) (.one 165 OutputStarts.chunk00165)) (.one 166 OutputStarts.chunk00166))) (.fork 169
    (.fork 168 (.fork 167 (.one 167 OutputStarts.chunk00167) (.one 168 OutputStarts.chunk00168)) (.one 169
    OutputStarts.chunk00169)) (.fork 172 (.one 172 OutputStarts.chunk00172) (.one 173 OutputStarts.chunk00173))))
  out := ChunkTree.get (.fork 14912 (.fork 14829 (.fork 14785 (.fork 14767 (.fork 14757 (.fork 14754 (.fork 3132
    (.fork 3131 (.one 3131 Outputs.chunk03131) (.one 3132 Outputs.chunk03132)) (.fork 14753 (.one 14753
    Outputs.chunk14753) (.one 14754 Outputs.chunk14754))) (.fork 14756 (.fork 14755 (.one 14755 Outputs.chunk14755)
    (.one 14756 Outputs.chunk14756)) (.one 14757 Outputs.chunk14757))) (.fork 14761 (.fork 14759 (.fork 14758
    (.one 14758 Outputs.chunk14758) (.one 14759 Outputs.chunk14759)) (.fork 14760 (.one 14760 Outputs.chunk14760)
    (.one 14761 Outputs.chunk14761))) (.fork 14766 (.fork 14764 (.one 14764 Outputs.chunk14764) (.one 14766
    Outputs.chunk14766)) (.one 14767 Outputs.chunk14767)))) (.fork 14776 (.fork 14772 (.fork 14770 (.fork 14768
    (.one 14768 Outputs.chunk14768) (.one 14770 Outputs.chunk14770)) (.fork 14771 (.one 14771 Outputs.chunk14771)
    (.one 14772 Outputs.chunk14772))) (.fork 14775 (.fork 14774 (.one 14774 Outputs.chunk14774) (.one 14775
    Outputs.chunk14775)) (.one 14776 Outputs.chunk14776))) (.fork 14780 (.fork 14778 (.fork 14777 (.one 14777
    Outputs.chunk14777) (.one 14778 Outputs.chunk14778)) (.fork 14779 (.one 14779 Outputs.chunk14779) (.one 14780
    Outputs.chunk14780))) (.fork 14783 (.fork 14781 (.one 14781 Outputs.chunk14781) (.one 14783 Outputs.chunk14783))
    (.one 14785 Outputs.chunk14785))))) (.fork 14808 (.fork 14797 (.fork 14791 (.fork 14789 (.fork 14787 (.one 14787
    Outputs.chunk14787) (.one 14789 Outputs.chunk14789)) (.fork 14790 (.one 14790 Outputs.chunk14790) (.one 14791
    Outputs.chunk14791))) (.fork 14796 (.fork 14792 (.one 14792 Outputs.chunk14792) (.one 14796 Outputs.chunk14796))
    (.one 14797 Outputs.chunk14797))) (.fork 14804 (.fork 14800 (.fork 14798 (.one 14798 Outputs.chunk14798)
    (.one 14800 Outputs.chunk14800)) (.fork 14802 (.one 14802 Outputs.chunk14802) (.one 14804 Outputs.chunk14804)))
    (.fork 14807 (.fork 14806 (.one 14806 Outputs.chunk14806) (.one 14807 Outputs.chunk14807)) (.one 14808
    Outputs.chunk14808)))) (.fork 14816 (.fork 14812 (.fork 14810 (.fork 14809 (.one 14809 Outputs.chunk14809)
    (.one 14810 Outputs.chunk14810)) (.fork 14811 (.one 14811 Outputs.chunk14811) (.one 14812 Outputs.chunk14812)))
    (.fork 14815 (.fork 14813 (.one 14813 Outputs.chunk14813) (.one 14815 Outputs.chunk14815)) (.one 14816
    Outputs.chunk14816))) (.fork 14822 (.fork 14818 (.fork 14817 (.one 14817 Outputs.chunk14817) (.one 14818
    Outputs.chunk14818)) (.fork 14819 (.one 14819 Outputs.chunk14819) (.one 14822 Outputs.chunk14822))) (.fork 14828
    (.fork 14824 (.one 14824 Outputs.chunk14824) (.one 14828 Outputs.chunk14828)) (.one 14829
    Outputs.chunk14829)))))) (.fork 14872 (.fork 14846 (.fork 14837 (.fork 14833 (.fork 14831 (.fork 14830
    (.one 14830 Outputs.chunk14830) (.one 14831 Outputs.chunk14831)) (.fork 14832 (.one 14832 Outputs.chunk14832)
    (.one 14833 Outputs.chunk14833))) (.fork 14835 (.fork 14834 (.one 14834 Outputs.chunk14834) (.one 14835
    Outputs.chunk14835)) (.one 14837 Outputs.chunk14837))) (.fork 14843 (.fork 14839 (.fork 14838 (.one 14838
    Outputs.chunk14838) (.one 14839 Outputs.chunk14839)) (.fork 14841 (.one 14841 Outputs.chunk14841) (.one 14843
    Outputs.chunk14843))) (.fork 14845 (.fork 14844 (.one 14844 Outputs.chunk14844) (.one 14845 Outputs.chunk14845))
    (.one 14846 Outputs.chunk14846)))) (.fork 14858 (.fork 14854 (.fork 14852 (.fork 14850 (.one 14850
    Outputs.chunk14850) (.one 14852 Outputs.chunk14852)) (.fork 14853 (.one 14853 Outputs.chunk14853) (.one 14854
    Outputs.chunk14854))) (.fork 14857 (.fork 14856 (.one 14856 Outputs.chunk14856) (.one 14857 Outputs.chunk14857))
    (.one 14858 Outputs.chunk14858))) (.fork 14869 (.fork 14867 (.fork 14859 (.one 14859 Outputs.chunk14859)
    (.one 14867 Outputs.chunk14867)) (.fork 14868 (.one 14868 Outputs.chunk14868) (.one 14869 Outputs.chunk14869)))
    (.fork 14871 (.fork 14870 (.one 14870 Outputs.chunk14870) (.one 14871 Outputs.chunk14871)) (.one 14872
    Outputs.chunk14872))))) (.fork 14893 (.fork 14882 (.fork 14876 (.fork 14874 (.fork 14873 (.one 14873
    Outputs.chunk14873) (.one 14874 Outputs.chunk14874)) (.fork 14875 (.one 14875 Outputs.chunk14875) (.one 14876
    Outputs.chunk14876))) (.fork 14880 (.fork 14878 (.one 14878 Outputs.chunk14878) (.one 14880 Outputs.chunk14880))
    (.one 14882 Outputs.chunk14882))) (.fork 14889 (.fork 14887 (.fork 14884 (.one 14884 Outputs.chunk14884)
    (.one 14887 Outputs.chunk14887)) (.fork 14888 (.one 14888 Outputs.chunk14888) (.one 14889 Outputs.chunk14889)))
    (.fork 14891 (.fork 14890 (.one 14890 Outputs.chunk14890) (.one 14891 Outputs.chunk14891)) (.one 14893
    Outputs.chunk14893)))) (.fork 14904 (.fork 14900 (.fork 14895 (.fork 14894 (.one 14894 Outputs.chunk14894)
    (.one 14895 Outputs.chunk14895)) (.fork 14896 (.one 14896 Outputs.chunk14896) (.one 14900 Outputs.chunk14900)))
    (.fork 14903 (.fork 14902 (.one 14902 Outputs.chunk14902) (.one 14903 Outputs.chunk14903)) (.one 14904
    Outputs.chunk14904))) (.fork 14909 (.fork 14908 (.fork 14906 (.one 14906 Outputs.chunk14906) (.one 14908
    Outputs.chunk14908)) (.one 14909 Outputs.chunk14909)) (.fork 14911 (.fork 14910 (.one 14910 Outputs.chunk14910)
    (.one 14911 Outputs.chunk14911)) (.one 14912 Outputs.chunk14912))))))) (.fork 15030 (.fork 14962 (.fork 14942
    (.fork 14924 (.fork 14921 (.fork 14915 (.fork 14913 (.one 14913 Outputs.chunk14913) (.one 14915
    Outputs.chunk14915)) (.fork 14917 (.one 14917 Outputs.chunk14917) (.one 14921 Outputs.chunk14921))) (.fork 14923
    (.fork 14922 (.one 14922 Outputs.chunk14922) (.one 14923 Outputs.chunk14923)) (.one 14924 Outputs.chunk14924)))
    (.fork 14930 (.fork 14926 (.fork 14925 (.one 14925 Outputs.chunk14925) (.one 14926 Outputs.chunk14926))
    (.fork 14928 (.one 14928 Outputs.chunk14928) (.one 14930 Outputs.chunk14930))) (.fork 14941 (.fork 14939
    (.one 14939 Outputs.chunk14939) (.one 14941 Outputs.chunk14941)) (.one 14942 Outputs.chunk14942)))) (.fork 14950
    (.fork 14947 (.fork 14944 (.fork 14943 (.one 14943 Outputs.chunk14943) (.one 14944 Outputs.chunk14944))
    (.fork 14945 (.one 14945 Outputs.chunk14945) (.one 14947 Outputs.chunk14947))) (.fork 14949 (.fork 14948
    (.one 14948 Outputs.chunk14948) (.one 14949 Outputs.chunk14949)) (.one 14950 Outputs.chunk14950))) (.fork 14956
    (.fork 14954 (.fork 14951 (.one 14951 Outputs.chunk14951) (.one 14954 Outputs.chunk14954)) (.fork 14955
    (.one 14955 Outputs.chunk14955) (.one 14956 Outputs.chunk14956))) (.fork 14961 (.fork 14960 (.one 14960
    Outputs.chunk14960) (.one 14961 Outputs.chunk14961)) (.one 14962 Outputs.chunk14962))))) (.fork 15009
    (.fork 15001 (.fork 14967 (.fork 14964 (.fork 14963 (.one 14963 Outputs.chunk14963) (.one 14964
    Outputs.chunk14964)) (.fork 14965 (.one 14965 Outputs.chunk14965) (.one 14967 Outputs.chunk14967))) (.fork 14969
    (.fork 14968 (.one 14968 Outputs.chunk14968) (.one 14969 Outputs.chunk14969)) (.one 15001 Outputs.chunk15001)))
    (.fork 15005 (.fork 15003 (.fork 15002 (.one 15002 Outputs.chunk15002) (.one 15003 Outputs.chunk15003))
    (.fork 15004 (.one 15004 Outputs.chunk15004) (.one 15005 Outputs.chunk15005))) (.fork 15007 (.fork 15006
    (.one 15006 Outputs.chunk15006) (.one 15007 Outputs.chunk15007)) (.one 15009 Outputs.chunk15009)))) (.fork 15018
    (.fork 15015 (.fork 15012 (.fork 15011 (.one 15011 Outputs.chunk15011) (.one 15012 Outputs.chunk15012))
    (.fork 15013 (.one 15013 Outputs.chunk15013) (.one 15015 Outputs.chunk15015))) (.fork 15017 (.fork 15016
    (.one 15016 Outputs.chunk15016) (.one 15017 Outputs.chunk15017)) (.one 15018 Outputs.chunk15018))) (.fork 15026
    (.fork 15024 (.fork 15022 (.one 15022 Outputs.chunk15022) (.one 15024 Outputs.chunk15024)) (.one 15026
    Outputs.chunk15026)) (.fork 15028 (.fork 15027 (.one 15027 Outputs.chunk15027) (.one 15028 Outputs.chunk15028))
    (.one 15030 Outputs.chunk15030)))))) (.fork 15074 (.fork 15050 (.fork 15039 (.fork 15034 (.fork 15032
    (.fork 15031 (.one 15031 Outputs.chunk15031) (.one 15032 Outputs.chunk15032)) (.fork 15033 (.one 15033
    Outputs.chunk15033) (.one 15034 Outputs.chunk15034))) (.fork 15037 (.fork 15035 (.one 15035 Outputs.chunk15035)
    (.one 15037 Outputs.chunk15037)) (.one 15039 Outputs.chunk15039))) (.fork 15046 (.fork 15044 (.fork 15043
    (.one 15043 Outputs.chunk15043) (.one 15044 Outputs.chunk15044)) (.fork 15045 (.one 15045 Outputs.chunk15045)
    (.one 15046 Outputs.chunk15046))) (.fork 15048 (.fork 15047 (.one 15047 Outputs.chunk15047) (.one 15048
    Outputs.chunk15048)) (.one 15050 Outputs.chunk15050)))) (.fork 15066 (.fork 15063 (.fork 15052 (.fork 15051
    (.one 15051 Outputs.chunk15051) (.one 15052 Outputs.chunk15052)) (.fork 15061 (.one 15061 Outputs.chunk15061)
    (.one 15063 Outputs.chunk15063))) (.fork 15065 (.fork 15064 (.one 15064 Outputs.chunk15064) (.one 15065
    Outputs.chunk15065)) (.one 15066 Outputs.chunk15066))) (.fork 15071 (.fork 15069 (.fork 15067 (.one 15067
    Outputs.chunk15067) (.one 15069 Outputs.chunk15069)) (.fork 15070 (.one 15070 Outputs.chunk15070) (.one 15071
    Outputs.chunk15071))) (.fork 15073 (.fork 15072 (.one 15072 Outputs.chunk15072) (.one 15073 Outputs.chunk15073))
    (.one 15074 Outputs.chunk15074))))) (.fork 15355 (.fork 15086 (.fork 15083 (.fork 15078 (.fork 15076 (.one 15076
    Outputs.chunk15076) (.one 15078 Outputs.chunk15078)) (.fork 15082 (.one 15082 Outputs.chunk15082) (.one 15083
    Outputs.chunk15083))) (.fork 15085 (.fork 15084 (.one 15084 Outputs.chunk15084) (.one 15085 Outputs.chunk15085))
    (.one 15086 Outputs.chunk15086))) (.fork 15352 (.fork 15089 (.fork 15087 (.one 15087 Outputs.chunk15087)
    (.one 15089 Outputs.chunk15089)) (.fork 15091 (.one 15091 Outputs.chunk15091) (.one 15352 Outputs.chunk15352)))
    (.fork 15354 (.fork 15353 (.one 15353 Outputs.chunk15353) (.one 15354 Outputs.chunk15354)) (.one 15355
    Outputs.chunk15355)))) (.fork 15362 (.fork 15359 (.fork 15357 (.fork 15356 (.one 15356 Outputs.chunk15356)
    (.one 15357 Outputs.chunk15357)) (.fork 15358 (.one 15358 Outputs.chunk15358) (.one 15359 Outputs.chunk15359)))
    (.fork 15361 (.fork 15360 (.one 15360 Outputs.chunk15360) (.one 15361 Outputs.chunk15361)) (.one 15362
    Outputs.chunk15362))) (.fork 15365 (.fork 15364 (.fork 15363 (.one 15363 Outputs.chunk15363) (.one 15364
    Outputs.chunk15364)) (.one 15365 Outputs.chunk15365)) (.fork 15367 (.fork 15366 (.one 15366 Outputs.chunk15366)
    (.one 15367 Outputs.chunk15367)) (.one 15368 Outputs.chunk15368))))))))
  cstart := ChunkTree.get (.fork 165 (.fork 163 (.fork 162 (.fork 36 (.one 36 CopyStarts.chunk00036) (.one 162
    CopyStarts.chunk00162)) (.one 163 CopyStarts.chunk00163)) (.fork 164 (.one 164 CopyStarts.chunk00164) (.one 165
    CopyStarts.chunk00165))) (.fork 168 (.fork 167 (.fork 166 (.one 166 CopyStarts.chunk00166) (.one 167
    CopyStarts.chunk00167)) (.one 168 CopyStarts.chunk00168)) (.fork 169 (.one 169 CopyStarts.chunk00169) (.one 173
    CopyStarts.chunk00173))))
  copy := ChunkTree.get (.fork 1060 (.fork 1051 (.fork 1046 (.fork 1044 (.fork 1043 (.fork 253 (.one 253
    Copies.chunk00253) (.one 1043 Copies.chunk01043)) (.one 1044 Copies.chunk01044)) (.fork 1045 (.one 1045
    Copies.chunk01045) (.one 1046 Copies.chunk01046))) (.fork 1049 (.fork 1048 (.fork 1047 (.one 1047
    Copies.chunk01047) (.one 1048 Copies.chunk01048)) (.one 1049 Copies.chunk01049)) (.fork 1050 (.one 1050
    Copies.chunk01050) (.one 1051 Copies.chunk01051)))) (.fork 1056 (.fork 1054 (.fork 1053 (.fork 1052 (.one 1052
    Copies.chunk01052) (.one 1053 Copies.chunk01053)) (.one 1054 Copies.chunk01054)) (.fork 1055 (.one 1055
    Copies.chunk01055) (.one 1056 Copies.chunk01056))) (.fork 1058 (.fork 1057 (.one 1057 Copies.chunk01057)
    (.one 1058 Copies.chunk01058)) (.fork 1059 (.one 1059 Copies.chunk01059) (.one 1060 Copies.chunk01060)))))
    (.fork 1070 (.fork 1065 (.fork 1063 (.fork 1062 (.fork 1061 (.one 1061 Copies.chunk01061) (.one 1062
    Copies.chunk01062)) (.one 1063 Copies.chunk01063)) (.fork 1064 (.one 1064 Copies.chunk01064) (.one 1065
    Copies.chunk01065))) (.fork 1068 (.fork 1067 (.fork 1066 (.one 1066 Copies.chunk01066) (.one 1067
    Copies.chunk01067)) (.one 1068 Copies.chunk01068)) (.fork 1069 (.one 1069 Copies.chunk01069) (.one 1070
    Copies.chunk01070)))) (.fork 1075 (.fork 1073 (.fork 1072 (.fork 1071 (.one 1071 Copies.chunk01071) (.one 1072
    Copies.chunk01072)) (.one 1073 Copies.chunk01073)) (.fork 1074 (.one 1074 Copies.chunk01074) (.one 1075
    Copies.chunk01075))) (.fork 1077 (.fork 1076 (.one 1076 Copies.chunk01076) (.one 1077 Copies.chunk01077))
    (.fork 1078 (.one 1078 Copies.chunk01078) (.one 1120 Copies.chunk01120))))))
  label := ChunkTree.get (.one 76 Labels.chunk00076)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 354304 to 354311. -/
theorem rows000 : run test 354304 8 = true := by decide +kernel
/-- Rows 354312 to 354319. -/
theorem rows001 : run test 354312 8 = true := by decide +kernel
/-- Rows 354320 to 354327. -/
theorem rows002 : run test 354320 8 = true := by decide +kernel
/-- Rows 354328 to 354335. -/
theorem rows003 : run test 354328 8 = true := by decide +kernel
/-- Rows 354336 to 354343. -/
theorem rows004 : run test 354336 8 = true := by decide +kernel
/-- Rows 354344 to 354351. -/
theorem rows005 : run test 354344 8 = true := by decide +kernel
/-- Rows 354352 to 354359. -/
theorem rows006 : run test 354352 8 = true := by decide +kernel
/-- Rows 354360 to 354367. -/
theorem rows007 : run test 354360 8 = true := by decide +kernel
/-- Rows 354368 to 354375. -/
theorem rows008 : run test 354368 8 = true := by decide +kernel
/-- Rows 354376 to 354383. -/
theorem rows009 : run test 354376 8 = true := by decide +kernel
/-- Rows 354384 to 354391. -/
theorem rows010 : run test 354384 8 = true := by decide +kernel
/-- Rows 354392 to 354399. -/
theorem rows011 : run test 354392 8 = true := by decide +kernel
/-- Rows 354400 to 354407. -/
theorem rows012 : run test 354400 8 = true := by decide +kernel
/-- Rows 354408 to 354415. -/
theorem rows013 : run test 354408 8 = true := by decide +kernel
/-- Rows 354416 to 354423. -/
theorem rows014 : run test 354416 8 = true := by decide +kernel
/-- Rows 354424 to 354431. -/
theorem rows015 : run test 354424 8 = true := by decide +kernel
/-- Rows 354432 to 354439. -/
theorem rows016 : run test 354432 8 = true := by decide +kernel
/-- Rows 354440 to 354447. -/
theorem rows017 : run test 354440 8 = true := by decide +kernel
/-- Rows 354448 to 354455. -/
theorem rows018 : run test 354448 8 = true := by decide +kernel
/-- Rows 354456 to 354463. -/
theorem rows019 : run test 354456 8 = true := by decide +kernel
/-- Rows 354464 to 354471. -/
theorem rows020 : run test 354464 8 = true := by decide +kernel
/-- Rows 354472 to 354479. -/
theorem rows021 : run test 354472 8 = true := by decide +kernel
/-- Rows 354480 to 354487. -/
theorem rows022 : run test 354480 8 = true := by decide +kernel
/-- Rows 354488 to 354495. -/
theorem rows023 : run test 354488 8 = true := by decide +kernel
/-- Rows 354496 to 354503. -/
theorem rows024 : run test 354496 8 = true := by decide +kernel
/-- Rows 354504 to 354511. -/
theorem rows025 : run test 354504 8 = true := by decide +kernel
/-- Rows 354512 to 354519. -/
theorem rows026 : run test 354512 8 = true := by decide +kernel
/-- Rows 354520 to 354527. -/
theorem rows027 : run test 354520 8 = true := by decide +kernel
/-- Rows 354528 to 354535. -/
theorem rows028 : run test 354528 8 = true := by decide +kernel
/-- Rows 354536 to 354543. -/
theorem rows029 : run test 354536 8 = true := by decide +kernel
/-- Rows 354544 to 354551. -/
theorem rows030 : run test 354544 8 = true := by decide +kernel
/-- Rows 354552 to 354559. -/
theorem rows031 : run test 354552 8 = true := by decide +kernel
/-- Rows 354560 to 354567. -/
theorem rows032 : run test 354560 8 = true := by decide +kernel
/-- Rows 354568 to 354575. -/
theorem rows033 : run test 354568 8 = true := by decide +kernel
/-- Rows 354576 to 354583. -/
theorem rows034 : run test 354576 8 = true := by decide +kernel
/-- Rows 354584 to 354591. -/
theorem rows035 : run test 354584 8 = true := by decide +kernel
/-- Rows 354592 to 354599. -/
theorem rows036 : run test 354592 8 = true := by decide +kernel
/-- Rows 354600 to 354607. -/
theorem rows037 : run test 354600 8 = true := by decide +kernel
/-- Rows 354608 to 354615. -/
theorem rows038 : run test 354608 8 = true := by decide +kernel
/-- Rows 354616 to 354623. -/
theorem rows039 : run test 354616 8 = true := by decide +kernel
/-- Rows 354624 to 354631. -/
theorem rows040 : run test 354624 8 = true := by decide +kernel
/-- Rows 354632 to 354639. -/
theorem rows041 : run test 354632 8 = true := by decide +kernel
/-- Rows 354640 to 354647. -/
theorem rows042 : run test 354640 8 = true := by decide +kernel
/-- Rows 354648 to 354655. -/
theorem rows043 : run test 354648 8 = true := by decide +kernel
/-- Rows 354656 to 354663. -/
theorem rows044 : run test 354656 8 = true := by decide +kernel
/-- Rows 354664 to 354671. -/
theorem rows045 : run test 354664 8 = true := by decide +kernel
/-- Rows 354672 to 354679. -/
theorem rows046 : run test 354672 8 = true := by decide +kernel
/-- Rows 354680 to 354687. -/
theorem rows047 : run test 354680 8 = true := by decide +kernel
/-- Rows 354688 to 354695. -/
theorem rows048 : run test 354688 8 = true := by decide +kernel
/-- Rows 354696 to 354703. -/
theorem rows049 : run test 354696 8 = true := by decide +kernel
/-- Rows 354704 to 354711. -/
theorem rows050 : run test 354704 8 = true := by decide +kernel
/-- Rows 354712 to 354719. -/
theorem rows051 : run test 354712 8 = true := by decide +kernel
/-- Rows 354720 to 354727. -/
theorem rows052 : run test 354720 8 = true := by decide +kernel
/-- Rows 354728 to 354735. -/
theorem rows053 : run test 354728 8 = true := by decide +kernel
/-- Rows 354736 to 354743. -/
theorem rows054 : run test 354736 8 = true := by decide +kernel
/-- Rows 354744 to 354751. -/
theorem rows055 : run test 354744 8 = true := by decide +kernel
/-- Rows 354752 to 354759. -/
theorem rows056 : run test 354752 8 = true := by decide +kernel
/-- Rows 354760 to 354767. -/
theorem rows057 : run test 354760 8 = true := by decide +kernel
/-- Rows 354768 to 354775. -/
theorem rows058 : run test 354768 8 = true := by decide +kernel
/-- Rows 354776 to 354783. -/
theorem rows059 : run test 354776 8 = true := by decide +kernel
/-- Rows 354784 to 354791. -/
theorem rows060 : run test 354784 8 = true := by decide +kernel
/-- Rows 354792 to 354799. -/
theorem rows061 : run test 354792 8 = true := by decide +kernel
/-- Rows 354800 to 354807. -/
theorem rows062 : run test 354800 8 = true := by decide +kernel
/-- Rows 354808 to 354815. -/
theorem rows063 : run test 354808 8 = true := by decide +kernel
/-- Rows 354816 to 354823. -/
theorem rows064 : run test 354816 8 = true := by decide +kernel
/-- Rows 354824 to 354831. -/
theorem rows065 : run test 354824 8 = true := by decide +kernel
/-- Rows 354832 to 354839. -/
theorem rows066 : run test 354832 8 = true := by decide +kernel
/-- Rows 354840 to 354847. -/
theorem rows067 : run test 354840 8 = true := by decide +kernel
/-- Rows 354848 to 354855. -/
theorem rows068 : run test 354848 8 = true := by decide +kernel
/-- Rows 354856 to 354863. -/
theorem rows069 : run test 354856 8 = true := by decide +kernel
/-- Rows 354864 to 354871. -/
theorem rows070 : run test 354864 8 = true := by decide +kernel
/-- Rows 354872 to 354879. -/
theorem rows071 : run test 354872 8 = true := by decide +kernel
/-- Rows 354880 to 354887. -/
theorem rows072 : run test 354880 8 = true := by decide +kernel
/-- Rows 354888 to 354895. -/
theorem rows073 : run test 354888 8 = true := by decide +kernel
/-- Rows 354896 to 354903. -/
theorem rows074 : run test 354896 8 = true := by decide +kernel
/-- Rows 354904 to 354911. -/
theorem rows075 : run test 354904 8 = true := by decide +kernel
/-- Rows 354912 to 354919. -/
theorem rows076 : run test 354912 8 = true := by decide +kernel
/-- Rows 354920 to 354927. -/
theorem rows077 : run test 354920 8 = true := by decide +kernel
/-- Rows 354928 to 354935. -/
theorem rows078 : run test 354928 8 = true := by decide +kernel
/-- Rows 354936 to 354943. -/
theorem rows079 : run test 354936 8 = true := by decide +kernel
/-- Rows 354944 to 354951. -/
theorem rows080 : run test 354944 8 = true := by decide +kernel
/-- Rows 354952 to 354959. -/
theorem rows081 : run test 354952 8 = true := by decide +kernel
/-- Rows 354960 to 354967. -/
theorem rows082 : run test 354960 8 = true := by decide +kernel
/-- Rows 354968 to 354975. -/
theorem rows083 : run test 354968 8 = true := by decide +kernel
/-- Rows 354976 to 354983. -/
theorem rows084 : run test 354976 8 = true := by decide +kernel
/-- Rows 354984 to 354991. -/
theorem rows085 : run test 354984 8 = true := by decide +kernel
/-- Rows 354992 to 354999. -/
theorem rows086 : run test 354992 8 = true := by decide +kernel
/-- Rows 355000 to 355007. -/
theorem rows087 : run test 355000 8 = true := by decide +kernel
/-- Rows 355008 to 355015. -/
theorem rows088 : run test 355008 8 = true := by decide +kernel
/-- Rows 355016 to 355023. -/
theorem rows089 : run test 355016 8 = true := by decide +kernel
/-- Rows 355024 to 355031. -/
theorem rows090 : run test 355024 8 = true := by decide +kernel
/-- Rows 355032 to 355039. -/
theorem rows091 : run test 355032 8 = true := by decide +kernel
/-- Rows 355040 to 355047. -/
theorem rows092 : run test 355040 8 = true := by decide +kernel
/-- Rows 355048 to 355055. -/
theorem rows093 : run test 355048 8 = true := by decide +kernel
/-- Rows 355056 to 355063. -/
theorem rows094 : run test 355056 8 = true := by decide +kernel
/-- Rows 355064 to 355071. -/
theorem rows095 : run test 355064 8 = true := by decide +kernel
/-- Rows 355072 to 355079. -/
theorem rows096 : run test 355072 8 = true := by decide +kernel
/-- Rows 355080 to 355087. -/
theorem rows097 : run test 355080 8 = true := by decide +kernel
/-- Rows 355088 to 355095. -/
theorem rows098 : run test 355088 8 = true := by decide +kernel
/-- Rows 355096 to 355103. -/
theorem rows099 : run test 355096 8 = true := by decide +kernel
/-- Rows 355104 to 355111. -/
theorem rows100 : run test 355104 8 = true := by decide +kernel
/-- Rows 355112 to 355119. -/
theorem rows101 : run test 355112 8 = true := by decide +kernel
/-- Rows 355120 to 355127. -/
theorem rows102 : run test 355120 8 = true := by decide +kernel
/-- Rows 355128 to 355135. -/
theorem rows103 : run test 355128 8 = true := by decide +kernel
/-- Rows 355136 to 355143. -/
theorem rows104 : run test 355136 8 = true := by decide +kernel
/-- Rows 355144 to 355151. -/
theorem rows105 : run test 355144 8 = true := by decide +kernel
/-- Rows 355152 to 355159. -/
theorem rows106 : run test 355152 8 = true := by decide +kernel
/-- Rows 355160 to 355167. -/
theorem rows107 : run test 355160 8 = true := by decide +kernel
/-- Rows 355168 to 355175. -/
theorem rows108 : run test 355168 8 = true := by decide +kernel
/-- Rows 355176 to 355183. -/
theorem rows109 : run test 355176 8 = true := by decide +kernel
/-- Rows 355184 to 355191. -/
theorem rows110 : run test 355184 8 = true := by decide +kernel
/-- Rows 355192 to 355199. -/
theorem rows111 : run test 355192 8 = true := by decide +kernel
/-- Rows 355200 to 355207. -/
theorem rows112 : run test 355200 8 = true := by decide +kernel
/-- Rows 355208 to 355215. -/
theorem rows113 : run test 355208 8 = true := by decide +kernel
/-- Rows 355216 to 355223. -/
theorem rows114 : run test 355216 8 = true := by decide +kernel
/-- Rows 355224 to 355231. -/
theorem rows115 : run test 355224 8 = true := by decide +kernel
/-- Rows 355232 to 355239. -/
theorem rows116 : run test 355232 8 = true := by decide +kernel
/-- Rows 355240 to 355247. -/
theorem rows117 : run test 355240 8 = true := by decide +kernel
/-- Rows 355248 to 355255. -/
theorem rows118 : run test 355248 8 = true := by decide +kernel
/-- Rows 355256 to 355263. -/
theorem rows119 : run test 355256 8 = true := by decide +kernel
/-- Rows 355264 to 355271. -/
theorem rows120 : run test 355264 8 = true := by decide +kernel
/-- Rows 355272 to 355279. -/
theorem rows121 : run test 355272 8 = true := by decide +kernel
/-- Rows 355280 to 355287. -/
theorem rows122 : run test 355280 8 = true := by decide +kernel
/-- Rows 355288 to 355295. -/
theorem rows123 : run test 355288 8 = true := by decide +kernel
/-- Rows 355296 to 355303. -/
theorem rows124 : run test 355296 8 = true := by decide +kernel
/-- Rows 355304 to 355311. -/
theorem rows125 : run test 355304 8 = true := by decide +kernel
/-- Rows 355312 to 355319. -/
theorem rows126 : run test 355312 8 = true := by decide +kernel
/-- Rows 355320 to 355327. -/
theorem rows127 : run test 355320 8 = true := by decide +kernel

/-- Rows 354304 to 354431 pass. -/
theorem upto0016 : Upto test 354304 128 :=
  Upto.nil (p := test) (a := 354304) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 354304 to 354559 pass. -/
theorem upto0032 : Upto test 354304 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 354304 to 354687 pass. -/
theorem upto0048 : Upto test 354304 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 354304 to 354815 pass. -/
theorem upto0064 : Upto test 354304 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 354304 to 354943 pass. -/
theorem upto0080 : Upto test 354304 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 354304 to 355071 pass. -/
theorem upto0096 : Upto test 354304 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 354304 to 355199 pass. -/
theorem upto0112 : Upto test 354304 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 354304 to 355327 pass. -/
theorem rows : Upto test 354304 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part346
