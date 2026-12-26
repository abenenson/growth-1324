import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Records.Part014
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Blocks.Part015
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part166
import Growth1324.Upper.Data.Rows.Outputs.Part167
import Growth1324.Upper.Data.Rows.Outputs.Part168
import Growth1324.Upper.Data.Rows.Outputs.Part169
import Growth1324.Upper.Data.Rows.Outputs.Part170
import Growth1324.Upper.Data.Rows.Outputs.Part171
import Growth1324.Upper.Data.Rows.Outputs.Part199

/-! Rows 364544 to 365567 of the row test, window 356 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part356` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part356
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[1060,1061,1066,1067,1068,1069,1070,1071,1072,1073,1074,1075,1077,
    1078,1079,1080,1081,1082,1094,1095,1096,1097,1098,1099,1100,1101,1102,1103,1417,1418,1419,1420,1423,1424,1425,
    1426,1427],[356],[132,133,134,135,136,137,177,178],[12995,12996,12998,13024,13025,13026,13027,13028,13029,13030,
    13031,13032,13033,13035,13036,13037,13039,13041,13044,13045,13046,13047,13048,13050,13051,13052,13053,13057,13059,
    13061,13062,13063,13065,13066,13067,13068,13069,13072,13074,13078,13079,13080,13081,13082,13083,13085,13087,13096,
    13098,13099,13100,13101,13102,13104,13105,13106,13107,13108,13109,13111,13112,13113,13117,13118,13119,13120,13121,
    13122,13124,13125,13126,13258,13259,13260,13261,13262,13263,13264,13265,13266,13267,13268,13269,13270,13271,13272,
    13273,13274,13275,13276,13277,13278,13279,13280,13281,13282,13283,13284,13285,13286,13287,13288,13289,13290,13291,
    13292,13293,13294,13295,13296,13297,13298,13299,13300,13301,13302,13303,13304,13305,13306,13307,13308,13309,13310,
    13311,13312,13313,13314,13315,13316,13317,13318,13319,13320,13321,13322,13323,13324,13325,13326,13327,13328,13329,
    13330,13331,13332,13333,13334,13335,13336,13337,13338,13339,13340,13341,13342,13343,13344,13345,13346,13347,13349,
    13350,13351,13352,15537,15538,15541,15542,15543,15544,15545,15546,15547,15548,15549,15550,15551,15552,15553,15554,
    15555,15575,15576,15577,15578,15579,15580,15581,15582,15583,15584,15585,15586,15587,15588,15589,15590,15591,15592,
    15593,15594,15595,15596],[132,133,134,135,136,137,178],[856,858,859,860,861,862,863,864,865,866,867,868,897,898,
    899,900,901,902,903,904,905,906,1120],[98,99,100,101],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1094 (.fork 1073 (.fork 1068 (.fork 1066 (.fork 1061 (.fork 1060 (.one 1060
    Edges.chunk01060) (.one 1061 Edges.chunk01061)) (.one 1066 Edges.chunk01066)) (.fork 1067 (.one 1067
    Edges.chunk01067) (.one 1068 Edges.chunk01068))) (.fork 1071 (.fork 1070 (.fork 1069 (.one 1069 Edges.chunk01069)
    (.one 1070 Edges.chunk01070)) (.one 1071 Edges.chunk01071)) (.fork 1072 (.one 1072 Edges.chunk01072) (.one 1073
    Edges.chunk01073)))) (.fork 1079 (.fork 1077 (.fork 1075 (.fork 1074 (.one 1074 Edges.chunk01074) (.one 1075
    Edges.chunk01075)) (.one 1077 Edges.chunk01077)) (.fork 1078 (.one 1078 Edges.chunk01078) (.one 1079
    Edges.chunk01079))) (.fork 1081 (.fork 1080 (.one 1080 Edges.chunk01080) (.one 1081 Edges.chunk01081))
    (.fork 1082 (.one 1082 Edges.chunk01082) (.one 1094 Edges.chunk01094))))) (.fork 1103 (.fork 1099 (.fork 1097
    (.fork 1096 (.fork 1095 (.one 1095 Edges.chunk01095) (.one 1096 Edges.chunk01096)) (.one 1097 Edges.chunk01097))
    (.fork 1098 (.one 1098 Edges.chunk01098) (.one 1099 Edges.chunk01099))) (.fork 1101 (.fork 1100 (.one 1100
    Edges.chunk01100) (.one 1101 Edges.chunk01101)) (.fork 1102 (.one 1102 Edges.chunk01102) (.one 1103
    Edges.chunk01103)))) (.fork 1423 (.fork 1419 (.fork 1418 (.fork 1417 (.one 1417 Edges.chunk01417) (.one 1418
    Edges.chunk01418)) (.one 1419 Edges.chunk01419)) (.fork 1420 (.one 1420 Edges.chunk01420) (.one 1423
    Edges.chunk01423))) (.fork 1425 (.fork 1424 (.one 1424 Edges.chunk01424) (.one 1425 Edges.chunk01425))
    (.fork 1426 (.one 1426 Edges.chunk01426) (.one 1427 Edges.chunk01427))))))
  gauge := ChunkTree.get (.one 356 Gauges.chunk00356)
  start := ChunkTree.get (.fork 135 (.fork 133 (.fork 132 (.one 132 OutputStarts.chunk00132) (.one 133
    OutputStarts.chunk00133)) (.fork 134 (.one 134 OutputStarts.chunk00134) (.one 135 OutputStarts.chunk00135)))
    (.fork 137 (.fork 136 (.one 136 OutputStarts.chunk00136) (.one 137 OutputStarts.chunk00137)) (.fork 177 (.one 177
    OutputStarts.chunk00177) (.one 178 OutputStarts.chunk00178))))
  out := ChunkTree.get (.fork 13288 (.fork 13100 (.fork 13052 (.fork 13033 (.fork 13027 (.fork 13024 (.fork 12996
    (.fork 12995 (.one 12995 Outputs.chunk12995) (.one 12996 Outputs.chunk12996)) (.fork 12998 (.one 12998
    Outputs.chunk12998) (.one 13024 Outputs.chunk13024))) (.fork 13026 (.fork 13025 (.one 13025 Outputs.chunk13025)
    (.one 13026 Outputs.chunk13026)) (.one 13027 Outputs.chunk13027))) (.fork 13030 (.fork 13029 (.fork 13028
    (.one 13028 Outputs.chunk13028) (.one 13029 Outputs.chunk13029)) (.one 13030 Outputs.chunk13030)) (.fork 13032
    (.fork 13031 (.one 13031 Outputs.chunk13031) (.one 13032 Outputs.chunk13032)) (.one 13033 Outputs.chunk13033))))
    (.fork 13045 (.fork 13039 (.fork 13036 (.fork 13035 (.one 13035 Outputs.chunk13035) (.one 13036
    Outputs.chunk13036)) (.fork 13037 (.one 13037 Outputs.chunk13037) (.one 13039 Outputs.chunk13039))) (.fork 13044
    (.fork 13041 (.one 13041 Outputs.chunk13041) (.one 13044 Outputs.chunk13044)) (.one 13045 Outputs.chunk13045)))
    (.fork 13048 (.fork 13047 (.fork 13046 (.one 13046 Outputs.chunk13046) (.one 13047 Outputs.chunk13047))
    (.one 13048 Outputs.chunk13048)) (.fork 13051 (.fork 13050 (.one 13050 Outputs.chunk13050) (.one 13051
    Outputs.chunk13051)) (.one 13052 Outputs.chunk13052))))) (.fork 13074 (.fork 13065 (.fork 13061 (.fork 13057
    (.fork 13053 (.one 13053 Outputs.chunk13053) (.one 13057 Outputs.chunk13057)) (.fork 13059 (.one 13059
    Outputs.chunk13059) (.one 13061 Outputs.chunk13061))) (.fork 13063 (.fork 13062 (.one 13062 Outputs.chunk13062)
    (.one 13063 Outputs.chunk13063)) (.one 13065 Outputs.chunk13065))) (.fork 13068 (.fork 13067 (.fork 13066
    (.one 13066 Outputs.chunk13066) (.one 13067 Outputs.chunk13067)) (.one 13068 Outputs.chunk13068)) (.fork 13072
    (.fork 13069 (.one 13069 Outputs.chunk13069) (.one 13072 Outputs.chunk13072)) (.one 13074 Outputs.chunk13074))))
    (.fork 13083 (.fork 13080 (.fork 13079 (.fork 13078 (.one 13078 Outputs.chunk13078) (.one 13079
    Outputs.chunk13079)) (.one 13080 Outputs.chunk13080)) (.fork 13082 (.fork 13081 (.one 13081 Outputs.chunk13081)
    (.one 13082 Outputs.chunk13082)) (.one 13083 Outputs.chunk13083))) (.fork 13096 (.fork 13087 (.fork 13085
    (.one 13085 Outputs.chunk13085) (.one 13087 Outputs.chunk13087)) (.one 13096 Outputs.chunk13096)) (.fork 13099
    (.fork 13098 (.one 13098 Outputs.chunk13098) (.one 13099 Outputs.chunk13099)) (.one 13100
    Outputs.chunk13100)))))) (.fork 13263 (.fork 13118 (.fork 13108 (.fork 13105 (.fork 13102 (.fork 13101
    (.one 13101 Outputs.chunk13101) (.one 13102 Outputs.chunk13102)) (.fork 13104 (.one 13104 Outputs.chunk13104)
    (.one 13105 Outputs.chunk13105))) (.fork 13107 (.fork 13106 (.one 13106 Outputs.chunk13106) (.one 13107
    Outputs.chunk13107)) (.one 13108 Outputs.chunk13108))) (.fork 13112 (.fork 13111 (.fork 13109 (.one 13109
    Outputs.chunk13109) (.one 13111 Outputs.chunk13111)) (.one 13112 Outputs.chunk13112)) (.fork 13117 (.fork 13113
    (.one 13113 Outputs.chunk13113) (.one 13117 Outputs.chunk13117)) (.one 13118 Outputs.chunk13118)))) (.fork 13126
    (.fork 13122 (.fork 13120 (.fork 13119 (.one 13119 Outputs.chunk13119) (.one 13120 Outputs.chunk13120))
    (.fork 13121 (.one 13121 Outputs.chunk13121) (.one 13122 Outputs.chunk13122))) (.fork 13125 (.fork 13124
    (.one 13124 Outputs.chunk13124) (.one 13125 Outputs.chunk13125)) (.one 13126 Outputs.chunk13126))) (.fork 13260
    (.fork 13259 (.fork 13258 (.one 13258 Outputs.chunk13258) (.one 13259 Outputs.chunk13259)) (.one 13260
    Outputs.chunk13260)) (.fork 13262 (.fork 13261 (.one 13261 Outputs.chunk13261) (.one 13262 Outputs.chunk13262))
    (.one 13263 Outputs.chunk13263))))) (.fork 13276 (.fork 13270 (.fork 13267 (.fork 13265 (.fork 13264 (.one 13264
    Outputs.chunk13264) (.one 13265 Outputs.chunk13265)) (.fork 13266 (.one 13266 Outputs.chunk13266) (.one 13267
    Outputs.chunk13267))) (.fork 13269 (.fork 13268 (.one 13268 Outputs.chunk13268) (.one 13269 Outputs.chunk13269))
    (.one 13270 Outputs.chunk13270))) (.fork 13273 (.fork 13272 (.fork 13271 (.one 13271 Outputs.chunk13271)
    (.one 13272 Outputs.chunk13272)) (.one 13273 Outputs.chunk13273)) (.fork 13275 (.fork 13274 (.one 13274
    Outputs.chunk13274) (.one 13275 Outputs.chunk13275)) (.one 13276 Outputs.chunk13276)))) (.fork 13282 (.fork 13279
    (.fork 13278 (.fork 13277 (.one 13277 Outputs.chunk13277) (.one 13278 Outputs.chunk13278)) (.one 13279
    Outputs.chunk13279)) (.fork 13281 (.fork 13280 (.one 13280 Outputs.chunk13280) (.one 13281 Outputs.chunk13281))
    (.one 13282 Outputs.chunk13282))) (.fork 13285 (.fork 13284 (.fork 13283 (.one 13283 Outputs.chunk13283)
    (.one 13284 Outputs.chunk13284)) (.one 13285 Outputs.chunk13285)) (.fork 13287 (.fork 13286 (.one 13286
    Outputs.chunk13286) (.one 13287 Outputs.chunk13287)) (.one 13288 Outputs.chunk13288))))))) (.fork 13339
    (.fork 13314 (.fork 13301 (.fork 13295 (.fork 13292 (.fork 13290 (.fork 13289 (.one 13289 Outputs.chunk13289)
    (.one 13290 Outputs.chunk13290)) (.fork 13291 (.one 13291 Outputs.chunk13291) (.one 13292 Outputs.chunk13292)))
    (.fork 13294 (.fork 13293 (.one 13293 Outputs.chunk13293) (.one 13294 Outputs.chunk13294)) (.one 13295
    Outputs.chunk13295))) (.fork 13298 (.fork 13297 (.fork 13296 (.one 13296 Outputs.chunk13296) (.one 13297
    Outputs.chunk13297)) (.one 13298 Outputs.chunk13298)) (.fork 13300 (.fork 13299 (.one 13299 Outputs.chunk13299)
    (.one 13300 Outputs.chunk13300)) (.one 13301 Outputs.chunk13301)))) (.fork 13308 (.fork 13305 (.fork 13303
    (.fork 13302 (.one 13302 Outputs.chunk13302) (.one 13303 Outputs.chunk13303)) (.fork 13304 (.one 13304
    Outputs.chunk13304) (.one 13305 Outputs.chunk13305))) (.fork 13307 (.fork 13306 (.one 13306 Outputs.chunk13306)
    (.one 13307 Outputs.chunk13307)) (.one 13308 Outputs.chunk13308))) (.fork 13311 (.fork 13310 (.fork 13309
    (.one 13309 Outputs.chunk13309) (.one 13310 Outputs.chunk13310)) (.one 13311 Outputs.chunk13311)) (.fork 13313
    (.fork 13312 (.one 13312 Outputs.chunk13312) (.one 13313 Outputs.chunk13313)) (.one 13314 Outputs.chunk13314)))))
    (.fork 13327 (.fork 13321 (.fork 13318 (.fork 13316 (.fork 13315 (.one 13315 Outputs.chunk13315) (.one 13316
    Outputs.chunk13316)) (.fork 13317 (.one 13317 Outputs.chunk13317) (.one 13318 Outputs.chunk13318))) (.fork 13320
    (.fork 13319 (.one 13319 Outputs.chunk13319) (.one 13320 Outputs.chunk13320)) (.one 13321 Outputs.chunk13321)))
    (.fork 13324 (.fork 13323 (.fork 13322 (.one 13322 Outputs.chunk13322) (.one 13323 Outputs.chunk13323))
    (.one 13324 Outputs.chunk13324)) (.fork 13326 (.fork 13325 (.one 13325 Outputs.chunk13325) (.one 13326
    Outputs.chunk13326)) (.one 13327 Outputs.chunk13327)))) (.fork 13333 (.fork 13330 (.fork 13329 (.fork 13328
    (.one 13328 Outputs.chunk13328) (.one 13329 Outputs.chunk13329)) (.one 13330 Outputs.chunk13330)) (.fork 13332
    (.fork 13331 (.one 13331 Outputs.chunk13331) (.one 13332 Outputs.chunk13332)) (.one 13333 Outputs.chunk13333)))
    (.fork 13336 (.fork 13335 (.fork 13334 (.one 13334 Outputs.chunk13334) (.one 13335 Outputs.chunk13335))
    (.one 13336 Outputs.chunk13336)) (.fork 13338 (.fork 13337 (.one 13337 Outputs.chunk13337) (.one 13338
    Outputs.chunk13338)) (.one 13339 Outputs.chunk13339)))))) (.fork 15552 (.fork 15537 (.fork 13346 (.fork 13343
    (.fork 13341 (.fork 13340 (.one 13340 Outputs.chunk13340) (.one 13341 Outputs.chunk13341)) (.fork 13342
    (.one 13342 Outputs.chunk13342) (.one 13343 Outputs.chunk13343))) (.fork 13345 (.fork 13344 (.one 13344
    Outputs.chunk13344) (.one 13345 Outputs.chunk13345)) (.one 13346 Outputs.chunk13346))) (.fork 13350 (.fork 13349
    (.fork 13347 (.one 13347 Outputs.chunk13347) (.one 13349 Outputs.chunk13349)) (.one 13350 Outputs.chunk13350))
    (.fork 13352 (.fork 13351 (.one 13351 Outputs.chunk13351) (.one 13352 Outputs.chunk13352)) (.one 15537
    Outputs.chunk15537)))) (.fork 15546 (.fork 15543 (.fork 15541 (.fork 15538 (.one 15538 Outputs.chunk15538)
    (.one 15541 Outputs.chunk15541)) (.fork 15542 (.one 15542 Outputs.chunk15542) (.one 15543 Outputs.chunk15543)))
    (.fork 15545 (.fork 15544 (.one 15544 Outputs.chunk15544) (.one 15545 Outputs.chunk15545)) (.one 15546
    Outputs.chunk15546))) (.fork 15549 (.fork 15548 (.fork 15547 (.one 15547 Outputs.chunk15547) (.one 15548
    Outputs.chunk15548)) (.one 15549 Outputs.chunk15549)) (.fork 15551 (.fork 15550 (.one 15550 Outputs.chunk15550)
    (.one 15551 Outputs.chunk15551)) (.one 15552 Outputs.chunk15552))))) (.fork 15584 (.fork 15578 (.fork 15575
    (.fork 15554 (.fork 15553 (.one 15553 Outputs.chunk15553) (.one 15554 Outputs.chunk15554)) (.fork 15555
    (.one 15555 Outputs.chunk15555) (.one 15575 Outputs.chunk15575))) (.fork 15577 (.fork 15576 (.one 15576
    Outputs.chunk15576) (.one 15577 Outputs.chunk15577)) (.one 15578 Outputs.chunk15578))) (.fork 15581 (.fork 15580
    (.fork 15579 (.one 15579 Outputs.chunk15579) (.one 15580 Outputs.chunk15580)) (.one 15581 Outputs.chunk15581))
    (.fork 15583 (.fork 15582 (.one 15582 Outputs.chunk15582) (.one 15583 Outputs.chunk15583)) (.one 15584
    Outputs.chunk15584)))) (.fork 15590 (.fork 15587 (.fork 15586 (.fork 15585 (.one 15585 Outputs.chunk15585)
    (.one 15586 Outputs.chunk15586)) (.one 15587 Outputs.chunk15587)) (.fork 15589 (.fork 15588 (.one 15588
    Outputs.chunk15588) (.one 15589 Outputs.chunk15589)) (.one 15590 Outputs.chunk15590))) (.fork 15593 (.fork 15592
    (.fork 15591 (.one 15591 Outputs.chunk15591) (.one 15592 Outputs.chunk15592)) (.one 15593 Outputs.chunk15593))
    (.fork 15595 (.fork 15594 (.one 15594 Outputs.chunk15594) (.one 15595 Outputs.chunk15595)) (.one 15596
    Outputs.chunk15596))))))))
  cstart := ChunkTree.get (.fork 135 (.fork 133 (.fork 132 (.one 132 CopyStarts.chunk00132) (.one 133
    CopyStarts.chunk00133)) (.fork 134 (.one 134 CopyStarts.chunk00134) (.one 135 CopyStarts.chunk00135))) (.fork 137
    (.fork 136 (.one 136 CopyStarts.chunk00136) (.one 137 CopyStarts.chunk00137)) (.one 178 CopyStarts.chunk00178)))
  copy := ChunkTree.get (.fork 868 (.fork 862 (.fork 859 (.fork 858 (.fork 856 (.one 856 Copies.chunk00856) (.one 858
    Copies.chunk00858)) (.one 859 Copies.chunk00859)) (.fork 861 (.fork 860 (.one 860 Copies.chunk00860) (.one 861
    Copies.chunk00861)) (.one 862 Copies.chunk00862))) (.fork 865 (.fork 864 (.fork 863 (.one 863 Copies.chunk00863)
    (.one 864 Copies.chunk00864)) (.one 865 Copies.chunk00865)) (.fork 867 (.fork 866 (.one 866 Copies.chunk00866)
    (.one 867 Copies.chunk00867)) (.one 868 Copies.chunk00868)))) (.fork 902 (.fork 899 (.fork 898 (.fork 897
    (.one 897 Copies.chunk00897) (.one 898 Copies.chunk00898)) (.one 899 Copies.chunk00899)) (.fork 901 (.fork 900
    (.one 900 Copies.chunk00900) (.one 901 Copies.chunk00901)) (.one 902 Copies.chunk00902))) (.fork 905 (.fork 904
    (.fork 903 (.one 903 Copies.chunk00903) (.one 904 Copies.chunk00904)) (.one 905 Copies.chunk00905)) (.fork 906
    (.one 906 Copies.chunk00906) (.one 1120 Copies.chunk01120)))))
  label := ChunkTree.get (.fork 99 (.fork 98 (.one 98 Labels.chunk00098) (.one 99 Labels.chunk00099)) (.fork 100
    (.one 100 Labels.chunk00100) (.one 101 Labels.chunk00101)))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 364544 to 364551. -/
theorem rows000 : run test 364544 8 = true := by decide +kernel
/-- Rows 364552 to 364559. -/
theorem rows001 : run test 364552 8 = true := by decide +kernel
/-- Rows 364560 to 364567. -/
theorem rows002 : run test 364560 8 = true := by decide +kernel
/-- Rows 364568 to 364575. -/
theorem rows003 : run test 364568 8 = true := by decide +kernel
/-- Rows 364576 to 364583. -/
theorem rows004 : run test 364576 8 = true := by decide +kernel
/-- Rows 364584 to 364591. -/
theorem rows005 : run test 364584 8 = true := by decide +kernel
/-- Rows 364592 to 364599. -/
theorem rows006 : run test 364592 8 = true := by decide +kernel
/-- Rows 364600 to 364607. -/
theorem rows007 : run test 364600 8 = true := by decide +kernel
/-- Rows 364608 to 364615. -/
theorem rows008 : run test 364608 8 = true := by decide +kernel
/-- Rows 364616 to 364623. -/
theorem rows009 : run test 364616 8 = true := by decide +kernel
/-- Rows 364624 to 364631. -/
theorem rows010 : run test 364624 8 = true := by decide +kernel
/-- Rows 364632 to 364639. -/
theorem rows011 : run test 364632 8 = true := by decide +kernel
/-- Rows 364640 to 364647. -/
theorem rows012 : run test 364640 8 = true := by decide +kernel
/-- Rows 364648 to 364655. -/
theorem rows013 : run test 364648 8 = true := by decide +kernel
/-- Rows 364656 to 364663. -/
theorem rows014 : run test 364656 8 = true := by decide +kernel
/-- Rows 364664 to 364671. -/
theorem rows015 : run test 364664 8 = true := by decide +kernel
/-- Rows 364672 to 364679. -/
theorem rows016 : run test 364672 8 = true := by decide +kernel
/-- Rows 364680 to 364687. -/
theorem rows017 : run test 364680 8 = true := by decide +kernel
/-- Rows 364688 to 364695. -/
theorem rows018 : run test 364688 8 = true := by decide +kernel
/-- Rows 364696 to 364703. -/
theorem rows019 : run test 364696 8 = true := by decide +kernel
/-- Rows 364704 to 364711. -/
theorem rows020 : run test 364704 8 = true := by decide +kernel
/-- Rows 364712 to 364719. -/
theorem rows021 : run test 364712 8 = true := by decide +kernel
/-- Rows 364720 to 364727. -/
theorem rows022 : run test 364720 8 = true := by decide +kernel
/-- Rows 364728 to 364735. -/
theorem rows023 : run test 364728 8 = true := by decide +kernel
/-- Rows 364736 to 364743. -/
theorem rows024 : run test 364736 8 = true := by decide +kernel
/-- Rows 364744 to 364751. -/
theorem rows025 : run test 364744 8 = true := by decide +kernel
/-- Rows 364752 to 364759. -/
theorem rows026 : run test 364752 8 = true := by decide +kernel
/-- Rows 364760 to 364767. -/
theorem rows027 : run test 364760 8 = true := by decide +kernel
/-- Rows 364768 to 364775. -/
theorem rows028 : run test 364768 8 = true := by decide +kernel
/-- Rows 364776 to 364783. -/
theorem rows029 : run test 364776 8 = true := by decide +kernel
/-- Rows 364784 to 364791. -/
theorem rows030 : run test 364784 8 = true := by decide +kernel
/-- Rows 364792 to 364799. -/
theorem rows031 : run test 364792 8 = true := by decide +kernel
/-- Rows 364800 to 364807. -/
theorem rows032 : run test 364800 8 = true := by decide +kernel
/-- Rows 364808 to 364815. -/
theorem rows033 : run test 364808 8 = true := by decide +kernel
/-- Rows 364816 to 364823. -/
theorem rows034 : run test 364816 8 = true := by decide +kernel
/-- Rows 364824 to 364831. -/
theorem rows035 : run test 364824 8 = true := by decide +kernel
/-- Rows 364832 to 364839. -/
theorem rows036 : run test 364832 8 = true := by decide +kernel
/-- Rows 364840 to 364847. -/
theorem rows037 : run test 364840 8 = true := by decide +kernel
/-- Rows 364848 to 364855. -/
theorem rows038 : run test 364848 8 = true := by decide +kernel
/-- Rows 364856 to 364863. -/
theorem rows039 : run test 364856 8 = true := by decide +kernel
/-- Rows 364864 to 364871. -/
theorem rows040 : run test 364864 8 = true := by decide +kernel
/-- Rows 364872 to 364879. -/
theorem rows041 : run test 364872 8 = true := by decide +kernel
/-- Rows 364880 to 364887. -/
theorem rows042 : run test 364880 8 = true := by decide +kernel
/-- Rows 364888 to 364895. -/
theorem rows043 : run test 364888 8 = true := by decide +kernel
/-- Rows 364896 to 364903. -/
theorem rows044 : run test 364896 8 = true := by decide +kernel
/-- Rows 364904 to 364911. -/
theorem rows045 : run test 364904 8 = true := by decide +kernel
/-- Rows 364912 to 364919. -/
theorem rows046 : run test 364912 8 = true := by decide +kernel
/-- Rows 364920 to 364927. -/
theorem rows047 : run test 364920 8 = true := by decide +kernel
/-- Rows 364928 to 364935. -/
theorem rows048 : run test 364928 8 = true := by decide +kernel
/-- Rows 364936 to 364943. -/
theorem rows049 : run test 364936 8 = true := by decide +kernel
/-- Rows 364944 to 364951. -/
theorem rows050 : run test 364944 8 = true := by decide +kernel
/-- Rows 364952 to 364959. -/
theorem rows051 : run test 364952 8 = true := by decide +kernel
/-- Rows 364960 to 364967. -/
theorem rows052 : run test 364960 8 = true := by decide +kernel
/-- Rows 364968 to 364975. -/
theorem rows053 : run test 364968 8 = true := by decide +kernel
/-- Rows 364976 to 364983. -/
theorem rows054 : run test 364976 8 = true := by decide +kernel
/-- Rows 364984 to 364991. -/
theorem rows055 : run test 364984 8 = true := by decide +kernel
/-- Rows 364992 to 364999. -/
theorem rows056 : run test 364992 8 = true := by decide +kernel
/-- Rows 365000 to 365007. -/
theorem rows057 : run test 365000 8 = true := by decide +kernel
/-- Rows 365008 to 365015. -/
theorem rows058 : run test 365008 8 = true := by decide +kernel
/-- Rows 365016 to 365023. -/
theorem rows059 : run test 365016 8 = true := by decide +kernel
/-- Rows 365024 to 365031. -/
theorem rows060 : run test 365024 8 = true := by decide +kernel
/-- Rows 365032 to 365039. -/
theorem rows061 : run test 365032 8 = true := by decide +kernel
/-- Rows 365040 to 365047. -/
theorem rows062 : run test 365040 8 = true := by decide +kernel
/-- Rows 365048 to 365055. -/
theorem rows063 : run test 365048 8 = true := by decide +kernel
/-- Rows 365056 to 365063. -/
theorem rows064 : run test 365056 8 = true := by decide +kernel
/-- Rows 365064 to 365071. -/
theorem rows065 : run test 365064 8 = true := by decide +kernel
/-- Rows 365072 to 365079. -/
theorem rows066 : run test 365072 8 = true := by decide +kernel
/-- Rows 365080 to 365087. -/
theorem rows067 : run test 365080 8 = true := by decide +kernel
/-- Rows 365088 to 365095. -/
theorem rows068 : run test 365088 8 = true := by decide +kernel
/-- Rows 365096 to 365103. -/
theorem rows069 : run test 365096 8 = true := by decide +kernel
/-- Rows 365104 to 365111. -/
theorem rows070 : run test 365104 8 = true := by decide +kernel
/-- Rows 365112 to 365119. -/
theorem rows071 : run test 365112 8 = true := by decide +kernel
/-- Rows 365120 to 365127. -/
theorem rows072 : run test 365120 8 = true := by decide +kernel
/-- Rows 365128 to 365135. -/
theorem rows073 : run test 365128 8 = true := by decide +kernel
/-- Rows 365136 to 365143. -/
theorem rows074 : run test 365136 8 = true := by decide +kernel
/-- Rows 365144 to 365151. -/
theorem rows075 : run test 365144 8 = true := by decide +kernel
/-- Rows 365152 to 365159. -/
theorem rows076 : run test 365152 8 = true := by decide +kernel
/-- Rows 365160 to 365167. -/
theorem rows077 : run test 365160 8 = true := by decide +kernel
/-- Rows 365168 to 365175. -/
theorem rows078 : run test 365168 8 = true := by decide +kernel
/-- Rows 365176 to 365183. -/
theorem rows079 : run test 365176 8 = true := by decide +kernel
/-- Rows 365184 to 365191. -/
theorem rows080 : run test 365184 8 = true := by decide +kernel
/-- Rows 365192 to 365199. -/
theorem rows081 : run test 365192 8 = true := by decide +kernel
/-- Rows 365200 to 365207. -/
theorem rows082 : run test 365200 8 = true := by decide +kernel
/-- Rows 365208 to 365215. -/
theorem rows083 : run test 365208 8 = true := by decide +kernel
/-- Rows 365216 to 365223. -/
theorem rows084 : run test 365216 8 = true := by decide +kernel
/-- Rows 365224 to 365231. -/
theorem rows085 : run test 365224 8 = true := by decide +kernel
/-- Rows 365232 to 365239. -/
theorem rows086 : run test 365232 8 = true := by decide +kernel
/-- Rows 365240 to 365247. -/
theorem rows087 : run test 365240 8 = true := by decide +kernel
/-- Rows 365248 to 365255. -/
theorem rows088 : run test 365248 8 = true := by decide +kernel
/-- Rows 365256 to 365263. -/
theorem rows089 : run test 365256 8 = true := by decide +kernel
/-- Rows 365264 to 365271. -/
theorem rows090 : run test 365264 8 = true := by decide +kernel
/-- Rows 365272 to 365279. -/
theorem rows091 : run test 365272 8 = true := by decide +kernel
/-- Rows 365280 to 365287. -/
theorem rows092 : run test 365280 8 = true := by decide +kernel
/-- Rows 365288 to 365295. -/
theorem rows093 : run test 365288 8 = true := by decide +kernel
/-- Rows 365296 to 365303. -/
theorem rows094 : run test 365296 8 = true := by decide +kernel
/-- Rows 365304 to 365311. -/
theorem rows095 : run test 365304 8 = true := by decide +kernel
/-- Rows 365312 to 365319. -/
theorem rows096 : run test 365312 8 = true := by decide +kernel
/-- Rows 365320 to 365327. -/
theorem rows097 : run test 365320 8 = true := by decide +kernel
/-- Rows 365328 to 365335. -/
theorem rows098 : run test 365328 8 = true := by decide +kernel
/-- Rows 365336 to 365343. -/
theorem rows099 : run test 365336 8 = true := by decide +kernel
/-- Rows 365344 to 365351. -/
theorem rows100 : run test 365344 8 = true := by decide +kernel
/-- Rows 365352 to 365359. -/
theorem rows101 : run test 365352 8 = true := by decide +kernel
/-- Rows 365360 to 365367. -/
theorem rows102 : run test 365360 8 = true := by decide +kernel
/-- Rows 365368 to 365375. -/
theorem rows103 : run test 365368 8 = true := by decide +kernel
/-- Rows 365376 to 365383. -/
theorem rows104 : run test 365376 8 = true := by decide +kernel
/-- Rows 365384 to 365391. -/
theorem rows105 : run test 365384 8 = true := by decide +kernel
/-- Rows 365392 to 365399. -/
theorem rows106 : run test 365392 8 = true := by decide +kernel
/-- Rows 365400 to 365407. -/
theorem rows107 : run test 365400 8 = true := by decide +kernel
/-- Rows 365408 to 365415. -/
theorem rows108 : run test 365408 8 = true := by decide +kernel
/-- Rows 365416 to 365423. -/
theorem rows109 : run test 365416 8 = true := by decide +kernel
/-- Rows 365424 to 365431. -/
theorem rows110 : run test 365424 8 = true := by decide +kernel
/-- Rows 365432 to 365439. -/
theorem rows111 : run test 365432 8 = true := by decide +kernel
/-- Rows 365440 to 365447. -/
theorem rows112 : run test 365440 8 = true := by decide +kernel
/-- Rows 365448 to 365455. -/
theorem rows113 : run test 365448 8 = true := by decide +kernel
/-- Rows 365456 to 365463. -/
theorem rows114 : run test 365456 8 = true := by decide +kernel
/-- Rows 365464 to 365471. -/
theorem rows115 : run test 365464 8 = true := by decide +kernel
/-- Rows 365472 to 365479. -/
theorem rows116 : run test 365472 8 = true := by decide +kernel
/-- Rows 365480 to 365487. -/
theorem rows117 : run test 365480 8 = true := by decide +kernel
/-- Rows 365488 to 365495. -/
theorem rows118 : run test 365488 8 = true := by decide +kernel
/-- Rows 365496 to 365503. -/
theorem rows119 : run test 365496 8 = true := by decide +kernel
/-- Rows 365504 to 365511. -/
theorem rows120 : run test 365504 8 = true := by decide +kernel
/-- Rows 365512 to 365519. -/
theorem rows121 : run test 365512 8 = true := by decide +kernel
/-- Rows 365520 to 365527. -/
theorem rows122 : run test 365520 8 = true := by decide +kernel
/-- Rows 365528 to 365535. -/
theorem rows123 : run test 365528 8 = true := by decide +kernel
/-- Rows 365536 to 365543. -/
theorem rows124 : run test 365536 8 = true := by decide +kernel
/-- Rows 365544 to 365551. -/
theorem rows125 : run test 365544 8 = true := by decide +kernel
/-- Rows 365552 to 365559. -/
theorem rows126 : run test 365552 8 = true := by decide +kernel
/-- Rows 365560 to 365567. -/
theorem rows127 : run test 365560 8 = true := by decide +kernel

/-- Rows 364544 to 364671 pass. -/
theorem upto0016 : Upto test 364544 128 :=
  Upto.nil (p := test) (a := 364544) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 364544 to 364799 pass. -/
theorem upto0032 : Upto test 364544 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 364544 to 364927 pass. -/
theorem upto0048 : Upto test 364544 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 364544 to 365055 pass. -/
theorem upto0064 : Upto test 364544 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 364544 to 365183 pass. -/
theorem upto0080 : Upto test 364544 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 364544 to 365311 pass. -/
theorem upto0096 : Upto test 364544 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 364544 to 365439 pass. -/
theorem upto0112 : Upto test 364544 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 364544 to 365567 pass. -/
theorem rows : Upto test 364544 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part356
