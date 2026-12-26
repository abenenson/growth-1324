import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Labels.Values.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part040
import Growth1324.Upper.Data.Rows.Outputs.Part041
import Growth1324.Upper.Data.Rows.Outputs.Part166
import Growth1324.Upper.Data.Rows.Outputs.Part167
import Growth1324.Upper.Data.Rows.Outputs.Part168
import Growth1324.Upper.Data.Rows.Outputs.Part169
import Growth1324.Upper.Data.Rows.Outputs.Part170

/-! Rows 279552 to 280575 of the row test, window 273 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part273` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part273
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[294,295,296,297,298,1054,1055,1056,1057,1058,1059,1060,1061,1062,
    1063,1064,1066,1067,1068,1069,1070,1071,1072,1073,1074,1075,1077,1078,1079,1080,1081,1082,1091,1092,1093,1094,
    1095],[273],[36,37,131,132,133,134,135,136,137],[3130,3131,3136,3148,3149,3160,3161,3170,3171,3173,3176,3177,3178,
    3179,3180,3182,3183,3184,3185,3186,3187,3188,3189,3190,3196,3197,3202,3203,3207,3208,3218,3219,3229,3230,3232,
    3235,3236,3237,3238,3239,12957,12959,12961,12963,12964,12965,12966,12967,12968,12969,12970,12972,12973,12974,
    12975,12976,12977,12979,12980,12981,12985,12986,12987,12988,12989,12990,12991,12992,12994,12995,12996,12998,13000,
    13001,13002,13003,13007,13009,13010,13011,13013,13014,13015,13016,13024,13025,13026,13027,13028,13029,13030,13031,
    13032,13033,13035,13036,13037,13039,13041,13044,13046,13047,13048,13050,13051,13052,13053,13057,13059,13061,13062,
    13063,13065,13066,13067,13068,13069,13070,13072,13074,13078,13079,13080,13081,13082,13083,13085,13087,13096,13098,
    13099,13100,13101,13102,13104,13105,13106,13107,13108,13109,13111,13112,13113,13117,13118,13119,13120,13121,13122,
    13124,13125,13126,13235,13236,13237,13238,13239,13240,13241,13242,13243,13244,13245,13246,13247,13248,13249,13250,
    13251,13252,13253,13254,13255,13256,13257,13258,13259,13260,13261,13262,13263,13264,13265,13266,13267,13268,13269,
    13270,13271,13272,13273,13274,13275,13276],[36,37,131,132,133,134,135,136,137],[252,253,256,257,264,268,270,271,
    272,273,276,279,282,286,287,289,290,853,854,855,856,857,858,859,860,861,862,863,864,865,866,867,868,893,894,895,
    896,897,898],[43,44,45,98,101,104,105,107],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1068 (.fork 1058 (.fork 298 (.fork 296 (.fork 295 (.fork 294 (.one 294
    Edges.chunk00294) (.one 295 Edges.chunk00295)) (.one 296 Edges.chunk00296)) (.fork 297 (.one 297
    Edges.chunk00297) (.one 298 Edges.chunk00298))) (.fork 1056 (.fork 1055 (.fork 1054 (.one 1054 Edges.chunk01054)
    (.one 1055 Edges.chunk01055)) (.one 1056 Edges.chunk01056)) (.fork 1057 (.one 1057 Edges.chunk01057) (.one 1058
    Edges.chunk01058)))) (.fork 1063 (.fork 1061 (.fork 1060 (.fork 1059 (.one 1059 Edges.chunk01059) (.one 1060
    Edges.chunk01060)) (.one 1061 Edges.chunk01061)) (.fork 1062 (.one 1062 Edges.chunk01062) (.one 1063
    Edges.chunk01063))) (.fork 1066 (.fork 1064 (.one 1064 Edges.chunk01064) (.one 1066 Edges.chunk01066))
    (.fork 1067 (.one 1067 Edges.chunk01067) (.one 1068 Edges.chunk01068))))) (.fork 1078 (.fork 1073 (.fork 1071
    (.fork 1070 (.fork 1069 (.one 1069 Edges.chunk01069) (.one 1070 Edges.chunk01070)) (.one 1071 Edges.chunk01071))
    (.fork 1072 (.one 1072 Edges.chunk01072) (.one 1073 Edges.chunk01073))) (.fork 1075 (.fork 1074 (.one 1074
    Edges.chunk01074) (.one 1075 Edges.chunk01075)) (.fork 1077 (.one 1077 Edges.chunk01077) (.one 1078
    Edges.chunk01078)))) (.fork 1091 (.fork 1081 (.fork 1080 (.fork 1079 (.one 1079 Edges.chunk01079) (.one 1080
    Edges.chunk01080)) (.one 1081 Edges.chunk01081)) (.fork 1082 (.one 1082 Edges.chunk01082) (.one 1091
    Edges.chunk01091))) (.fork 1093 (.fork 1092 (.one 1092 Edges.chunk01092) (.one 1093 Edges.chunk01093))
    (.fork 1094 (.one 1094 Edges.chunk01094) (.one 1095 Edges.chunk01095))))))
  gauge := ChunkTree.get (.one 273 Gauges.chunk00273)
  start := ChunkTree.get (.fork 133 (.fork 131 (.fork 37 (.fork 36 (.one 36 OutputStarts.chunk00036) (.one 37
    OutputStarts.chunk00037)) (.one 131 OutputStarts.chunk00131)) (.fork 132 (.one 132 OutputStarts.chunk00132)
    (.one 133 OutputStarts.chunk00133))) (.fork 135 (.fork 134 (.one 134 OutputStarts.chunk00134) (.one 135
    OutputStarts.chunk00135)) (.fork 136 (.one 136 OutputStarts.chunk00136) (.one 137 OutputStarts.chunk00137))))
  out := ChunkTree.get (.fork 13037 (.fork 12968 (.fork 3196 (.fork 3178 (.fork 3161 (.fork 3148 (.fork 3131
    (.fork 3130 (.one 3130 Outputs.chunk03130) (.one 3131 Outputs.chunk03131)) (.fork 3136 (.one 3136
    Outputs.chunk03136) (.one 3148 Outputs.chunk03148))) (.fork 3160 (.fork 3149 (.one 3149 Outputs.chunk03149)
    (.one 3160 Outputs.chunk03160)) (.one 3161 Outputs.chunk03161))) (.fork 3173 (.fork 3171 (.fork 3170 (.one 3170
    Outputs.chunk03170) (.one 3171 Outputs.chunk03171)) (.one 3173 Outputs.chunk03173)) (.fork 3177 (.fork 3176
    (.one 3176 Outputs.chunk03176) (.one 3177 Outputs.chunk03177)) (.one 3178 Outputs.chunk03178)))) (.fork 3185
    (.fork 3182 (.fork 3180 (.fork 3179 (.one 3179 Outputs.chunk03179) (.one 3180 Outputs.chunk03180)) (.one 3182
    Outputs.chunk03182)) (.fork 3184 (.fork 3183 (.one 3183 Outputs.chunk03183) (.one 3184 Outputs.chunk03184))
    (.one 3185 Outputs.chunk03185))) (.fork 3188 (.fork 3187 (.fork 3186 (.one 3186 Outputs.chunk03186) (.one 3187
    Outputs.chunk03187)) (.one 3188 Outputs.chunk03188)) (.fork 3190 (.fork 3189 (.one 3189 Outputs.chunk03189)
    (.one 3190 Outputs.chunk03190)) (.one 3196 Outputs.chunk03196))))) (.fork 3236 (.fork 3218 (.fork 3203
    (.fork 3202 (.fork 3197 (.one 3197 Outputs.chunk03197) (.one 3202 Outputs.chunk03202)) (.one 3203
    Outputs.chunk03203)) (.fork 3208 (.fork 3207 (.one 3207 Outputs.chunk03207) (.one 3208 Outputs.chunk03208))
    (.one 3218 Outputs.chunk03218))) (.fork 3230 (.fork 3229 (.fork 3219 (.one 3219 Outputs.chunk03219) (.one 3229
    Outputs.chunk03229)) (.one 3230 Outputs.chunk03230)) (.fork 3235 (.fork 3232 (.one 3232 Outputs.chunk03232)
    (.one 3235 Outputs.chunk03235)) (.one 3236 Outputs.chunk03236)))) (.fork 12961 (.fork 3239 (.fork 3238
    (.fork 3237 (.one 3237 Outputs.chunk03237) (.one 3238 Outputs.chunk03238)) (.one 3239 Outputs.chunk03239))
    (.fork 12959 (.fork 12957 (.one 12957 Outputs.chunk12957) (.one 12959 Outputs.chunk12959)) (.one 12961
    Outputs.chunk12961))) (.fork 12965 (.fork 12964 (.fork 12963 (.one 12963 Outputs.chunk12963) (.one 12964
    Outputs.chunk12964)) (.one 12965 Outputs.chunk12965)) (.fork 12967 (.fork 12966 (.one 12966 Outputs.chunk12966)
    (.one 12967 Outputs.chunk12967)) (.one 12968 Outputs.chunk12968)))))) (.fork 13000 (.fork 12985 (.fork 12975
    (.fork 12972 (.fork 12970 (.fork 12969 (.one 12969 Outputs.chunk12969) (.one 12970 Outputs.chunk12970))
    (.one 12972 Outputs.chunk12972)) (.fork 12974 (.fork 12973 (.one 12973 Outputs.chunk12973) (.one 12974
    Outputs.chunk12974)) (.one 12975 Outputs.chunk12975))) (.fork 12979 (.fork 12977 (.fork 12976 (.one 12976
    Outputs.chunk12976) (.one 12977 Outputs.chunk12977)) (.one 12979 Outputs.chunk12979)) (.fork 12981 (.fork 12980
    (.one 12980 Outputs.chunk12980) (.one 12981 Outputs.chunk12981)) (.one 12985 Outputs.chunk12985)))) (.fork 12991
    (.fork 12988 (.fork 12987 (.fork 12986 (.one 12986 Outputs.chunk12986) (.one 12987 Outputs.chunk12987))
    (.one 12988 Outputs.chunk12988)) (.fork 12990 (.fork 12989 (.one 12989 Outputs.chunk12989) (.one 12990
    Outputs.chunk12990)) (.one 12991 Outputs.chunk12991))) (.fork 12995 (.fork 12994 (.fork 12992 (.one 12992
    Outputs.chunk12992) (.one 12994 Outputs.chunk12994)) (.one 12995 Outputs.chunk12995)) (.fork 12998 (.fork 12996
    (.one 12996 Outputs.chunk12996) (.one 12998 Outputs.chunk12998)) (.one 13000 Outputs.chunk13000))))) (.fork 13024
    (.fork 13010 (.fork 13003 (.fork 13002 (.fork 13001 (.one 13001 Outputs.chunk13001) (.one 13002
    Outputs.chunk13002)) (.one 13003 Outputs.chunk13003)) (.fork 13009 (.fork 13007 (.one 13007 Outputs.chunk13007)
    (.one 13009 Outputs.chunk13009)) (.one 13010 Outputs.chunk13010))) (.fork 13014 (.fork 13013 (.fork 13011
    (.one 13011 Outputs.chunk13011) (.one 13013 Outputs.chunk13013)) (.one 13014 Outputs.chunk13014)) (.fork 13016
    (.fork 13015 (.one 13015 Outputs.chunk13015) (.one 13016 Outputs.chunk13016)) (.one 13024 Outputs.chunk13024))))
    (.fork 13030 (.fork 13027 (.fork 13026 (.fork 13025 (.one 13025 Outputs.chunk13025) (.one 13026
    Outputs.chunk13026)) (.one 13027 Outputs.chunk13027)) (.fork 13029 (.fork 13028 (.one 13028 Outputs.chunk13028)
    (.one 13029 Outputs.chunk13029)) (.one 13030 Outputs.chunk13030))) (.fork 13033 (.fork 13032 (.fork 13031
    (.one 13031 Outputs.chunk13031) (.one 13032 Outputs.chunk13032)) (.one 13033 Outputs.chunk13033)) (.fork 13036
    (.fork 13035 (.one 13035 Outputs.chunk13035) (.one 13036 Outputs.chunk13036)) (.one 13037
    Outputs.chunk13037))))))) (.fork 13119 (.fork 13079 (.fork 13061 (.fork 13050 (.fork 13046 (.fork 13041
    (.fork 13039 (.one 13039 Outputs.chunk13039) (.one 13041 Outputs.chunk13041)) (.fork 13044 (.one 13044
    Outputs.chunk13044) (.one 13046 Outputs.chunk13046))) (.fork 13048 (.fork 13047 (.one 13047 Outputs.chunk13047)
    (.one 13048 Outputs.chunk13048)) (.one 13050 Outputs.chunk13050))) (.fork 13053 (.fork 13052 (.fork 13051
    (.one 13051 Outputs.chunk13051) (.one 13052 Outputs.chunk13052)) (.one 13053 Outputs.chunk13053)) (.fork 13059
    (.fork 13057 (.one 13057 Outputs.chunk13057) (.one 13059 Outputs.chunk13059)) (.one 13061 Outputs.chunk13061))))
    (.fork 13068 (.fork 13065 (.fork 13063 (.fork 13062 (.one 13062 Outputs.chunk13062) (.one 13063
    Outputs.chunk13063)) (.one 13065 Outputs.chunk13065)) (.fork 13067 (.fork 13066 (.one 13066 Outputs.chunk13066)
    (.one 13067 Outputs.chunk13067)) (.one 13068 Outputs.chunk13068))) (.fork 13072 (.fork 13070 (.fork 13069
    (.one 13069 Outputs.chunk13069) (.one 13070 Outputs.chunk13070)) (.one 13072 Outputs.chunk13072)) (.fork 13078
    (.fork 13074 (.one 13074 Outputs.chunk13074) (.one 13078 Outputs.chunk13078)) (.one 13079 Outputs.chunk13079)))))
    (.fork 13102 (.fork 13087 (.fork 13082 (.fork 13081 (.fork 13080 (.one 13080 Outputs.chunk13080) (.one 13081
    Outputs.chunk13081)) (.one 13082 Outputs.chunk13082)) (.fork 13085 (.fork 13083 (.one 13083 Outputs.chunk13083)
    (.one 13085 Outputs.chunk13085)) (.one 13087 Outputs.chunk13087))) (.fork 13099 (.fork 13098 (.fork 13096
    (.one 13096 Outputs.chunk13096) (.one 13098 Outputs.chunk13098)) (.one 13099 Outputs.chunk13099)) (.fork 13101
    (.fork 13100 (.one 13100 Outputs.chunk13100) (.one 13101 Outputs.chunk13101)) (.one 13102 Outputs.chunk13102))))
    (.fork 13109 (.fork 13106 (.fork 13105 (.fork 13104 (.one 13104 Outputs.chunk13104) (.one 13105
    Outputs.chunk13105)) (.one 13106 Outputs.chunk13106)) (.fork 13108 (.fork 13107 (.one 13107 Outputs.chunk13107)
    (.one 13108 Outputs.chunk13108)) (.one 13109 Outputs.chunk13109))) (.fork 13113 (.fork 13112 (.fork 13111
    (.one 13111 Outputs.chunk13111) (.one 13112 Outputs.chunk13112)) (.one 13113 Outputs.chunk13113)) (.fork 13118
    (.fork 13117 (.one 13117 Outputs.chunk13117) (.one 13118 Outputs.chunk13118)) (.one 13119
    Outputs.chunk13119)))))) (.fork 13252 (.fork 13240 (.fork 13126 (.fork 13122 (.fork 13121 (.fork 13120
    (.one 13120 Outputs.chunk13120) (.one 13121 Outputs.chunk13121)) (.one 13122 Outputs.chunk13122)) (.fork 13125
    (.fork 13124 (.one 13124 Outputs.chunk13124) (.one 13125 Outputs.chunk13125)) (.one 13126 Outputs.chunk13126)))
    (.fork 13237 (.fork 13236 (.fork 13235 (.one 13235 Outputs.chunk13235) (.one 13236 Outputs.chunk13236))
    (.one 13237 Outputs.chunk13237)) (.fork 13239 (.fork 13238 (.one 13238 Outputs.chunk13238) (.one 13239
    Outputs.chunk13239)) (.one 13240 Outputs.chunk13240)))) (.fork 13246 (.fork 13243 (.fork 13242 (.fork 13241
    (.one 13241 Outputs.chunk13241) (.one 13242 Outputs.chunk13242)) (.one 13243 Outputs.chunk13243)) (.fork 13245
    (.fork 13244 (.one 13244 Outputs.chunk13244) (.one 13245 Outputs.chunk13245)) (.one 13246 Outputs.chunk13246)))
    (.fork 13249 (.fork 13248 (.fork 13247 (.one 13247 Outputs.chunk13247) (.one 13248 Outputs.chunk13248))
    (.one 13249 Outputs.chunk13249)) (.fork 13251 (.fork 13250 (.one 13250 Outputs.chunk13250) (.one 13251
    Outputs.chunk13251)) (.one 13252 Outputs.chunk13252))))) (.fork 13264 (.fork 13258 (.fork 13255 (.fork 13254
    (.fork 13253 (.one 13253 Outputs.chunk13253) (.one 13254 Outputs.chunk13254)) (.one 13255 Outputs.chunk13255))
    (.fork 13257 (.fork 13256 (.one 13256 Outputs.chunk13256) (.one 13257 Outputs.chunk13257)) (.one 13258
    Outputs.chunk13258))) (.fork 13261 (.fork 13260 (.fork 13259 (.one 13259 Outputs.chunk13259) (.one 13260
    Outputs.chunk13260)) (.one 13261 Outputs.chunk13261)) (.fork 13263 (.fork 13262 (.one 13262 Outputs.chunk13262)
    (.one 13263 Outputs.chunk13263)) (.one 13264 Outputs.chunk13264)))) (.fork 13270 (.fork 13267 (.fork 13266
    (.fork 13265 (.one 13265 Outputs.chunk13265) (.one 13266 Outputs.chunk13266)) (.one 13267 Outputs.chunk13267))
    (.fork 13269 (.fork 13268 (.one 13268 Outputs.chunk13268) (.one 13269 Outputs.chunk13269)) (.one 13270
    Outputs.chunk13270))) (.fork 13273 (.fork 13272 (.fork 13271 (.one 13271 Outputs.chunk13271) (.one 13272
    Outputs.chunk13272)) (.one 13273 Outputs.chunk13273)) (.fork 13275 (.fork 13274 (.one 13274 Outputs.chunk13274)
    (.one 13275 Outputs.chunk13275)) (.one 13276 Outputs.chunk13276))))))))
  cstart := ChunkTree.get (.fork 133 (.fork 131 (.fork 37 (.fork 36 (.one 36 CopyStarts.chunk00036) (.one 37
    CopyStarts.chunk00037)) (.one 131 CopyStarts.chunk00131)) (.fork 132 (.one 132 CopyStarts.chunk00132) (.one 133
    CopyStarts.chunk00133))) (.fork 135 (.fork 134 (.one 134 CopyStarts.chunk00134) (.one 135 CopyStarts.chunk00135))
    (.fork 136 (.one 136 CopyStarts.chunk00136) (.one 137 CopyStarts.chunk00137))))
  copy := ChunkTree.get (.fork 855 (.fork 273 (.fork 264 (.fork 256 (.fork 253 (.fork 252 (.one 252
    Copies.chunk00252) (.one 253 Copies.chunk00253)) (.one 256 Copies.chunk00256)) (.fork 257 (.one 257
    Copies.chunk00257) (.one 264 Copies.chunk00264))) (.fork 271 (.fork 270 (.fork 268 (.one 268 Copies.chunk00268)
    (.one 270 Copies.chunk00270)) (.one 271 Copies.chunk00271)) (.fork 272 (.one 272 Copies.chunk00272) (.one 273
    Copies.chunk00273)))) (.fork 287 (.fork 282 (.fork 279 (.fork 276 (.one 276 Copies.chunk00276) (.one 279
    Copies.chunk00279)) (.one 282 Copies.chunk00282)) (.fork 286 (.one 286 Copies.chunk00286) (.one 287
    Copies.chunk00287))) (.fork 853 (.fork 290 (.fork 289 (.one 289 Copies.chunk00289) (.one 290 Copies.chunk00290))
    (.one 853 Copies.chunk00853)) (.fork 854 (.one 854 Copies.chunk00854) (.one 855 Copies.chunk00855))))) (.fork 865
    (.fork 860 (.fork 858 (.fork 857 (.fork 856 (.one 856 Copies.chunk00856) (.one 857 Copies.chunk00857)) (.one 858
    Copies.chunk00858)) (.fork 859 (.one 859 Copies.chunk00859) (.one 860 Copies.chunk00860))) (.fork 863 (.fork 862
    (.fork 861 (.one 861 Copies.chunk00861) (.one 862 Copies.chunk00862)) (.one 863 Copies.chunk00863)) (.fork 864
    (.one 864 Copies.chunk00864) (.one 865 Copies.chunk00865)))) (.fork 894 (.fork 868 (.fork 867 (.fork 866
    (.one 866 Copies.chunk00866) (.one 867 Copies.chunk00867)) (.one 868 Copies.chunk00868)) (.fork 893 (.one 893
    Copies.chunk00893) (.one 894 Copies.chunk00894))) (.fork 896 (.fork 895 (.one 895 Copies.chunk00895) (.one 896
    Copies.chunk00896)) (.fork 897 (.one 897 Copies.chunk00897) (.one 898 Copies.chunk00898))))))
  label := ChunkTree.get (.fork 98 (.fork 44 (.fork 43 (.one 43 Labels.chunk00043) (.one 44 Labels.chunk00044))
    (.fork 45 (.one 45 Labels.chunk00045) (.one 98 Labels.chunk00098))) (.fork 104 (.fork 101 (.one 101
    Labels.chunk00101) (.one 104 Labels.chunk00104)) (.fork 105 (.one 105 Labels.chunk00105) (.one 107
    Labels.chunk00107))))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 279552 to 279559. -/
theorem rows000 : run test 279552 8 = true := by decide +kernel
/-- Rows 279560 to 279567. -/
theorem rows001 : run test 279560 8 = true := by decide +kernel
/-- Rows 279568 to 279575. -/
theorem rows002 : run test 279568 8 = true := by decide +kernel
/-- Rows 279576 to 279583. -/
theorem rows003 : run test 279576 8 = true := by decide +kernel
/-- Rows 279584 to 279591. -/
theorem rows004 : run test 279584 8 = true := by decide +kernel
/-- Rows 279592 to 279599. -/
theorem rows005 : run test 279592 8 = true := by decide +kernel
/-- Rows 279600 to 279607. -/
theorem rows006 : run test 279600 8 = true := by decide +kernel
/-- Rows 279608 to 279615. -/
theorem rows007 : run test 279608 8 = true := by decide +kernel
/-- Rows 279616 to 279623. -/
theorem rows008 : run test 279616 8 = true := by decide +kernel
/-- Rows 279624 to 279631. -/
theorem rows009 : run test 279624 8 = true := by decide +kernel
/-- Rows 279632 to 279639. -/
theorem rows010 : run test 279632 8 = true := by decide +kernel
/-- Rows 279640 to 279647. -/
theorem rows011 : run test 279640 8 = true := by decide +kernel
/-- Rows 279648 to 279655. -/
theorem rows012 : run test 279648 8 = true := by decide +kernel
/-- Rows 279656 to 279663. -/
theorem rows013 : run test 279656 8 = true := by decide +kernel
/-- Rows 279664 to 279671. -/
theorem rows014 : run test 279664 8 = true := by decide +kernel
/-- Rows 279672 to 279679. -/
theorem rows015 : run test 279672 8 = true := by decide +kernel
/-- Rows 279680 to 279687. -/
theorem rows016 : run test 279680 8 = true := by decide +kernel
/-- Rows 279688 to 279695. -/
theorem rows017 : run test 279688 8 = true := by decide +kernel
/-- Rows 279696 to 279703. -/
theorem rows018 : run test 279696 8 = true := by decide +kernel
/-- Rows 279704 to 279711. -/
theorem rows019 : run test 279704 8 = true := by decide +kernel
/-- Rows 279712 to 279719. -/
theorem rows020 : run test 279712 8 = true := by decide +kernel
/-- Rows 279720 to 279727. -/
theorem rows021 : run test 279720 8 = true := by decide +kernel
/-- Rows 279728 to 279735. -/
theorem rows022 : run test 279728 8 = true := by decide +kernel
/-- Rows 279736 to 279743. -/
theorem rows023 : run test 279736 8 = true := by decide +kernel
/-- Rows 279744 to 279751. -/
theorem rows024 : run test 279744 8 = true := by decide +kernel
/-- Rows 279752 to 279759. -/
theorem rows025 : run test 279752 8 = true := by decide +kernel
/-- Rows 279760 to 279767. -/
theorem rows026 : run test 279760 8 = true := by decide +kernel
/-- Rows 279768 to 279775. -/
theorem rows027 : run test 279768 8 = true := by decide +kernel
/-- Rows 279776 to 279783. -/
theorem rows028 : run test 279776 8 = true := by decide +kernel
/-- Rows 279784 to 279791. -/
theorem rows029 : run test 279784 8 = true := by decide +kernel
/-- Rows 279792 to 279799. -/
theorem rows030 : run test 279792 8 = true := by decide +kernel
/-- Rows 279800 to 279807. -/
theorem rows031 : run test 279800 8 = true := by decide +kernel
/-- Rows 279808 to 279815. -/
theorem rows032 : run test 279808 8 = true := by decide +kernel
/-- Rows 279816 to 279823. -/
theorem rows033 : run test 279816 8 = true := by decide +kernel
/-- Rows 279824 to 279831. -/
theorem rows034 : run test 279824 8 = true := by decide +kernel
/-- Rows 279832 to 279839. -/
theorem rows035 : run test 279832 8 = true := by decide +kernel
/-- Rows 279840 to 279847. -/
theorem rows036 : run test 279840 8 = true := by decide +kernel
/-- Rows 279848 to 279855. -/
theorem rows037 : run test 279848 8 = true := by decide +kernel
/-- Rows 279856 to 279863. -/
theorem rows038 : run test 279856 8 = true := by decide +kernel
/-- Rows 279864 to 279871. -/
theorem rows039 : run test 279864 8 = true := by decide +kernel
/-- Rows 279872 to 279879. -/
theorem rows040 : run test 279872 8 = true := by decide +kernel
/-- Rows 279880 to 279887. -/
theorem rows041 : run test 279880 8 = true := by decide +kernel
/-- Rows 279888 to 279895. -/
theorem rows042 : run test 279888 8 = true := by decide +kernel
/-- Rows 279896 to 279903. -/
theorem rows043 : run test 279896 8 = true := by decide +kernel
/-- Rows 279904 to 279911. -/
theorem rows044 : run test 279904 8 = true := by decide +kernel
/-- Rows 279912 to 279919. -/
theorem rows045 : run test 279912 8 = true := by decide +kernel
/-- Rows 279920 to 279927. -/
theorem rows046 : run test 279920 8 = true := by decide +kernel
/-- Rows 279928 to 279935. -/
theorem rows047 : run test 279928 8 = true := by decide +kernel
/-- Rows 279936 to 279943. -/
theorem rows048 : run test 279936 8 = true := by decide +kernel
/-- Rows 279944 to 279951. -/
theorem rows049 : run test 279944 8 = true := by decide +kernel
/-- Rows 279952 to 279959. -/
theorem rows050 : run test 279952 8 = true := by decide +kernel
/-- Rows 279960 to 279967. -/
theorem rows051 : run test 279960 8 = true := by decide +kernel
/-- Rows 279968 to 279975. -/
theorem rows052 : run test 279968 8 = true := by decide +kernel
/-- Rows 279976 to 279983. -/
theorem rows053 : run test 279976 8 = true := by decide +kernel
/-- Rows 279984 to 279991. -/
theorem rows054 : run test 279984 8 = true := by decide +kernel
/-- Rows 279992 to 279999. -/
theorem rows055 : run test 279992 8 = true := by decide +kernel
/-- Rows 280000 to 280007. -/
theorem rows056 : run test 280000 8 = true := by decide +kernel
/-- Rows 280008 to 280015. -/
theorem rows057 : run test 280008 8 = true := by decide +kernel
/-- Rows 280016 to 280023. -/
theorem rows058 : run test 280016 8 = true := by decide +kernel
/-- Rows 280024 to 280031. -/
theorem rows059 : run test 280024 8 = true := by decide +kernel
/-- Rows 280032 to 280039. -/
theorem rows060 : run test 280032 8 = true := by decide +kernel
/-- Rows 280040 to 280047. -/
theorem rows061 : run test 280040 8 = true := by decide +kernel
/-- Rows 280048 to 280055. -/
theorem rows062 : run test 280048 8 = true := by decide +kernel
/-- Rows 280056 to 280063. -/
theorem rows063 : run test 280056 8 = true := by decide +kernel
/-- Rows 280064 to 280071. -/
theorem rows064 : run test 280064 8 = true := by decide +kernel
/-- Rows 280072 to 280079. -/
theorem rows065 : run test 280072 8 = true := by decide +kernel
/-- Rows 280080 to 280087. -/
theorem rows066 : run test 280080 8 = true := by decide +kernel
/-- Rows 280088 to 280095. -/
theorem rows067 : run test 280088 8 = true := by decide +kernel
/-- Rows 280096 to 280103. -/
theorem rows068 : run test 280096 8 = true := by decide +kernel
/-- Rows 280104 to 280111. -/
theorem rows069 : run test 280104 8 = true := by decide +kernel
/-- Rows 280112 to 280119. -/
theorem rows070 : run test 280112 8 = true := by decide +kernel
/-- Rows 280120 to 280127. -/
theorem rows071 : run test 280120 8 = true := by decide +kernel
/-- Rows 280128 to 280135. -/
theorem rows072 : run test 280128 8 = true := by decide +kernel
/-- Rows 280136 to 280143. -/
theorem rows073 : run test 280136 8 = true := by decide +kernel
/-- Rows 280144 to 280151. -/
theorem rows074 : run test 280144 8 = true := by decide +kernel
/-- Rows 280152 to 280159. -/
theorem rows075 : run test 280152 8 = true := by decide +kernel
/-- Rows 280160 to 280167. -/
theorem rows076 : run test 280160 8 = true := by decide +kernel
/-- Rows 280168 to 280175. -/
theorem rows077 : run test 280168 8 = true := by decide +kernel
/-- Rows 280176 to 280183. -/
theorem rows078 : run test 280176 8 = true := by decide +kernel
/-- Rows 280184 to 280191. -/
theorem rows079 : run test 280184 8 = true := by decide +kernel
/-- Rows 280192 to 280199. -/
theorem rows080 : run test 280192 8 = true := by decide +kernel
/-- Rows 280200 to 280207. -/
theorem rows081 : run test 280200 8 = true := by decide +kernel
/-- Rows 280208 to 280215. -/
theorem rows082 : run test 280208 8 = true := by decide +kernel
/-- Rows 280216 to 280223. -/
theorem rows083 : run test 280216 8 = true := by decide +kernel
/-- Rows 280224 to 280231. -/
theorem rows084 : run test 280224 8 = true := by decide +kernel
/-- Rows 280232 to 280239. -/
theorem rows085 : run test 280232 8 = true := by decide +kernel
/-- Rows 280240 to 280247. -/
theorem rows086 : run test 280240 8 = true := by decide +kernel
/-- Rows 280248 to 280255. -/
theorem rows087 : run test 280248 8 = true := by decide +kernel
/-- Rows 280256 to 280263. -/
theorem rows088 : run test 280256 8 = true := by decide +kernel
/-- Rows 280264 to 280271. -/
theorem rows089 : run test 280264 8 = true := by decide +kernel
/-- Rows 280272 to 280279. -/
theorem rows090 : run test 280272 8 = true := by decide +kernel
/-- Rows 280280 to 280287. -/
theorem rows091 : run test 280280 8 = true := by decide +kernel
/-- Rows 280288 to 280295. -/
theorem rows092 : run test 280288 8 = true := by decide +kernel
/-- Rows 280296 to 280303. -/
theorem rows093 : run test 280296 8 = true := by decide +kernel
/-- Rows 280304 to 280311. -/
theorem rows094 : run test 280304 8 = true := by decide +kernel
/-- Rows 280312 to 280319. -/
theorem rows095 : run test 280312 8 = true := by decide +kernel
/-- Rows 280320 to 280327. -/
theorem rows096 : run test 280320 8 = true := by decide +kernel
/-- Rows 280328 to 280335. -/
theorem rows097 : run test 280328 8 = true := by decide +kernel
/-- Rows 280336 to 280343. -/
theorem rows098 : run test 280336 8 = true := by decide +kernel
/-- Rows 280344 to 280351. -/
theorem rows099 : run test 280344 8 = true := by decide +kernel
/-- Rows 280352 to 280359. -/
theorem rows100 : run test 280352 8 = true := by decide +kernel
/-- Rows 280360 to 280367. -/
theorem rows101 : run test 280360 8 = true := by decide +kernel
/-- Rows 280368 to 280375. -/
theorem rows102 : run test 280368 8 = true := by decide +kernel
/-- Rows 280376 to 280383. -/
theorem rows103 : run test 280376 8 = true := by decide +kernel
/-- Rows 280384 to 280391. -/
theorem rows104 : run test 280384 8 = true := by decide +kernel
/-- Rows 280392 to 280399. -/
theorem rows105 : run test 280392 8 = true := by decide +kernel
/-- Rows 280400 to 280407. -/
theorem rows106 : run test 280400 8 = true := by decide +kernel
/-- Rows 280408 to 280415. -/
theorem rows107 : run test 280408 8 = true := by decide +kernel
/-- Rows 280416 to 280423. -/
theorem rows108 : run test 280416 8 = true := by decide +kernel
/-- Rows 280424 to 280431. -/
theorem rows109 : run test 280424 8 = true := by decide +kernel
/-- Rows 280432 to 280439. -/
theorem rows110 : run test 280432 8 = true := by decide +kernel
/-- Rows 280440 to 280447. -/
theorem rows111 : run test 280440 8 = true := by decide +kernel
/-- Rows 280448 to 280455. -/
theorem rows112 : run test 280448 8 = true := by decide +kernel
/-- Rows 280456 to 280463. -/
theorem rows113 : run test 280456 8 = true := by decide +kernel
/-- Rows 280464 to 280471. -/
theorem rows114 : run test 280464 8 = true := by decide +kernel
/-- Rows 280472 to 280479. -/
theorem rows115 : run test 280472 8 = true := by decide +kernel
/-- Rows 280480 to 280487. -/
theorem rows116 : run test 280480 8 = true := by decide +kernel
/-- Rows 280488 to 280495. -/
theorem rows117 : run test 280488 8 = true := by decide +kernel
/-- Rows 280496 to 280503. -/
theorem rows118 : run test 280496 8 = true := by decide +kernel
/-- Rows 280504 to 280511. -/
theorem rows119 : run test 280504 8 = true := by decide +kernel
/-- Rows 280512 to 280519. -/
theorem rows120 : run test 280512 8 = true := by decide +kernel
/-- Rows 280520 to 280527. -/
theorem rows121 : run test 280520 8 = true := by decide +kernel
/-- Rows 280528 to 280535. -/
theorem rows122 : run test 280528 8 = true := by decide +kernel
/-- Rows 280536 to 280543. -/
theorem rows123 : run test 280536 8 = true := by decide +kernel
/-- Rows 280544 to 280551. -/
theorem rows124 : run test 280544 8 = true := by decide +kernel
/-- Rows 280552 to 280559. -/
theorem rows125 : run test 280552 8 = true := by decide +kernel
/-- Rows 280560 to 280567. -/
theorem rows126 : run test 280560 8 = true := by decide +kernel
/-- Rows 280568 to 280575. -/
theorem rows127 : run test 280568 8 = true := by decide +kernel

/-- Rows 279552 to 279679 pass. -/
theorem upto0016 : Upto test 279552 128 :=
  Upto.nil (p := test) (a := 279552) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 279552 to 279807 pass. -/
theorem upto0032 : Upto test 279552 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 279552 to 279935 pass. -/
theorem upto0048 : Upto test 279552 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 279552 to 280063 pass. -/
theorem upto0064 : Upto test 279552 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 279552 to 280191 pass. -/
theorem upto0080 : Upto test 279552 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 279552 to 280319 pass. -/
theorem upto0096 : Upto test 279552 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 279552 to 280447 pass. -/
theorem upto0112 : Upto test 279552 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 279552 to 280575 pass. -/
theorem rows : Upto test 279552 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part273
