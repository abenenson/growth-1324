import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part141
import Growth1324.Upper.Data.Rows.Outputs.Part142
import Growth1324.Upper.Data.Rows.Outputs.Part143
import Growth1324.Upper.Data.Rows.Outputs.Part176
import Growth1324.Upper.Data.Rows.Outputs.Part180

/-! Rows 304128 to 305151 of the row test, window 297 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part297` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part297
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[834,836,837,839,840,842,844,846,849,1150,1151,1152,1187,1188,1189,
    1190,1191],[297],[104,105,106,143,144,148,149],[11017,11018,11019,11020,11021,11022,11023,11024,11025,11026,11027,
    11028,11029,11030,11031,11032,11033,11040,11041,11042,11043,11044,11045,11046,11047,11048,11049,11050,11051,11052,
    11053,11054,11055,11056,11057,11058,11059,11060,11061,11062,11063,11064,11065,11066,11067,11068,11069,11070,11071,
    11072,11073,11074,11075,11076,11077,11078,11079,11080,11086,11087,11088,11089,11090,11091,11092,11093,11094,11095,
    11096,11097,11098,11099,11100,11101,11102,11103,11104,11105,11106,11107,11108,11109,11110,11111,11112,11113,11114,
    11115,11116,11117,11118,11125,11126,11127,11128,11129,11130,11131,11132,11133,11134,11135,11136,11137,11138,11139,
    11140,11147,11160,11161,11162,11163,11164,11165,11166,11167,11180,11181,11182,11183,11184,11185,11186,11187,11188,
    11189,11190,11191,11192,11193,11194,11195,11196,13748,13749,13750,13751,13752,13753,13754,13755,13756,13757,13758,
    13759,13760,13761,13762,13763,13764,13765,13766,13770,13772,13773,13774,14051,14052,14053,14054,14055,14056,14057,
    14058,14059,14060,14061,14062,14063,14064,14065,14066,14067,14068,14069,14070,14071,14072,14073,14074,14075,14076,
    14077],[104,105,106,143,144,148,149],[774,775,776,777,778,779,780,781,948,949,950,951],[63,64],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 849 (.fork 840 (.fork 837 (.fork 836 (.fork 834 (.one 834 Edges.chunk00834) (.one 836
    Edges.chunk00836)) (.one 837 Edges.chunk00837)) (.fork 839 (.one 839 Edges.chunk00839) (.one 840
    Edges.chunk00840))) (.fork 844 (.fork 842 (.one 842 Edges.chunk00842) (.one 844 Edges.chunk00844)) (.fork 846
    (.one 846 Edges.chunk00846) (.one 849 Edges.chunk00849)))) (.fork 1187 (.fork 1151 (.fork 1150 (.one 1150
    Edges.chunk01150) (.one 1151 Edges.chunk01151)) (.fork 1152 (.one 1152 Edges.chunk01152) (.one 1187
    Edges.chunk01187))) (.fork 1189 (.fork 1188 (.one 1188 Edges.chunk01188) (.one 1189 Edges.chunk01189))
    (.fork 1190 (.one 1190 Edges.chunk01190) (.one 1191 Edges.chunk01191)))))
  gauge := ChunkTree.get (.one 297 Gauges.chunk00297)
  start := ChunkTree.get (.fork 143 (.fork 105 (.fork 104 (.one 104 OutputStarts.chunk00104) (.one 105
    OutputStarts.chunk00105)) (.fork 106 (.one 106 OutputStarts.chunk00106) (.one 143 OutputStarts.chunk00143)))
    (.fork 148 (.fork 144 (.one 144 OutputStarts.chunk00144) (.one 148 OutputStarts.chunk00148)) (.one 149
    OutputStarts.chunk00149)))
  out := ChunkTree.get (.fork 11125 (.fork 11068 (.fork 11045 (.fork 11028 (.fork 11022 (.fork 11019 (.fork 11018
    (.fork 11017 (.one 11017 Outputs.chunk11017) (.one 11018 Outputs.chunk11018)) (.one 11019 Outputs.chunk11019))
    (.fork 11021 (.fork 11020 (.one 11020 Outputs.chunk11020) (.one 11021 Outputs.chunk11021)) (.one 11022
    Outputs.chunk11022))) (.fork 11025 (.fork 11024 (.fork 11023 (.one 11023 Outputs.chunk11023) (.one 11024
    Outputs.chunk11024)) (.one 11025 Outputs.chunk11025)) (.fork 11027 (.fork 11026 (.one 11026 Outputs.chunk11026)
    (.one 11027 Outputs.chunk11027)) (.one 11028 Outputs.chunk11028)))) (.fork 11040 (.fork 11031 (.fork 11030
    (.fork 11029 (.one 11029 Outputs.chunk11029) (.one 11030 Outputs.chunk11030)) (.one 11031 Outputs.chunk11031))
    (.fork 11033 (.fork 11032 (.one 11032 Outputs.chunk11032) (.one 11033 Outputs.chunk11033)) (.one 11040
    Outputs.chunk11040))) (.fork 11043 (.fork 11042 (.fork 11041 (.one 11041 Outputs.chunk11041) (.one 11042
    Outputs.chunk11042)) (.one 11043 Outputs.chunk11043)) (.fork 11044 (.one 11044 Outputs.chunk11044) (.one 11045
    Outputs.chunk11045))))) (.fork 11057 (.fork 11051 (.fork 11048 (.fork 11047 (.fork 11046 (.one 11046
    Outputs.chunk11046) (.one 11047 Outputs.chunk11047)) (.one 11048 Outputs.chunk11048)) (.fork 11050 (.fork 11049
    (.one 11049 Outputs.chunk11049) (.one 11050 Outputs.chunk11050)) (.one 11051 Outputs.chunk11051))) (.fork 11054
    (.fork 11053 (.fork 11052 (.one 11052 Outputs.chunk11052) (.one 11053 Outputs.chunk11053)) (.one 11054
    Outputs.chunk11054)) (.fork 11056 (.fork 11055 (.one 11055 Outputs.chunk11055) (.one 11056 Outputs.chunk11056))
    (.one 11057 Outputs.chunk11057)))) (.fork 11063 (.fork 11060 (.fork 11059 (.fork 11058 (.one 11058
    Outputs.chunk11058) (.one 11059 Outputs.chunk11059)) (.one 11060 Outputs.chunk11060)) (.fork 11062 (.fork 11061
    (.one 11061 Outputs.chunk11061) (.one 11062 Outputs.chunk11062)) (.one 11063 Outputs.chunk11063))) (.fork 11066
    (.fork 11065 (.fork 11064 (.one 11064 Outputs.chunk11064) (.one 11065 Outputs.chunk11065)) (.one 11066
    Outputs.chunk11066)) (.fork 11067 (.one 11067 Outputs.chunk11067) (.one 11068 Outputs.chunk11068))))))
    (.fork 11096 (.fork 11080 (.fork 11074 (.fork 11071 (.fork 11070 (.fork 11069 (.one 11069 Outputs.chunk11069)
    (.one 11070 Outputs.chunk11070)) (.one 11071 Outputs.chunk11071)) (.fork 11073 (.fork 11072 (.one 11072
    Outputs.chunk11072) (.one 11073 Outputs.chunk11073)) (.one 11074 Outputs.chunk11074))) (.fork 11077 (.fork 11076
    (.fork 11075 (.one 11075 Outputs.chunk11075) (.one 11076 Outputs.chunk11076)) (.one 11077 Outputs.chunk11077))
    (.fork 11079 (.fork 11078 (.one 11078 Outputs.chunk11078) (.one 11079 Outputs.chunk11079)) (.one 11080
    Outputs.chunk11080)))) (.fork 11091 (.fork 11088 (.fork 11087 (.fork 11086 (.one 11086 Outputs.chunk11086)
    (.one 11087 Outputs.chunk11087)) (.one 11088 Outputs.chunk11088)) (.fork 11090 (.fork 11089 (.one 11089
    Outputs.chunk11089) (.one 11090 Outputs.chunk11090)) (.one 11091 Outputs.chunk11091))) (.fork 11094 (.fork 11093
    (.fork 11092 (.one 11092 Outputs.chunk11092) (.one 11093 Outputs.chunk11093)) (.one 11094 Outputs.chunk11094))
    (.fork 11095 (.one 11095 Outputs.chunk11095) (.one 11096 Outputs.chunk11096))))) (.fork 11108 (.fork 11102
    (.fork 11099 (.fork 11098 (.fork 11097 (.one 11097 Outputs.chunk11097) (.one 11098 Outputs.chunk11098))
    (.one 11099 Outputs.chunk11099)) (.fork 11101 (.fork 11100 (.one 11100 Outputs.chunk11100) (.one 11101
    Outputs.chunk11101)) (.one 11102 Outputs.chunk11102))) (.fork 11105 (.fork 11104 (.fork 11103 (.one 11103
    Outputs.chunk11103) (.one 11104 Outputs.chunk11104)) (.one 11105 Outputs.chunk11105)) (.fork 11107 (.fork 11106
    (.one 11106 Outputs.chunk11106) (.one 11107 Outputs.chunk11107)) (.one 11108 Outputs.chunk11108)))) (.fork 11114
    (.fork 11111 (.fork 11110 (.fork 11109 (.one 11109 Outputs.chunk11109) (.one 11110 Outputs.chunk11110))
    (.one 11111 Outputs.chunk11111)) (.fork 11113 (.fork 11112 (.one 11112 Outputs.chunk11112) (.one 11113
    Outputs.chunk11113)) (.one 11114 Outputs.chunk11114))) (.fork 11117 (.fork 11116 (.fork 11115 (.one 11115
    Outputs.chunk11115) (.one 11116 Outputs.chunk11116)) (.one 11117 Outputs.chunk11117)) (.fork 11118 (.one 11118
    Outputs.chunk11118) (.one 11125 Outputs.chunk11125))))))) (.fork 13752 (.fork 11166 (.fork 11137 (.fork 11131
    (.fork 11128 (.fork 11127 (.fork 11126 (.one 11126 Outputs.chunk11126) (.one 11127 Outputs.chunk11127))
    (.one 11128 Outputs.chunk11128)) (.fork 11130 (.fork 11129 (.one 11129 Outputs.chunk11129) (.one 11130
    Outputs.chunk11130)) (.one 11131 Outputs.chunk11131))) (.fork 11134 (.fork 11133 (.fork 11132 (.one 11132
    Outputs.chunk11132) (.one 11133 Outputs.chunk11133)) (.one 11134 Outputs.chunk11134)) (.fork 11136 (.fork 11135
    (.one 11135 Outputs.chunk11135) (.one 11136 Outputs.chunk11136)) (.one 11137 Outputs.chunk11137)))) (.fork 11161
    (.fork 11140 (.fork 11139 (.fork 11138 (.one 11138 Outputs.chunk11138) (.one 11139 Outputs.chunk11139))
    (.one 11140 Outputs.chunk11140)) (.fork 11160 (.fork 11147 (.one 11147 Outputs.chunk11147) (.one 11160
    Outputs.chunk11160)) (.one 11161 Outputs.chunk11161))) (.fork 11164 (.fork 11163 (.fork 11162 (.one 11162
    Outputs.chunk11162) (.one 11163 Outputs.chunk11163)) (.one 11164 Outputs.chunk11164)) (.fork 11165 (.one 11165
    Outputs.chunk11165) (.one 11166 Outputs.chunk11166))))) (.fork 11190 (.fork 11184 (.fork 11181 (.fork 11180
    (.fork 11167 (.one 11167 Outputs.chunk11167) (.one 11180 Outputs.chunk11180)) (.one 11181 Outputs.chunk11181))
    (.fork 11183 (.fork 11182 (.one 11182 Outputs.chunk11182) (.one 11183 Outputs.chunk11183)) (.one 11184
    Outputs.chunk11184))) (.fork 11187 (.fork 11186 (.fork 11185 (.one 11185 Outputs.chunk11185) (.one 11186
    Outputs.chunk11186)) (.one 11187 Outputs.chunk11187)) (.fork 11189 (.fork 11188 (.one 11188 Outputs.chunk11188)
    (.one 11189 Outputs.chunk11189)) (.one 11190 Outputs.chunk11190)))) (.fork 11196 (.fork 11193 (.fork 11192
    (.fork 11191 (.one 11191 Outputs.chunk11191) (.one 11192 Outputs.chunk11192)) (.one 11193 Outputs.chunk11193))
    (.fork 11195 (.fork 11194 (.one 11194 Outputs.chunk11194) (.one 11195 Outputs.chunk11195)) (.one 11196
    Outputs.chunk11196))) (.fork 13750 (.fork 13749 (.fork 13748 (.one 13748 Outputs.chunk13748) (.one 13749
    Outputs.chunk13749)) (.one 13750 Outputs.chunk13750)) (.fork 13751 (.one 13751 Outputs.chunk13751) (.one 13752
    Outputs.chunk13752)))))) (.fork 14055 (.fork 13764 (.fork 13758 (.fork 13755 (.fork 13754 (.fork 13753
    (.one 13753 Outputs.chunk13753) (.one 13754 Outputs.chunk13754)) (.one 13755 Outputs.chunk13755)) (.fork 13757
    (.fork 13756 (.one 13756 Outputs.chunk13756) (.one 13757 Outputs.chunk13757)) (.one 13758 Outputs.chunk13758)))
    (.fork 13761 (.fork 13760 (.fork 13759 (.one 13759 Outputs.chunk13759) (.one 13760 Outputs.chunk13760))
    (.one 13761 Outputs.chunk13761)) (.fork 13763 (.fork 13762 (.one 13762 Outputs.chunk13762) (.one 13763
    Outputs.chunk13763)) (.one 13764 Outputs.chunk13764)))) (.fork 13774 (.fork 13770 (.fork 13766 (.fork 13765
    (.one 13765 Outputs.chunk13765) (.one 13766 Outputs.chunk13766)) (.one 13770 Outputs.chunk13770)) (.fork 13773
    (.fork 13772 (.one 13772 Outputs.chunk13772) (.one 13773 Outputs.chunk13773)) (.one 13774 Outputs.chunk13774)))
    (.fork 14053 (.fork 14052 (.fork 14051 (.one 14051 Outputs.chunk14051) (.one 14052 Outputs.chunk14052))
    (.one 14053 Outputs.chunk14053)) (.fork 14054 (.one 14054 Outputs.chunk14054) (.one 14055 Outputs.chunk14055)))))
    (.fork 14066 (.fork 14061 (.fork 14058 (.fork 14057 (.fork 14056 (.one 14056 Outputs.chunk14056) (.one 14057
    Outputs.chunk14057)) (.one 14058 Outputs.chunk14058)) (.fork 14060 (.fork 14059 (.one 14059 Outputs.chunk14059)
    (.one 14060 Outputs.chunk14060)) (.one 14061 Outputs.chunk14061))) (.fork 14064 (.fork 14063 (.fork 14062
    (.one 14062 Outputs.chunk14062) (.one 14063 Outputs.chunk14063)) (.one 14064 Outputs.chunk14064)) (.fork 14065
    (.one 14065 Outputs.chunk14065) (.one 14066 Outputs.chunk14066)))) (.fork 14072 (.fork 14069 (.fork 14068
    (.fork 14067 (.one 14067 Outputs.chunk14067) (.one 14068 Outputs.chunk14068)) (.one 14069 Outputs.chunk14069))
    (.fork 14071 (.fork 14070 (.one 14070 Outputs.chunk14070) (.one 14071 Outputs.chunk14071)) (.one 14072
    Outputs.chunk14072))) (.fork 14075 (.fork 14074 (.fork 14073 (.one 14073 Outputs.chunk14073) (.one 14074
    Outputs.chunk14074)) (.one 14075 Outputs.chunk14075)) (.fork 14076 (.one 14076 Outputs.chunk14076) (.one 14077
    Outputs.chunk14077))))))))
  cstart := ChunkTree.get (.fork 143 (.fork 105 (.fork 104 (.one 104 CopyStarts.chunk00104) (.one 105
    CopyStarts.chunk00105)) (.fork 106 (.one 106 CopyStarts.chunk00106) (.one 143 CopyStarts.chunk00143))) (.fork 148
    (.fork 144 (.one 144 CopyStarts.chunk00144) (.one 148 CopyStarts.chunk00148)) (.one 149 CopyStarts.chunk00149)))
  copy := ChunkTree.get (.fork 779 (.fork 776 (.fork 775 (.fork 774 (.one 774 Copies.chunk00774) (.one 775
    Copies.chunk00775)) (.one 776 Copies.chunk00776)) (.fork 778 (.fork 777 (.one 777 Copies.chunk00777) (.one 778
    Copies.chunk00778)) (.one 779 Copies.chunk00779))) (.fork 948 (.fork 781 (.fork 780 (.one 780 Copies.chunk00780)
    (.one 781 Copies.chunk00781)) (.one 948 Copies.chunk00948)) (.fork 950 (.fork 949 (.one 949 Copies.chunk00949)
    (.one 950 Copies.chunk00950)) (.one 951 Copies.chunk00951))))
  label := ChunkTree.get (.fork 63 (.one 63 Labels.chunk00063) (.one 64 Labels.chunk00064))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 304128 to 304135. -/
theorem rows000 : run test 304128 8 = true := by decide +kernel
/-- Rows 304136 to 304143. -/
theorem rows001 : run test 304136 8 = true := by decide +kernel
/-- Rows 304144 to 304151. -/
theorem rows002 : run test 304144 8 = true := by decide +kernel
/-- Rows 304152 to 304159. -/
theorem rows003 : run test 304152 8 = true := by decide +kernel
/-- Rows 304160 to 304167. -/
theorem rows004 : run test 304160 8 = true := by decide +kernel
/-- Rows 304168 to 304175. -/
theorem rows005 : run test 304168 8 = true := by decide +kernel
/-- Rows 304176 to 304183. -/
theorem rows006 : run test 304176 8 = true := by decide +kernel
/-- Rows 304184 to 304191. -/
theorem rows007 : run test 304184 8 = true := by decide +kernel
/-- Rows 304192 to 304199. -/
theorem rows008 : run test 304192 8 = true := by decide +kernel
/-- Rows 304200 to 304207. -/
theorem rows009 : run test 304200 8 = true := by decide +kernel
/-- Rows 304208 to 304215. -/
theorem rows010 : run test 304208 8 = true := by decide +kernel
/-- Rows 304216 to 304223. -/
theorem rows011 : run test 304216 8 = true := by decide +kernel
/-- Rows 304224 to 304231. -/
theorem rows012 : run test 304224 8 = true := by decide +kernel
/-- Rows 304232 to 304239. -/
theorem rows013 : run test 304232 8 = true := by decide +kernel
/-- Rows 304240 to 304247. -/
theorem rows014 : run test 304240 8 = true := by decide +kernel
/-- Rows 304248 to 304255. -/
theorem rows015 : run test 304248 8 = true := by decide +kernel
/-- Rows 304256 to 304263. -/
theorem rows016 : run test 304256 8 = true := by decide +kernel
/-- Rows 304264 to 304271. -/
theorem rows017 : run test 304264 8 = true := by decide +kernel
/-- Rows 304272 to 304279. -/
theorem rows018 : run test 304272 8 = true := by decide +kernel
/-- Rows 304280 to 304287. -/
theorem rows019 : run test 304280 8 = true := by decide +kernel
/-- Rows 304288 to 304295. -/
theorem rows020 : run test 304288 8 = true := by decide +kernel
/-- Rows 304296 to 304303. -/
theorem rows021 : run test 304296 8 = true := by decide +kernel
/-- Rows 304304 to 304311. -/
theorem rows022 : run test 304304 8 = true := by decide +kernel
/-- Rows 304312 to 304319. -/
theorem rows023 : run test 304312 8 = true := by decide +kernel
/-- Rows 304320 to 304327. -/
theorem rows024 : run test 304320 8 = true := by decide +kernel
/-- Rows 304328 to 304335. -/
theorem rows025 : run test 304328 8 = true := by decide +kernel
/-- Rows 304336 to 304343. -/
theorem rows026 : run test 304336 8 = true := by decide +kernel
/-- Rows 304344 to 304351. -/
theorem rows027 : run test 304344 8 = true := by decide +kernel
/-- Rows 304352 to 304359. -/
theorem rows028 : run test 304352 8 = true := by decide +kernel
/-- Rows 304360 to 304367. -/
theorem rows029 : run test 304360 8 = true := by decide +kernel
/-- Rows 304368 to 304375. -/
theorem rows030 : run test 304368 8 = true := by decide +kernel
/-- Rows 304376 to 304383. -/
theorem rows031 : run test 304376 8 = true := by decide +kernel
/-- Rows 304384 to 304391. -/
theorem rows032 : run test 304384 8 = true := by decide +kernel
/-- Rows 304392 to 304399. -/
theorem rows033 : run test 304392 8 = true := by decide +kernel
/-- Rows 304400 to 304407. -/
theorem rows034 : run test 304400 8 = true := by decide +kernel
/-- Rows 304408 to 304415. -/
theorem rows035 : run test 304408 8 = true := by decide +kernel
/-- Rows 304416 to 304423. -/
theorem rows036 : run test 304416 8 = true := by decide +kernel
/-- Rows 304424 to 304431. -/
theorem rows037 : run test 304424 8 = true := by decide +kernel
/-- Rows 304432 to 304439. -/
theorem rows038 : run test 304432 8 = true := by decide +kernel
/-- Rows 304440 to 304447. -/
theorem rows039 : run test 304440 8 = true := by decide +kernel
/-- Rows 304448 to 304455. -/
theorem rows040 : run test 304448 8 = true := by decide +kernel
/-- Rows 304456 to 304463. -/
theorem rows041 : run test 304456 8 = true := by decide +kernel
/-- Rows 304464 to 304471. -/
theorem rows042 : run test 304464 8 = true := by decide +kernel
/-- Rows 304472 to 304479. -/
theorem rows043 : run test 304472 8 = true := by decide +kernel
/-- Rows 304480 to 304487. -/
theorem rows044 : run test 304480 8 = true := by decide +kernel
/-- Rows 304488 to 304495. -/
theorem rows045 : run test 304488 8 = true := by decide +kernel
/-- Rows 304496 to 304503. -/
theorem rows046 : run test 304496 8 = true := by decide +kernel
/-- Rows 304504 to 304511. -/
theorem rows047 : run test 304504 8 = true := by decide +kernel
/-- Rows 304512 to 304519. -/
theorem rows048 : run test 304512 8 = true := by decide +kernel
/-- Rows 304520 to 304527. -/
theorem rows049 : run test 304520 8 = true := by decide +kernel
/-- Rows 304528 to 304535. -/
theorem rows050 : run test 304528 8 = true := by decide +kernel
/-- Rows 304536 to 304543. -/
theorem rows051 : run test 304536 8 = true := by decide +kernel
/-- Rows 304544 to 304551. -/
theorem rows052 : run test 304544 8 = true := by decide +kernel
/-- Rows 304552 to 304559. -/
theorem rows053 : run test 304552 8 = true := by decide +kernel
/-- Rows 304560 to 304567. -/
theorem rows054 : run test 304560 8 = true := by decide +kernel
/-- Rows 304568 to 304575. -/
theorem rows055 : run test 304568 8 = true := by decide +kernel
/-- Rows 304576 to 304583. -/
theorem rows056 : run test 304576 8 = true := by decide +kernel
/-- Rows 304584 to 304591. -/
theorem rows057 : run test 304584 8 = true := by decide +kernel
/-- Rows 304592 to 304599. -/
theorem rows058 : run test 304592 8 = true := by decide +kernel
/-- Rows 304600 to 304607. -/
theorem rows059 : run test 304600 8 = true := by decide +kernel
/-- Rows 304608 to 304615. -/
theorem rows060 : run test 304608 8 = true := by decide +kernel
/-- Rows 304616 to 304623. -/
theorem rows061 : run test 304616 8 = true := by decide +kernel
/-- Rows 304624 to 304631. -/
theorem rows062 : run test 304624 8 = true := by decide +kernel
/-- Rows 304632 to 304639. -/
theorem rows063 : run test 304632 8 = true := by decide +kernel
/-- Rows 304640 to 304647. -/
theorem rows064 : run test 304640 8 = true := by decide +kernel
/-- Rows 304648 to 304655. -/
theorem rows065 : run test 304648 8 = true := by decide +kernel
/-- Rows 304656 to 304663. -/
theorem rows066 : run test 304656 8 = true := by decide +kernel
/-- Rows 304664 to 304671. -/
theorem rows067 : run test 304664 8 = true := by decide +kernel
/-- Rows 304672 to 304679. -/
theorem rows068 : run test 304672 8 = true := by decide +kernel
/-- Rows 304680 to 304687. -/
theorem rows069 : run test 304680 8 = true := by decide +kernel
/-- Rows 304688 to 304695. -/
theorem rows070 : run test 304688 8 = true := by decide +kernel
/-- Rows 304696 to 304703. -/
theorem rows071 : run test 304696 8 = true := by decide +kernel
/-- Rows 304704 to 304711. -/
theorem rows072 : run test 304704 8 = true := by decide +kernel
/-- Rows 304712 to 304719. -/
theorem rows073 : run test 304712 8 = true := by decide +kernel
/-- Rows 304720 to 304727. -/
theorem rows074 : run test 304720 8 = true := by decide +kernel
/-- Rows 304728 to 304735. -/
theorem rows075 : run test 304728 8 = true := by decide +kernel
/-- Rows 304736 to 304743. -/
theorem rows076 : run test 304736 8 = true := by decide +kernel
/-- Rows 304744 to 304751. -/
theorem rows077 : run test 304744 8 = true := by decide +kernel
/-- Rows 304752 to 304759. -/
theorem rows078 : run test 304752 8 = true := by decide +kernel
/-- Rows 304760 to 304767. -/
theorem rows079 : run test 304760 8 = true := by decide +kernel
/-- Rows 304768 to 304775. -/
theorem rows080 : run test 304768 8 = true := by decide +kernel
/-- Rows 304776 to 304783. -/
theorem rows081 : run test 304776 8 = true := by decide +kernel
/-- Rows 304784 to 304791. -/
theorem rows082 : run test 304784 8 = true := by decide +kernel
/-- Rows 304792 to 304799. -/
theorem rows083 : run test 304792 8 = true := by decide +kernel
/-- Rows 304800 to 304807. -/
theorem rows084 : run test 304800 8 = true := by decide +kernel
/-- Rows 304808 to 304815. -/
theorem rows085 : run test 304808 8 = true := by decide +kernel
/-- Rows 304816 to 304823. -/
theorem rows086 : run test 304816 8 = true := by decide +kernel
/-- Rows 304824 to 304831. -/
theorem rows087 : run test 304824 8 = true := by decide +kernel
/-- Rows 304832 to 304839. -/
theorem rows088 : run test 304832 8 = true := by decide +kernel
/-- Rows 304840 to 304847. -/
theorem rows089 : run test 304840 8 = true := by decide +kernel
/-- Rows 304848 to 304855. -/
theorem rows090 : run test 304848 8 = true := by decide +kernel
/-- Rows 304856 to 304863. -/
theorem rows091 : run test 304856 8 = true := by decide +kernel
/-- Rows 304864 to 304871. -/
theorem rows092 : run test 304864 8 = true := by decide +kernel
/-- Rows 304872 to 304879. -/
theorem rows093 : run test 304872 8 = true := by decide +kernel
/-- Rows 304880 to 304887. -/
theorem rows094 : run test 304880 8 = true := by decide +kernel
/-- Rows 304888 to 304895. -/
theorem rows095 : run test 304888 8 = true := by decide +kernel
/-- Rows 304896 to 304903. -/
theorem rows096 : run test 304896 8 = true := by decide +kernel
/-- Rows 304904 to 304911. -/
theorem rows097 : run test 304904 8 = true := by decide +kernel
/-- Rows 304912 to 304919. -/
theorem rows098 : run test 304912 8 = true := by decide +kernel
/-- Rows 304920 to 304927. -/
theorem rows099 : run test 304920 8 = true := by decide +kernel
/-- Rows 304928 to 304935. -/
theorem rows100 : run test 304928 8 = true := by decide +kernel
/-- Rows 304936 to 304943. -/
theorem rows101 : run test 304936 8 = true := by decide +kernel
/-- Rows 304944 to 304951. -/
theorem rows102 : run test 304944 8 = true := by decide +kernel
/-- Rows 304952 to 304959. -/
theorem rows103 : run test 304952 8 = true := by decide +kernel
/-- Rows 304960 to 304967. -/
theorem rows104 : run test 304960 8 = true := by decide +kernel
/-- Rows 304968 to 304975. -/
theorem rows105 : run test 304968 8 = true := by decide +kernel
/-- Rows 304976 to 304983. -/
theorem rows106 : run test 304976 8 = true := by decide +kernel
/-- Rows 304984 to 304991. -/
theorem rows107 : run test 304984 8 = true := by decide +kernel
/-- Rows 304992 to 304999. -/
theorem rows108 : run test 304992 8 = true := by decide +kernel
/-- Rows 305000 to 305007. -/
theorem rows109 : run test 305000 8 = true := by decide +kernel
/-- Rows 305008 to 305015. -/
theorem rows110 : run test 305008 8 = true := by decide +kernel
/-- Rows 305016 to 305023. -/
theorem rows111 : run test 305016 8 = true := by decide +kernel
/-- Rows 305024 to 305031. -/
theorem rows112 : run test 305024 8 = true := by decide +kernel
/-- Rows 305032 to 305039. -/
theorem rows113 : run test 305032 8 = true := by decide +kernel
/-- Rows 305040 to 305047. -/
theorem rows114 : run test 305040 8 = true := by decide +kernel
/-- Rows 305048 to 305055. -/
theorem rows115 : run test 305048 8 = true := by decide +kernel
/-- Rows 305056 to 305063. -/
theorem rows116 : run test 305056 8 = true := by decide +kernel
/-- Rows 305064 to 305071. -/
theorem rows117 : run test 305064 8 = true := by decide +kernel
/-- Rows 305072 to 305079. -/
theorem rows118 : run test 305072 8 = true := by decide +kernel
/-- Rows 305080 to 305087. -/
theorem rows119 : run test 305080 8 = true := by decide +kernel
/-- Rows 305088 to 305095. -/
theorem rows120 : run test 305088 8 = true := by decide +kernel
/-- Rows 305096 to 305103. -/
theorem rows121 : run test 305096 8 = true := by decide +kernel
/-- Rows 305104 to 305111. -/
theorem rows122 : run test 305104 8 = true := by decide +kernel
/-- Rows 305112 to 305119. -/
theorem rows123 : run test 305112 8 = true := by decide +kernel
/-- Rows 305120 to 305127. -/
theorem rows124 : run test 305120 8 = true := by decide +kernel
/-- Rows 305128 to 305135. -/
theorem rows125 : run test 305128 8 = true := by decide +kernel
/-- Rows 305136 to 305143. -/
theorem rows126 : run test 305136 8 = true := by decide +kernel
/-- Rows 305144 to 305151. -/
theorem rows127 : run test 305144 8 = true := by decide +kernel

/-- Rows 304128 to 304255 pass. -/
theorem upto0016 : Upto test 304128 128 :=
  Upto.nil (p := test) (a := 304128) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 304128 to 304383 pass. -/
theorem upto0032 : Upto test 304128 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 304128 to 304511 pass. -/
theorem upto0048 : Upto test 304128 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 304128 to 304639 pass. -/
theorem upto0064 : Upto test 304128 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 304128 to 304767 pass. -/
theorem upto0080 : Upto test 304128 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 304128 to 304895 pass. -/
theorem upto0096 : Upto test 304128 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 304128 to 305023 pass. -/
theorem upto0112 : Upto test 304128 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 304128 to 305151 pass. -/
theorem rows : Upto test 304128 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part297
