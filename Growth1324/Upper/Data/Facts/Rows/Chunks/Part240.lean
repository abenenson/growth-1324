import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part084
import Growth1324.Upper.Data.Rows.Outputs.Part131
import Growth1324.Upper.Data.Rows.Outputs.Part150
import Growth1324.Upper.Data.Rows.Outputs.Part155
import Growth1324.Upper.Data.Rows.Outputs.Part156
import Growth1324.Upper.Data.Rows.Outputs.Part157

/-! Rows 245760 to 246783 of the row test, window 240 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part240` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part240
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[467,468,469,759,760,905,906,935,937,939,941,944,946,948,951,953,959,
    960,961,962,963],[240],[58,94,95,113,116,117,118,119,120],[6552,6555,6556,6558,6559,6562,6566,6567,6568,6569,6570,
    6571,6572,6573,6574,6576,6577,6578,6579,10267,10268,10269,10270,10271,10272,10274,10275,10277,10278,10279,10280,
    10281,10282,10283,10284,10285,10286,10287,10288,10289,11744,11745,11746,11747,11748,11749,11750,11751,11752,11753,
    11754,12096,12097,12098,12099,12100,12101,12102,12111,12112,12113,12114,12115,12124,12125,12126,12127,12128,12138,
    12139,12140,12141,12142,12157,12158,12159,12160,12161,12169,12170,12171,12172,12173,12174,12175,12185,12186,12187,
    12188,12204,12205,12206,12207,12208,12217,12218,12219,12220,12221,12255,12256,12257,12258,12259,12260,12261,12262,
    12263,12264,12265,12266,12267,12268,12269,12270,12271,12272,12273,12274,12275,12276,12277,12278,12279,12280,12281,
    12282,12283,12284,12285,12286,12287,12288,12289,12290,12291,12292,12293,12294,12295,12296,12297,12298,12299,12300,
    12301,12302,12303,12304,12305,12306,12307,12308,12309,12310,12311,12312],[58,94,95,116,117,118,119,120],[532,533,
    534,535,536,537,538,539,727,728,729,730,731,827,828,829,831,833],[39,40],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 941 (.fork 905 (.fork 469 (.fork 468 (.fork 467 (.one 467 Edges.chunk00467) (.one 468
    Edges.chunk00468)) (.one 469 Edges.chunk00469)) (.fork 760 (.fork 759 (.one 759 Edges.chunk00759) (.one 760
    Edges.chunk00760)) (.one 905 Edges.chunk00905))) (.fork 937 (.fork 935 (.fork 906 (.one 906 Edges.chunk00906)
    (.one 935 Edges.chunk00935)) (.one 937 Edges.chunk00937)) (.fork 939 (.one 939 Edges.chunk00939) (.one 941
    Edges.chunk00941)))) (.fork 953 (.fork 948 (.fork 946 (.fork 944 (.one 944 Edges.chunk00944) (.one 946
    Edges.chunk00946)) (.one 948 Edges.chunk00948)) (.fork 951 (.one 951 Edges.chunk00951) (.one 953
    Edges.chunk00953))) (.fork 961 (.fork 960 (.fork 959 (.one 959 Edges.chunk00959) (.one 960 Edges.chunk00960))
    (.one 961 Edges.chunk00961)) (.fork 962 (.one 962 Edges.chunk00962) (.one 963 Edges.chunk00963)))))
  gauge := ChunkTree.get (.one 240 Gauges.chunk00240)
  start := ChunkTree.get (.fork 116 (.fork 95 (.fork 94 (.fork 58 (.one 58 OutputStarts.chunk00058) (.one 94
    OutputStarts.chunk00094)) (.one 95 OutputStarts.chunk00095)) (.fork 113 (.one 113 OutputStarts.chunk00113)
    (.one 116 OutputStarts.chunk00116))) (.fork 118 (.fork 117 (.one 117 OutputStarts.chunk00117) (.one 118
    OutputStarts.chunk00118)) (.fork 119 (.one 119 OutputStarts.chunk00119) (.one 120 OutputStarts.chunk00120))))
  out := ChunkTree.get (.fork 12169 (.fork 10289 (.fork 10267 (.fork 6569 (.fork 6559 (.fork 6556 (.fork 6555
    (.fork 6552 (.one 6552 Outputs.chunk06552) (.one 6555 Outputs.chunk06555)) (.one 6556 Outputs.chunk06556))
    (.fork 6558 (.one 6558 Outputs.chunk06558) (.one 6559 Outputs.chunk06559))) (.fork 6567 (.fork 6566 (.fork 6562
    (.one 6562 Outputs.chunk06562) (.one 6566 Outputs.chunk06566)) (.one 6567 Outputs.chunk06567)) (.fork 6568
    (.one 6568 Outputs.chunk06568) (.one 6569 Outputs.chunk06569)))) (.fork 6574 (.fork 6572 (.fork 6571 (.fork 6570
    (.one 6570 Outputs.chunk06570) (.one 6571 Outputs.chunk06571)) (.one 6572 Outputs.chunk06572)) (.fork 6573
    (.one 6573 Outputs.chunk06573) (.one 6574 Outputs.chunk06574))) (.fork 6578 (.fork 6577 (.fork 6576 (.one 6576
    Outputs.chunk06576) (.one 6577 Outputs.chunk06577)) (.one 6578 Outputs.chunk06578)) (.fork 6579 (.one 6579
    Outputs.chunk06579) (.one 10267 Outputs.chunk10267))))) (.fork 10279 (.fork 10272 (.fork 10270 (.fork 10269
    (.fork 10268 (.one 10268 Outputs.chunk10268) (.one 10269 Outputs.chunk10269)) (.one 10270 Outputs.chunk10270))
    (.fork 10271 (.one 10271 Outputs.chunk10271) (.one 10272 Outputs.chunk10272))) (.fork 10277 (.fork 10275
    (.fork 10274 (.one 10274 Outputs.chunk10274) (.one 10275 Outputs.chunk10275)) (.one 10277 Outputs.chunk10277))
    (.fork 10278 (.one 10278 Outputs.chunk10278) (.one 10279 Outputs.chunk10279)))) (.fork 10284 (.fork 10282
    (.fork 10281 (.fork 10280 (.one 10280 Outputs.chunk10280) (.one 10281 Outputs.chunk10281)) (.one 10282
    Outputs.chunk10282)) (.fork 10283 (.one 10283 Outputs.chunk10283) (.one 10284 Outputs.chunk10284))) (.fork 10287
    (.fork 10286 (.fork 10285 (.one 10285 Outputs.chunk10285) (.one 10286 Outputs.chunk10286)) (.one 10287
    Outputs.chunk10287)) (.fork 10288 (.one 10288 Outputs.chunk10288) (.one 10289 Outputs.chunk10289))))))
    (.fork 12112 (.fork 11753 (.fork 11748 (.fork 11746 (.fork 11745 (.fork 11744 (.one 11744 Outputs.chunk11744)
    (.one 11745 Outputs.chunk11745)) (.one 11746 Outputs.chunk11746)) (.fork 11747 (.one 11747 Outputs.chunk11747)
    (.one 11748 Outputs.chunk11748))) (.fork 11751 (.fork 11750 (.fork 11749 (.one 11749 Outputs.chunk11749)
    (.one 11750 Outputs.chunk11750)) (.one 11751 Outputs.chunk11751)) (.fork 11752 (.one 11752 Outputs.chunk11752)
    (.one 11753 Outputs.chunk11753)))) (.fork 12099 (.fork 12097 (.fork 12096 (.fork 11754 (.one 11754
    Outputs.chunk11754) (.one 12096 Outputs.chunk12096)) (.one 12097 Outputs.chunk12097)) (.fork 12098 (.one 12098
    Outputs.chunk12098) (.one 12099 Outputs.chunk12099))) (.fork 12102 (.fork 12101 (.fork 12100 (.one 12100
    Outputs.chunk12100) (.one 12101 Outputs.chunk12101)) (.one 12102 Outputs.chunk12102)) (.fork 12111 (.one 12111
    Outputs.chunk12111) (.one 12112 Outputs.chunk12112))))) (.fork 12139 (.fork 12125 (.fork 12115 (.fork 12114
    (.fork 12113 (.one 12113 Outputs.chunk12113) (.one 12114 Outputs.chunk12114)) (.one 12115 Outputs.chunk12115))
    (.fork 12124 (.one 12124 Outputs.chunk12124) (.one 12125 Outputs.chunk12125))) (.fork 12128 (.fork 12127
    (.fork 12126 (.one 12126 Outputs.chunk12126) (.one 12127 Outputs.chunk12127)) (.one 12128 Outputs.chunk12128))
    (.fork 12138 (.one 12138 Outputs.chunk12138) (.one 12139 Outputs.chunk12139)))) (.fork 12158 (.fork 12142
    (.fork 12141 (.fork 12140 (.one 12140 Outputs.chunk12140) (.one 12141 Outputs.chunk12141)) (.one 12142
    Outputs.chunk12142)) (.fork 12157 (.one 12157 Outputs.chunk12157) (.one 12158 Outputs.chunk12158))) (.fork 12160
    (.fork 12159 (.one 12159 Outputs.chunk12159) (.one 12160 Outputs.chunk12160)) (.fork 12161 (.one 12161
    Outputs.chunk12161) (.one 12169 Outputs.chunk12169))))))) (.fork 12273 (.fork 12221 (.fork 12188 (.fork 12174
    (.fork 12172 (.fork 12171 (.fork 12170 (.one 12170 Outputs.chunk12170) (.one 12171 Outputs.chunk12171))
    (.one 12172 Outputs.chunk12172)) (.fork 12173 (.one 12173 Outputs.chunk12173) (.one 12174 Outputs.chunk12174)))
    (.fork 12186 (.fork 12185 (.fork 12175 (.one 12175 Outputs.chunk12175) (.one 12185 Outputs.chunk12185))
    (.one 12186 Outputs.chunk12186)) (.fork 12187 (.one 12187 Outputs.chunk12187) (.one 12188 Outputs.chunk12188))))
    (.fork 12208 (.fork 12206 (.fork 12205 (.fork 12204 (.one 12204 Outputs.chunk12204) (.one 12205
    Outputs.chunk12205)) (.one 12206 Outputs.chunk12206)) (.fork 12207 (.one 12207 Outputs.chunk12207) (.one 12208
    Outputs.chunk12208))) (.fork 12219 (.fork 12218 (.fork 12217 (.one 12217 Outputs.chunk12217) (.one 12218
    Outputs.chunk12218)) (.one 12219 Outputs.chunk12219)) (.fork 12220 (.one 12220 Outputs.chunk12220) (.one 12221
    Outputs.chunk12221))))) (.fork 12264 (.fork 12259 (.fork 12257 (.fork 12256 (.fork 12255 (.one 12255
    Outputs.chunk12255) (.one 12256 Outputs.chunk12256)) (.one 12257 Outputs.chunk12257)) (.fork 12258 (.one 12258
    Outputs.chunk12258) (.one 12259 Outputs.chunk12259))) (.fork 12262 (.fork 12261 (.fork 12260 (.one 12260
    Outputs.chunk12260) (.one 12261 Outputs.chunk12261)) (.one 12262 Outputs.chunk12262)) (.fork 12263 (.one 12263
    Outputs.chunk12263) (.one 12264 Outputs.chunk12264)))) (.fork 12269 (.fork 12267 (.fork 12266 (.fork 12265
    (.one 12265 Outputs.chunk12265) (.one 12266 Outputs.chunk12266)) (.one 12267 Outputs.chunk12267)) (.fork 12268
    (.one 12268 Outputs.chunk12268) (.one 12269 Outputs.chunk12269))) (.fork 12271 (.fork 12270 (.one 12270
    Outputs.chunk12270) (.one 12271 Outputs.chunk12271)) (.fork 12272 (.one 12272 Outputs.chunk12272) (.one 12273
    Outputs.chunk12273)))))) (.fork 12293 (.fork 12283 (.fork 12278 (.fork 12276 (.fork 12275 (.fork 12274
    (.one 12274 Outputs.chunk12274) (.one 12275 Outputs.chunk12275)) (.one 12276 Outputs.chunk12276)) (.fork 12277
    (.one 12277 Outputs.chunk12277) (.one 12278 Outputs.chunk12278))) (.fork 12281 (.fork 12280 (.fork 12279
    (.one 12279 Outputs.chunk12279) (.one 12280 Outputs.chunk12280)) (.one 12281 Outputs.chunk12281)) (.fork 12282
    (.one 12282 Outputs.chunk12282) (.one 12283 Outputs.chunk12283)))) (.fork 12288 (.fork 12286 (.fork 12285
    (.fork 12284 (.one 12284 Outputs.chunk12284) (.one 12285 Outputs.chunk12285)) (.one 12286 Outputs.chunk12286))
    (.fork 12287 (.one 12287 Outputs.chunk12287) (.one 12288 Outputs.chunk12288))) (.fork 12291 (.fork 12290
    (.fork 12289 (.one 12289 Outputs.chunk12289) (.one 12290 Outputs.chunk12290)) (.one 12291 Outputs.chunk12291))
    (.fork 12292 (.one 12292 Outputs.chunk12292) (.one 12293 Outputs.chunk12293))))) (.fork 12303 (.fork 12298
    (.fork 12296 (.fork 12295 (.fork 12294 (.one 12294 Outputs.chunk12294) (.one 12295 Outputs.chunk12295))
    (.one 12296 Outputs.chunk12296)) (.fork 12297 (.one 12297 Outputs.chunk12297) (.one 12298 Outputs.chunk12298)))
    (.fork 12301 (.fork 12300 (.fork 12299 (.one 12299 Outputs.chunk12299) (.one 12300 Outputs.chunk12300))
    (.one 12301 Outputs.chunk12301)) (.fork 12302 (.one 12302 Outputs.chunk12302) (.one 12303 Outputs.chunk12303))))
    (.fork 12308 (.fork 12306 (.fork 12305 (.fork 12304 (.one 12304 Outputs.chunk12304) (.one 12305
    Outputs.chunk12305)) (.one 12306 Outputs.chunk12306)) (.fork 12307 (.one 12307 Outputs.chunk12307) (.one 12308
    Outputs.chunk12308))) (.fork 12310 (.fork 12309 (.one 12309 Outputs.chunk12309) (.one 12310 Outputs.chunk12310))
    (.fork 12311 (.one 12311 Outputs.chunk12311) (.one 12312 Outputs.chunk12312))))))))
  cstart := ChunkTree.get (.fork 116 (.fork 94 (.fork 58 (.one 58 CopyStarts.chunk00058) (.one 94
    CopyStarts.chunk00094)) (.fork 95 (.one 95 CopyStarts.chunk00095) (.one 116 CopyStarts.chunk00116))) (.fork 118
    (.fork 117 (.one 117 CopyStarts.chunk00117) (.one 118 CopyStarts.chunk00118)) (.fork 119 (.one 119
    CopyStarts.chunk00119) (.one 120 CopyStarts.chunk00120))))
  copy := ChunkTree.get (.fork 727 (.fork 536 (.fork 534 (.fork 533 (.fork 532 (.one 532 Copies.chunk00532) (.one 533
    Copies.chunk00533)) (.one 534 Copies.chunk00534)) (.fork 535 (.one 535 Copies.chunk00535) (.one 536
    Copies.chunk00536))) (.fork 538 (.fork 537 (.one 537 Copies.chunk00537) (.one 538 Copies.chunk00538)) (.fork 539
    (.one 539 Copies.chunk00539) (.one 727 Copies.chunk00727)))) (.fork 827 (.fork 730 (.fork 729 (.fork 728
    (.one 728 Copies.chunk00728) (.one 729 Copies.chunk00729)) (.one 730 Copies.chunk00730)) (.fork 731 (.one 731
    Copies.chunk00731) (.one 827 Copies.chunk00827))) (.fork 829 (.fork 828 (.one 828 Copies.chunk00828) (.one 829
    Copies.chunk00829)) (.fork 831 (.one 831 Copies.chunk00831) (.one 833 Copies.chunk00833)))))
  label := ChunkTree.get (.fork 39 (.one 39 Labels.chunk00039) (.one 40 Labels.chunk00040))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 245760 to 245767. -/
theorem rows000 : run test 245760 8 = true := by decide +kernel
/-- Rows 245768 to 245775. -/
theorem rows001 : run test 245768 8 = true := by decide +kernel
/-- Rows 245776 to 245783. -/
theorem rows002 : run test 245776 8 = true := by decide +kernel
/-- Rows 245784 to 245791. -/
theorem rows003 : run test 245784 8 = true := by decide +kernel
/-- Rows 245792 to 245799. -/
theorem rows004 : run test 245792 8 = true := by decide +kernel
/-- Rows 245800 to 245807. -/
theorem rows005 : run test 245800 8 = true := by decide +kernel
/-- Rows 245808 to 245815. -/
theorem rows006 : run test 245808 8 = true := by decide +kernel
/-- Rows 245816 to 245823. -/
theorem rows007 : run test 245816 8 = true := by decide +kernel
/-- Rows 245824 to 245831. -/
theorem rows008 : run test 245824 8 = true := by decide +kernel
/-- Rows 245832 to 245839. -/
theorem rows009 : run test 245832 8 = true := by decide +kernel
/-- Rows 245840 to 245847. -/
theorem rows010 : run test 245840 8 = true := by decide +kernel
/-- Rows 245848 to 245855. -/
theorem rows011 : run test 245848 8 = true := by decide +kernel
/-- Rows 245856 to 245863. -/
theorem rows012 : run test 245856 8 = true := by decide +kernel
/-- Rows 245864 to 245871. -/
theorem rows013 : run test 245864 8 = true := by decide +kernel
/-- Rows 245872 to 245879. -/
theorem rows014 : run test 245872 8 = true := by decide +kernel
/-- Rows 245880 to 245887. -/
theorem rows015 : run test 245880 8 = true := by decide +kernel
/-- Rows 245888 to 245895. -/
theorem rows016 : run test 245888 8 = true := by decide +kernel
/-- Rows 245896 to 245903. -/
theorem rows017 : run test 245896 8 = true := by decide +kernel
/-- Rows 245904 to 245911. -/
theorem rows018 : run test 245904 8 = true := by decide +kernel
/-- Rows 245912 to 245919. -/
theorem rows019 : run test 245912 8 = true := by decide +kernel
/-- Rows 245920 to 245927. -/
theorem rows020 : run test 245920 8 = true := by decide +kernel
/-- Rows 245928 to 245935. -/
theorem rows021 : run test 245928 8 = true := by decide +kernel
/-- Rows 245936 to 245943. -/
theorem rows022 : run test 245936 8 = true := by decide +kernel
/-- Rows 245944 to 245951. -/
theorem rows023 : run test 245944 8 = true := by decide +kernel
/-- Rows 245952 to 245959. -/
theorem rows024 : run test 245952 8 = true := by decide +kernel
/-- Rows 245960 to 245967. -/
theorem rows025 : run test 245960 8 = true := by decide +kernel
/-- Rows 245968 to 245975. -/
theorem rows026 : run test 245968 8 = true := by decide +kernel
/-- Rows 245976 to 245983. -/
theorem rows027 : run test 245976 8 = true := by decide +kernel
/-- Rows 245984 to 245991. -/
theorem rows028 : run test 245984 8 = true := by decide +kernel
/-- Rows 245992 to 245999. -/
theorem rows029 : run test 245992 8 = true := by decide +kernel
/-- Rows 246000 to 246007. -/
theorem rows030 : run test 246000 8 = true := by decide +kernel
/-- Rows 246008 to 246015. -/
theorem rows031 : run test 246008 8 = true := by decide +kernel
/-- Rows 246016 to 246023. -/
theorem rows032 : run test 246016 8 = true := by decide +kernel
/-- Rows 246024 to 246031. -/
theorem rows033 : run test 246024 8 = true := by decide +kernel
/-- Rows 246032 to 246039. -/
theorem rows034 : run test 246032 8 = true := by decide +kernel
/-- Rows 246040 to 246047. -/
theorem rows035 : run test 246040 8 = true := by decide +kernel
/-- Rows 246048 to 246055. -/
theorem rows036 : run test 246048 8 = true := by decide +kernel
/-- Rows 246056 to 246063. -/
theorem rows037 : run test 246056 8 = true := by decide +kernel
/-- Rows 246064 to 246071. -/
theorem rows038 : run test 246064 8 = true := by decide +kernel
/-- Rows 246072 to 246079. -/
theorem rows039 : run test 246072 8 = true := by decide +kernel
/-- Rows 246080 to 246087. -/
theorem rows040 : run test 246080 8 = true := by decide +kernel
/-- Rows 246088 to 246095. -/
theorem rows041 : run test 246088 8 = true := by decide +kernel
/-- Rows 246096 to 246103. -/
theorem rows042 : run test 246096 8 = true := by decide +kernel
/-- Rows 246104 to 246111. -/
theorem rows043 : run test 246104 8 = true := by decide +kernel
/-- Rows 246112 to 246119. -/
theorem rows044 : run test 246112 8 = true := by decide +kernel
/-- Rows 246120 to 246127. -/
theorem rows045 : run test 246120 8 = true := by decide +kernel
/-- Rows 246128 to 246135. -/
theorem rows046 : run test 246128 8 = true := by decide +kernel
/-- Rows 246136 to 246143. -/
theorem rows047 : run test 246136 8 = true := by decide +kernel
/-- Rows 246144 to 246151. -/
theorem rows048 : run test 246144 8 = true := by decide +kernel
/-- Rows 246152 to 246159. -/
theorem rows049 : run test 246152 8 = true := by decide +kernel
/-- Rows 246160 to 246167. -/
theorem rows050 : run test 246160 8 = true := by decide +kernel
/-- Rows 246168 to 246175. -/
theorem rows051 : run test 246168 8 = true := by decide +kernel
/-- Rows 246176 to 246183. -/
theorem rows052 : run test 246176 8 = true := by decide +kernel
/-- Rows 246184 to 246191. -/
theorem rows053 : run test 246184 8 = true := by decide +kernel
/-- Rows 246192 to 246199. -/
theorem rows054 : run test 246192 8 = true := by decide +kernel
/-- Rows 246200 to 246207. -/
theorem rows055 : run test 246200 8 = true := by decide +kernel
/-- Rows 246208 to 246215. -/
theorem rows056 : run test 246208 8 = true := by decide +kernel
/-- Rows 246216 to 246223. -/
theorem rows057 : run test 246216 8 = true := by decide +kernel
/-- Rows 246224 to 246231. -/
theorem rows058 : run test 246224 8 = true := by decide +kernel
/-- Rows 246232 to 246239. -/
theorem rows059 : run test 246232 8 = true := by decide +kernel
/-- Rows 246240 to 246247. -/
theorem rows060 : run test 246240 8 = true := by decide +kernel
/-- Rows 246248 to 246255. -/
theorem rows061 : run test 246248 8 = true := by decide +kernel
/-- Rows 246256 to 246263. -/
theorem rows062 : run test 246256 8 = true := by decide +kernel
/-- Rows 246264 to 246271. -/
theorem rows063 : run test 246264 8 = true := by decide +kernel
/-- Rows 246272 to 246279. -/
theorem rows064 : run test 246272 8 = true := by decide +kernel
/-- Rows 246280 to 246287. -/
theorem rows065 : run test 246280 8 = true := by decide +kernel
/-- Rows 246288 to 246295. -/
theorem rows066 : run test 246288 8 = true := by decide +kernel
/-- Rows 246296 to 246303. -/
theorem rows067 : run test 246296 8 = true := by decide +kernel
/-- Rows 246304 to 246311. -/
theorem rows068 : run test 246304 8 = true := by decide +kernel
/-- Rows 246312 to 246319. -/
theorem rows069 : run test 246312 8 = true := by decide +kernel
/-- Rows 246320 to 246327. -/
theorem rows070 : run test 246320 8 = true := by decide +kernel
/-- Rows 246328 to 246335. -/
theorem rows071 : run test 246328 8 = true := by decide +kernel
/-- Rows 246336 to 246343. -/
theorem rows072 : run test 246336 8 = true := by decide +kernel
/-- Rows 246344 to 246351. -/
theorem rows073 : run test 246344 8 = true := by decide +kernel
/-- Rows 246352 to 246359. -/
theorem rows074 : run test 246352 8 = true := by decide +kernel
/-- Rows 246360 to 246367. -/
theorem rows075 : run test 246360 8 = true := by decide +kernel
/-- Rows 246368 to 246375. -/
theorem rows076 : run test 246368 8 = true := by decide +kernel
/-- Rows 246376 to 246383. -/
theorem rows077 : run test 246376 8 = true := by decide +kernel
/-- Rows 246384 to 246391. -/
theorem rows078 : run test 246384 8 = true := by decide +kernel
/-- Rows 246392 to 246399. -/
theorem rows079 : run test 246392 8 = true := by decide +kernel
/-- Rows 246400 to 246407. -/
theorem rows080 : run test 246400 8 = true := by decide +kernel
/-- Rows 246408 to 246415. -/
theorem rows081 : run test 246408 8 = true := by decide +kernel
/-- Rows 246416 to 246423. -/
theorem rows082 : run test 246416 8 = true := by decide +kernel
/-- Rows 246424 to 246431. -/
theorem rows083 : run test 246424 8 = true := by decide +kernel
/-- Rows 246432 to 246439. -/
theorem rows084 : run test 246432 8 = true := by decide +kernel
/-- Rows 246440 to 246447. -/
theorem rows085 : run test 246440 8 = true := by decide +kernel
/-- Rows 246448 to 246455. -/
theorem rows086 : run test 246448 8 = true := by decide +kernel
/-- Rows 246456 to 246463. -/
theorem rows087 : run test 246456 8 = true := by decide +kernel
/-- Rows 246464 to 246471. -/
theorem rows088 : run test 246464 8 = true := by decide +kernel
/-- Rows 246472 to 246479. -/
theorem rows089 : run test 246472 8 = true := by decide +kernel
/-- Rows 246480 to 246487. -/
theorem rows090 : run test 246480 8 = true := by decide +kernel
/-- Rows 246488 to 246495. -/
theorem rows091 : run test 246488 8 = true := by decide +kernel
/-- Rows 246496 to 246503. -/
theorem rows092 : run test 246496 8 = true := by decide +kernel
/-- Rows 246504 to 246511. -/
theorem rows093 : run test 246504 8 = true := by decide +kernel
/-- Rows 246512 to 246519. -/
theorem rows094 : run test 246512 8 = true := by decide +kernel
/-- Rows 246520 to 246527. -/
theorem rows095 : run test 246520 8 = true := by decide +kernel
/-- Rows 246528 to 246535. -/
theorem rows096 : run test 246528 8 = true := by decide +kernel
/-- Rows 246536 to 246543. -/
theorem rows097 : run test 246536 8 = true := by decide +kernel
/-- Rows 246544 to 246551. -/
theorem rows098 : run test 246544 8 = true := by decide +kernel
/-- Rows 246552 to 246559. -/
theorem rows099 : run test 246552 8 = true := by decide +kernel
/-- Rows 246560 to 246567. -/
theorem rows100 : run test 246560 8 = true := by decide +kernel
/-- Rows 246568 to 246575. -/
theorem rows101 : run test 246568 8 = true := by decide +kernel
/-- Rows 246576 to 246583. -/
theorem rows102 : run test 246576 8 = true := by decide +kernel
/-- Rows 246584 to 246591. -/
theorem rows103 : run test 246584 8 = true := by decide +kernel
/-- Rows 246592 to 246599. -/
theorem rows104 : run test 246592 8 = true := by decide +kernel
/-- Rows 246600 to 246607. -/
theorem rows105 : run test 246600 8 = true := by decide +kernel
/-- Rows 246608 to 246615. -/
theorem rows106 : run test 246608 8 = true := by decide +kernel
/-- Rows 246616 to 246623. -/
theorem rows107 : run test 246616 8 = true := by decide +kernel
/-- Rows 246624 to 246631. -/
theorem rows108 : run test 246624 8 = true := by decide +kernel
/-- Rows 246632 to 246639. -/
theorem rows109 : run test 246632 8 = true := by decide +kernel
/-- Rows 246640 to 246647. -/
theorem rows110 : run test 246640 8 = true := by decide +kernel
/-- Rows 246648 to 246655. -/
theorem rows111 : run test 246648 8 = true := by decide +kernel
/-- Rows 246656 to 246663. -/
theorem rows112 : run test 246656 8 = true := by decide +kernel
/-- Rows 246664 to 246671. -/
theorem rows113 : run test 246664 8 = true := by decide +kernel
/-- Rows 246672 to 246679. -/
theorem rows114 : run test 246672 8 = true := by decide +kernel
/-- Rows 246680 to 246687. -/
theorem rows115 : run test 246680 8 = true := by decide +kernel
/-- Rows 246688 to 246695. -/
theorem rows116 : run test 246688 8 = true := by decide +kernel
/-- Rows 246696 to 246703. -/
theorem rows117 : run test 246696 8 = true := by decide +kernel
/-- Rows 246704 to 246711. -/
theorem rows118 : run test 246704 8 = true := by decide +kernel
/-- Rows 246712 to 246719. -/
theorem rows119 : run test 246712 8 = true := by decide +kernel
/-- Rows 246720 to 246727. -/
theorem rows120 : run test 246720 8 = true := by decide +kernel
/-- Rows 246728 to 246735. -/
theorem rows121 : run test 246728 8 = true := by decide +kernel
/-- Rows 246736 to 246743. -/
theorem rows122 : run test 246736 8 = true := by decide +kernel
/-- Rows 246744 to 246751. -/
theorem rows123 : run test 246744 8 = true := by decide +kernel
/-- Rows 246752 to 246759. -/
theorem rows124 : run test 246752 8 = true := by decide +kernel
/-- Rows 246760 to 246767. -/
theorem rows125 : run test 246760 8 = true := by decide +kernel
/-- Rows 246768 to 246775. -/
theorem rows126 : run test 246768 8 = true := by decide +kernel
/-- Rows 246776 to 246783. -/
theorem rows127 : run test 246776 8 = true := by decide +kernel

/-- Rows 245760 to 245887 pass. -/
theorem upto0016 : Upto test 245760 128 :=
  Upto.nil (p := test) (a := 245760) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 245760 to 246015 pass. -/
theorem upto0032 : Upto test 245760 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 245760 to 246143 pass. -/
theorem upto0048 : Upto test 245760 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 245760 to 246271 pass. -/
theorem upto0064 : Upto test 245760 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 245760 to 246399 pass. -/
theorem upto0080 : Upto test 245760 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 245760 to 246527 pass. -/
theorem upto0096 : Upto test 245760 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 245760 to 246655 pass. -/
theorem upto0112 : Upto test 245760 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 245760 to 246783 pass. -/
theorem rows : Upto test 245760 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part240
