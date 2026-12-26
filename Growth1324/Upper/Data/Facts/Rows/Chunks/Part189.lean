import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part083
import Growth1324.Upper.Data.Rows.Outputs.Part084
import Growth1324.Upper.Data.Rows.Outputs.Part129
import Growth1324.Upper.Data.Rows.Outputs.Part130
import Growth1324.Upper.Data.Rows.Outputs.Part131

/-! Rows 193536 to 194559 of the row test, window 189 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part189` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part189
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[467,468,742,743,745,746,748,750,752,755,756,757,758,759],[189],[58,
    92,93,94,95],[6548,6549,6552,6555,6556,6558,6559,6561,6562,10094,10095,10096,10097,10098,10099,10100,10101,10102,
    10103,10104,10105,10106,10107,10108,10109,10110,10111,10112,10113,10114,10115,10116,10117,10118,10119,10120,10121,
    10122,10123,10124,10125,10126,10133,10134,10135,10136,10137,10138,10139,10140,10141,10142,10143,10144,10145,10146,
    10147,10148,10149,10150,10151,10152,10153,10154,10155,10156,10157,10158,10159,10160,10161,10162,10163,10164,10165,
    10171,10172,10173,10174,10175,10176,10177,10178,10179,10180,10181,10182,10183,10184,10185,10186,10193,10194,10195,
    10196,10197,10198,10199,10200,10206,10207,10208,10209,10210,10211,10212,10213,10226,10227,10228,10229,10230,10231,
    10232,10233,10234,10235,10236,10237,10238,10239,10240,10241,10242,10243,10244,10245,10246,10247,10248,10249,10250,
    10251,10252,10253,10254,10255,10256,10257,10258,10259,10260,10261,10262,10263,10264,10265,10266,10267,10268,10269,
    10270,10271,10272,10273,10274,10275,10276],[58,92,93,94,95],[531,532,534,535,536,537,716,717,718,719,720,721,722,
    723,724,726,727,728,729,730],[30,31],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 748 (.fork 743 (.fork 468 (.fork 467 (.one 467 Edges.chunk00467) (.one 468
    Edges.chunk00468)) (.fork 742 (.one 742 Edges.chunk00742) (.one 743 Edges.chunk00743))) (.fork 746 (.fork 745
    (.one 745 Edges.chunk00745) (.one 746 Edges.chunk00746)) (.one 748 Edges.chunk00748))) (.fork 756 (.fork 752
    (.fork 750 (.one 750 Edges.chunk00750) (.one 752 Edges.chunk00752)) (.fork 755 (.one 755 Edges.chunk00755)
    (.one 756 Edges.chunk00756))) (.fork 758 (.fork 757 (.one 757 Edges.chunk00757) (.one 758 Edges.chunk00758))
    (.one 759 Edges.chunk00759))))
  gauge := ChunkTree.get (.one 189 Gauges.chunk00189)
  start := ChunkTree.get (.fork 93 (.fork 92 (.fork 58 (.one 58 OutputStarts.chunk00058) (.one 92
    OutputStarts.chunk00092)) (.one 93 OutputStarts.chunk00093)) (.fork 94 (.one 94 OutputStarts.chunk00094) (.one 95
    OutputStarts.chunk00095)))
  out := ChunkTree.get (.fork 10174 (.fork 10124 (.fork 10104 (.fork 10094 (.fork 6556 (.fork 6552 (.fork 6549
    (.fork 6548 (.one 6548 Outputs.chunk06548) (.one 6549 Outputs.chunk06549)) (.one 6552 Outputs.chunk06552))
    (.fork 6555 (.one 6555 Outputs.chunk06555) (.one 6556 Outputs.chunk06556))) (.fork 6561 (.fork 6559 (.fork 6558
    (.one 6558 Outputs.chunk06558) (.one 6559 Outputs.chunk06559)) (.one 6561 Outputs.chunk06561)) (.fork 6562
    (.one 6562 Outputs.chunk06562) (.one 10094 Outputs.chunk10094)))) (.fork 10099 (.fork 10097 (.fork 10096
    (.fork 10095 (.one 10095 Outputs.chunk10095) (.one 10096 Outputs.chunk10096)) (.one 10097 Outputs.chunk10097))
    (.fork 10098 (.one 10098 Outputs.chunk10098) (.one 10099 Outputs.chunk10099))) (.fork 10102 (.fork 10101
    (.fork 10100 (.one 10100 Outputs.chunk10100) (.one 10101 Outputs.chunk10101)) (.one 10102 Outputs.chunk10102))
    (.fork 10103 (.one 10103 Outputs.chunk10103) (.one 10104 Outputs.chunk10104))))) (.fork 10114 (.fork 10109
    (.fork 10107 (.fork 10106 (.fork 10105 (.one 10105 Outputs.chunk10105) (.one 10106 Outputs.chunk10106))
    (.one 10107 Outputs.chunk10107)) (.fork 10108 (.one 10108 Outputs.chunk10108) (.one 10109 Outputs.chunk10109)))
    (.fork 10112 (.fork 10111 (.fork 10110 (.one 10110 Outputs.chunk10110) (.one 10111 Outputs.chunk10111))
    (.one 10112 Outputs.chunk10112)) (.fork 10113 (.one 10113 Outputs.chunk10113) (.one 10114 Outputs.chunk10114))))
    (.fork 10119 (.fork 10117 (.fork 10116 (.fork 10115 (.one 10115 Outputs.chunk10115) (.one 10116
    Outputs.chunk10116)) (.one 10117 Outputs.chunk10117)) (.fork 10118 (.one 10118 Outputs.chunk10118) (.one 10119
    Outputs.chunk10119))) (.fork 10122 (.fork 10121 (.fork 10120 (.one 10120 Outputs.chunk10120) (.one 10121
    Outputs.chunk10121)) (.one 10122 Outputs.chunk10122)) (.fork 10123 (.one 10123 Outputs.chunk10123) (.one 10124
    Outputs.chunk10124)))))) (.fork 10150 (.fork 10140 (.fork 10135 (.fork 10133 (.fork 10126 (.fork 10125
    (.one 10125 Outputs.chunk10125) (.one 10126 Outputs.chunk10126)) (.one 10133 Outputs.chunk10133)) (.fork 10134
    (.one 10134 Outputs.chunk10134) (.one 10135 Outputs.chunk10135))) (.fork 10138 (.fork 10137 (.fork 10136
    (.one 10136 Outputs.chunk10136) (.one 10137 Outputs.chunk10137)) (.one 10138 Outputs.chunk10138)) (.fork 10139
    (.one 10139 Outputs.chunk10139) (.one 10140 Outputs.chunk10140)))) (.fork 10145 (.fork 10143 (.fork 10142
    (.fork 10141 (.one 10141 Outputs.chunk10141) (.one 10142 Outputs.chunk10142)) (.one 10143 Outputs.chunk10143))
    (.fork 10144 (.one 10144 Outputs.chunk10144) (.one 10145 Outputs.chunk10145))) (.fork 10148 (.fork 10147
    (.fork 10146 (.one 10146 Outputs.chunk10146) (.one 10147 Outputs.chunk10147)) (.one 10148 Outputs.chunk10148))
    (.fork 10149 (.one 10149 Outputs.chunk10149) (.one 10150 Outputs.chunk10150))))) (.fork 10160 (.fork 10155
    (.fork 10153 (.fork 10152 (.fork 10151 (.one 10151 Outputs.chunk10151) (.one 10152 Outputs.chunk10152))
    (.one 10153 Outputs.chunk10153)) (.fork 10154 (.one 10154 Outputs.chunk10154) (.one 10155 Outputs.chunk10155)))
    (.fork 10158 (.fork 10157 (.fork 10156 (.one 10156 Outputs.chunk10156) (.one 10157 Outputs.chunk10157))
    (.one 10158 Outputs.chunk10158)) (.fork 10159 (.one 10159 Outputs.chunk10159) (.one 10160 Outputs.chunk10160))))
    (.fork 10165 (.fork 10163 (.fork 10162 (.fork 10161 (.one 10161 Outputs.chunk10161) (.one 10162
    Outputs.chunk10162)) (.one 10163 Outputs.chunk10163)) (.fork 10164 (.one 10164 Outputs.chunk10164) (.one 10165
    Outputs.chunk10165))) (.fork 10172 (.fork 10171 (.one 10171 Outputs.chunk10171) (.one 10172 Outputs.chunk10172))
    (.fork 10173 (.one 10173 Outputs.chunk10173) (.one 10174 Outputs.chunk10174))))))) (.fork 10237 (.fork 10200
    (.fork 10184 (.fork 10179 (.fork 10177 (.fork 10176 (.fork 10175 (.one 10175 Outputs.chunk10175) (.one 10176
    Outputs.chunk10176)) (.one 10177 Outputs.chunk10177)) (.fork 10178 (.one 10178 Outputs.chunk10178) (.one 10179
    Outputs.chunk10179))) (.fork 10182 (.fork 10181 (.fork 10180 (.one 10180 Outputs.chunk10180) (.one 10181
    Outputs.chunk10181)) (.one 10182 Outputs.chunk10182)) (.fork 10183 (.one 10183 Outputs.chunk10183) (.one 10184
    Outputs.chunk10184)))) (.fork 10195 (.fork 10193 (.fork 10186 (.fork 10185 (.one 10185 Outputs.chunk10185)
    (.one 10186 Outputs.chunk10186)) (.one 10193 Outputs.chunk10193)) (.fork 10194 (.one 10194 Outputs.chunk10194)
    (.one 10195 Outputs.chunk10195))) (.fork 10198 (.fork 10197 (.fork 10196 (.one 10196 Outputs.chunk10196)
    (.one 10197 Outputs.chunk10197)) (.one 10198 Outputs.chunk10198)) (.fork 10199 (.one 10199 Outputs.chunk10199)
    (.one 10200 Outputs.chunk10200))))) (.fork 10227 (.fork 10210 (.fork 10208 (.fork 10207 (.fork 10206 (.one 10206
    Outputs.chunk10206) (.one 10207 Outputs.chunk10207)) (.one 10208 Outputs.chunk10208)) (.fork 10209 (.one 10209
    Outputs.chunk10209) (.one 10210 Outputs.chunk10210))) (.fork 10213 (.fork 10212 (.fork 10211 (.one 10211
    Outputs.chunk10211) (.one 10212 Outputs.chunk10212)) (.one 10213 Outputs.chunk10213)) (.fork 10226 (.one 10226
    Outputs.chunk10226) (.one 10227 Outputs.chunk10227)))) (.fork 10232 (.fork 10230 (.fork 10229 (.fork 10228
    (.one 10228 Outputs.chunk10228) (.one 10229 Outputs.chunk10229)) (.one 10230 Outputs.chunk10230)) (.fork 10231
    (.one 10231 Outputs.chunk10231) (.one 10232 Outputs.chunk10232))) (.fork 10235 (.fork 10234 (.fork 10233
    (.one 10233 Outputs.chunk10233) (.one 10234 Outputs.chunk10234)) (.one 10235 Outputs.chunk10235)) (.fork 10236
    (.one 10236 Outputs.chunk10236) (.one 10237 Outputs.chunk10237)))))) (.fork 10257 (.fork 10247 (.fork 10242
    (.fork 10240 (.fork 10239 (.fork 10238 (.one 10238 Outputs.chunk10238) (.one 10239 Outputs.chunk10239))
    (.one 10240 Outputs.chunk10240)) (.fork 10241 (.one 10241 Outputs.chunk10241) (.one 10242 Outputs.chunk10242)))
    (.fork 10245 (.fork 10244 (.fork 10243 (.one 10243 Outputs.chunk10243) (.one 10244 Outputs.chunk10244))
    (.one 10245 Outputs.chunk10245)) (.fork 10246 (.one 10246 Outputs.chunk10246) (.one 10247 Outputs.chunk10247))))
    (.fork 10252 (.fork 10250 (.fork 10249 (.fork 10248 (.one 10248 Outputs.chunk10248) (.one 10249
    Outputs.chunk10249)) (.one 10250 Outputs.chunk10250)) (.fork 10251 (.one 10251 Outputs.chunk10251) (.one 10252
    Outputs.chunk10252))) (.fork 10255 (.fork 10254 (.fork 10253 (.one 10253 Outputs.chunk10253) (.one 10254
    Outputs.chunk10254)) (.one 10255 Outputs.chunk10255)) (.fork 10256 (.one 10256 Outputs.chunk10256) (.one 10257
    Outputs.chunk10257))))) (.fork 10267 (.fork 10262 (.fork 10260 (.fork 10259 (.fork 10258 (.one 10258
    Outputs.chunk10258) (.one 10259 Outputs.chunk10259)) (.one 10260 Outputs.chunk10260)) (.fork 10261 (.one 10261
    Outputs.chunk10261) (.one 10262 Outputs.chunk10262))) (.fork 10265 (.fork 10264 (.fork 10263 (.one 10263
    Outputs.chunk10263) (.one 10264 Outputs.chunk10264)) (.one 10265 Outputs.chunk10265)) (.fork 10266 (.one 10266
    Outputs.chunk10266) (.one 10267 Outputs.chunk10267)))) (.fork 10272 (.fork 10270 (.fork 10269 (.fork 10268
    (.one 10268 Outputs.chunk10268) (.one 10269 Outputs.chunk10269)) (.one 10270 Outputs.chunk10270)) (.fork 10271
    (.one 10271 Outputs.chunk10271) (.one 10272 Outputs.chunk10272))) (.fork 10274 (.fork 10273 (.one 10273
    Outputs.chunk10273) (.one 10274 Outputs.chunk10274)) (.fork 10275 (.one 10275 Outputs.chunk10275) (.one 10276
    Outputs.chunk10276))))))))
  cstart := ChunkTree.get (.fork 93 (.fork 92 (.fork 58 (.one 58 CopyStarts.chunk00058) (.one 92
    CopyStarts.chunk00092)) (.one 93 CopyStarts.chunk00093)) (.fork 94 (.one 94 CopyStarts.chunk00094) (.one 95
    CopyStarts.chunk00095)))
  copy := ChunkTree.get (.fork 719 (.fork 536 (.fork 534 (.fork 532 (.fork 531 (.one 531 Copies.chunk00531) (.one 532
    Copies.chunk00532)) (.one 534 Copies.chunk00534)) (.fork 535 (.one 535 Copies.chunk00535) (.one 536
    Copies.chunk00536))) (.fork 717 (.fork 716 (.fork 537 (.one 537 Copies.chunk00537) (.one 716 Copies.chunk00716))
    (.one 717 Copies.chunk00717)) (.fork 718 (.one 718 Copies.chunk00718) (.one 719 Copies.chunk00719)))) (.fork 724
    (.fork 722 (.fork 721 (.fork 720 (.one 720 Copies.chunk00720) (.one 721 Copies.chunk00721)) (.one 722
    Copies.chunk00722)) (.fork 723 (.one 723 Copies.chunk00723) (.one 724 Copies.chunk00724))) (.fork 728 (.fork 727
    (.fork 726 (.one 726 Copies.chunk00726) (.one 727 Copies.chunk00727)) (.one 728 Copies.chunk00728)) (.fork 729
    (.one 729 Copies.chunk00729) (.one 730 Copies.chunk00730)))))
  label := ChunkTree.get (.fork 30 (.one 30 Labels.chunk00030) (.one 31 Labels.chunk00031))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 193536 to 193543. -/
theorem rows000 : run test 193536 8 = true := by decide +kernel
/-- Rows 193544 to 193551. -/
theorem rows001 : run test 193544 8 = true := by decide +kernel
/-- Rows 193552 to 193559. -/
theorem rows002 : run test 193552 8 = true := by decide +kernel
/-- Rows 193560 to 193567. -/
theorem rows003 : run test 193560 8 = true := by decide +kernel
/-- Rows 193568 to 193575. -/
theorem rows004 : run test 193568 8 = true := by decide +kernel
/-- Rows 193576 to 193583. -/
theorem rows005 : run test 193576 8 = true := by decide +kernel
/-- Rows 193584 to 193591. -/
theorem rows006 : run test 193584 8 = true := by decide +kernel
/-- Rows 193592 to 193599. -/
theorem rows007 : run test 193592 8 = true := by decide +kernel
/-- Rows 193600 to 193607. -/
theorem rows008 : run test 193600 8 = true := by decide +kernel
/-- Rows 193608 to 193615. -/
theorem rows009 : run test 193608 8 = true := by decide +kernel
/-- Rows 193616 to 193623. -/
theorem rows010 : run test 193616 8 = true := by decide +kernel
/-- Rows 193624 to 193631. -/
theorem rows011 : run test 193624 8 = true := by decide +kernel
/-- Rows 193632 to 193639. -/
theorem rows012 : run test 193632 8 = true := by decide +kernel
/-- Rows 193640 to 193647. -/
theorem rows013 : run test 193640 8 = true := by decide +kernel
/-- Rows 193648 to 193655. -/
theorem rows014 : run test 193648 8 = true := by decide +kernel
/-- Rows 193656 to 193663. -/
theorem rows015 : run test 193656 8 = true := by decide +kernel
/-- Rows 193664 to 193671. -/
theorem rows016 : run test 193664 8 = true := by decide +kernel
/-- Rows 193672 to 193679. -/
theorem rows017 : run test 193672 8 = true := by decide +kernel
/-- Rows 193680 to 193687. -/
theorem rows018 : run test 193680 8 = true := by decide +kernel
/-- Rows 193688 to 193695. -/
theorem rows019 : run test 193688 8 = true := by decide +kernel
/-- Rows 193696 to 193703. -/
theorem rows020 : run test 193696 8 = true := by decide +kernel
/-- Rows 193704 to 193711. -/
theorem rows021 : run test 193704 8 = true := by decide +kernel
/-- Rows 193712 to 193719. -/
theorem rows022 : run test 193712 8 = true := by decide +kernel
/-- Rows 193720 to 193727. -/
theorem rows023 : run test 193720 8 = true := by decide +kernel
/-- Rows 193728 to 193735. -/
theorem rows024 : run test 193728 8 = true := by decide +kernel
/-- Rows 193736 to 193743. -/
theorem rows025 : run test 193736 8 = true := by decide +kernel
/-- Rows 193744 to 193751. -/
theorem rows026 : run test 193744 8 = true := by decide +kernel
/-- Rows 193752 to 193759. -/
theorem rows027 : run test 193752 8 = true := by decide +kernel
/-- Rows 193760 to 193767. -/
theorem rows028 : run test 193760 8 = true := by decide +kernel
/-- Rows 193768 to 193775. -/
theorem rows029 : run test 193768 8 = true := by decide +kernel
/-- Rows 193776 to 193783. -/
theorem rows030 : run test 193776 8 = true := by decide +kernel
/-- Rows 193784 to 193791. -/
theorem rows031 : run test 193784 8 = true := by decide +kernel
/-- Rows 193792 to 193799. -/
theorem rows032 : run test 193792 8 = true := by decide +kernel
/-- Rows 193800 to 193807. -/
theorem rows033 : run test 193800 8 = true := by decide +kernel
/-- Rows 193808 to 193815. -/
theorem rows034 : run test 193808 8 = true := by decide +kernel
/-- Rows 193816 to 193823. -/
theorem rows035 : run test 193816 8 = true := by decide +kernel
/-- Rows 193824 to 193831. -/
theorem rows036 : run test 193824 8 = true := by decide +kernel
/-- Rows 193832 to 193839. -/
theorem rows037 : run test 193832 8 = true := by decide +kernel
/-- Rows 193840 to 193847. -/
theorem rows038 : run test 193840 8 = true := by decide +kernel
/-- Rows 193848 to 193855. -/
theorem rows039 : run test 193848 8 = true := by decide +kernel
/-- Rows 193856 to 193863. -/
theorem rows040 : run test 193856 8 = true := by decide +kernel
/-- Rows 193864 to 193871. -/
theorem rows041 : run test 193864 8 = true := by decide +kernel
/-- Rows 193872 to 193879. -/
theorem rows042 : run test 193872 8 = true := by decide +kernel
/-- Rows 193880 to 193887. -/
theorem rows043 : run test 193880 8 = true := by decide +kernel
/-- Rows 193888 to 193895. -/
theorem rows044 : run test 193888 8 = true := by decide +kernel
/-- Rows 193896 to 193903. -/
theorem rows045 : run test 193896 8 = true := by decide +kernel
/-- Rows 193904 to 193911. -/
theorem rows046 : run test 193904 8 = true := by decide +kernel
/-- Rows 193912 to 193919. -/
theorem rows047 : run test 193912 8 = true := by decide +kernel
/-- Rows 193920 to 193927. -/
theorem rows048 : run test 193920 8 = true := by decide +kernel
/-- Rows 193928 to 193935. -/
theorem rows049 : run test 193928 8 = true := by decide +kernel
/-- Rows 193936 to 193943. -/
theorem rows050 : run test 193936 8 = true := by decide +kernel
/-- Rows 193944 to 193951. -/
theorem rows051 : run test 193944 8 = true := by decide +kernel
/-- Rows 193952 to 193959. -/
theorem rows052 : run test 193952 8 = true := by decide +kernel
/-- Rows 193960 to 193967. -/
theorem rows053 : run test 193960 8 = true := by decide +kernel
/-- Rows 193968 to 193975. -/
theorem rows054 : run test 193968 8 = true := by decide +kernel
/-- Rows 193976 to 193983. -/
theorem rows055 : run test 193976 8 = true := by decide +kernel
/-- Rows 193984 to 193991. -/
theorem rows056 : run test 193984 8 = true := by decide +kernel
/-- Rows 193992 to 193999. -/
theorem rows057 : run test 193992 8 = true := by decide +kernel
/-- Rows 194000 to 194007. -/
theorem rows058 : run test 194000 8 = true := by decide +kernel
/-- Rows 194008 to 194015. -/
theorem rows059 : run test 194008 8 = true := by decide +kernel
/-- Rows 194016 to 194023. -/
theorem rows060 : run test 194016 8 = true := by decide +kernel
/-- Rows 194024 to 194031. -/
theorem rows061 : run test 194024 8 = true := by decide +kernel
/-- Rows 194032 to 194039. -/
theorem rows062 : run test 194032 8 = true := by decide +kernel
/-- Rows 194040 to 194047. -/
theorem rows063 : run test 194040 8 = true := by decide +kernel
/-- Rows 194048 to 194055. -/
theorem rows064 : run test 194048 8 = true := by decide +kernel
/-- Rows 194056 to 194063. -/
theorem rows065 : run test 194056 8 = true := by decide +kernel
/-- Rows 194064 to 194071. -/
theorem rows066 : run test 194064 8 = true := by decide +kernel
/-- Rows 194072 to 194079. -/
theorem rows067 : run test 194072 8 = true := by decide +kernel
/-- Rows 194080 to 194087. -/
theorem rows068 : run test 194080 8 = true := by decide +kernel
/-- Rows 194088 to 194095. -/
theorem rows069 : run test 194088 8 = true := by decide +kernel
/-- Rows 194096 to 194103. -/
theorem rows070 : run test 194096 8 = true := by decide +kernel
/-- Rows 194104 to 194111. -/
theorem rows071 : run test 194104 8 = true := by decide +kernel
/-- Rows 194112 to 194119. -/
theorem rows072 : run test 194112 8 = true := by decide +kernel
/-- Rows 194120 to 194127. -/
theorem rows073 : run test 194120 8 = true := by decide +kernel
/-- Rows 194128 to 194135. -/
theorem rows074 : run test 194128 8 = true := by decide +kernel
/-- Rows 194136 to 194143. -/
theorem rows075 : run test 194136 8 = true := by decide +kernel
/-- Rows 194144 to 194151. -/
theorem rows076 : run test 194144 8 = true := by decide +kernel
/-- Rows 194152 to 194159. -/
theorem rows077 : run test 194152 8 = true := by decide +kernel
/-- Rows 194160 to 194167. -/
theorem rows078 : run test 194160 8 = true := by decide +kernel
/-- Rows 194168 to 194175. -/
theorem rows079 : run test 194168 8 = true := by decide +kernel
/-- Rows 194176 to 194183. -/
theorem rows080 : run test 194176 8 = true := by decide +kernel
/-- Rows 194184 to 194191. -/
theorem rows081 : run test 194184 8 = true := by decide +kernel
/-- Rows 194192 to 194199. -/
theorem rows082 : run test 194192 8 = true := by decide +kernel
/-- Rows 194200 to 194207. -/
theorem rows083 : run test 194200 8 = true := by decide +kernel
/-- Rows 194208 to 194215. -/
theorem rows084 : run test 194208 8 = true := by decide +kernel
/-- Rows 194216 to 194223. -/
theorem rows085 : run test 194216 8 = true := by decide +kernel
/-- Rows 194224 to 194231. -/
theorem rows086 : run test 194224 8 = true := by decide +kernel
/-- Rows 194232 to 194239. -/
theorem rows087 : run test 194232 8 = true := by decide +kernel
/-- Rows 194240 to 194247. -/
theorem rows088 : run test 194240 8 = true := by decide +kernel
/-- Rows 194248 to 194255. -/
theorem rows089 : run test 194248 8 = true := by decide +kernel
/-- Rows 194256 to 194263. -/
theorem rows090 : run test 194256 8 = true := by decide +kernel
/-- Rows 194264 to 194271. -/
theorem rows091 : run test 194264 8 = true := by decide +kernel
/-- Rows 194272 to 194279. -/
theorem rows092 : run test 194272 8 = true := by decide +kernel
/-- Rows 194280 to 194287. -/
theorem rows093 : run test 194280 8 = true := by decide +kernel
/-- Rows 194288 to 194295. -/
theorem rows094 : run test 194288 8 = true := by decide +kernel
/-- Rows 194296 to 194303. -/
theorem rows095 : run test 194296 8 = true := by decide +kernel
/-- Rows 194304 to 194311. -/
theorem rows096 : run test 194304 8 = true := by decide +kernel
/-- Rows 194312 to 194319. -/
theorem rows097 : run test 194312 8 = true := by decide +kernel
/-- Rows 194320 to 194327. -/
theorem rows098 : run test 194320 8 = true := by decide +kernel
/-- Rows 194328 to 194335. -/
theorem rows099 : run test 194328 8 = true := by decide +kernel
/-- Rows 194336 to 194343. -/
theorem rows100 : run test 194336 8 = true := by decide +kernel
/-- Rows 194344 to 194351. -/
theorem rows101 : run test 194344 8 = true := by decide +kernel
/-- Rows 194352 to 194359. -/
theorem rows102 : run test 194352 8 = true := by decide +kernel
/-- Rows 194360 to 194367. -/
theorem rows103 : run test 194360 8 = true := by decide +kernel
/-- Rows 194368 to 194375. -/
theorem rows104 : run test 194368 8 = true := by decide +kernel
/-- Rows 194376 to 194383. -/
theorem rows105 : run test 194376 8 = true := by decide +kernel
/-- Rows 194384 to 194391. -/
theorem rows106 : run test 194384 8 = true := by decide +kernel
/-- Rows 194392 to 194399. -/
theorem rows107 : run test 194392 8 = true := by decide +kernel
/-- Rows 194400 to 194407. -/
theorem rows108 : run test 194400 8 = true := by decide +kernel
/-- Rows 194408 to 194415. -/
theorem rows109 : run test 194408 8 = true := by decide +kernel
/-- Rows 194416 to 194423. -/
theorem rows110 : run test 194416 8 = true := by decide +kernel
/-- Rows 194424 to 194431. -/
theorem rows111 : run test 194424 8 = true := by decide +kernel
/-- Rows 194432 to 194439. -/
theorem rows112 : run test 194432 8 = true := by decide +kernel
/-- Rows 194440 to 194447. -/
theorem rows113 : run test 194440 8 = true := by decide +kernel
/-- Rows 194448 to 194455. -/
theorem rows114 : run test 194448 8 = true := by decide +kernel
/-- Rows 194456 to 194463. -/
theorem rows115 : run test 194456 8 = true := by decide +kernel
/-- Rows 194464 to 194471. -/
theorem rows116 : run test 194464 8 = true := by decide +kernel
/-- Rows 194472 to 194479. -/
theorem rows117 : run test 194472 8 = true := by decide +kernel
/-- Rows 194480 to 194487. -/
theorem rows118 : run test 194480 8 = true := by decide +kernel
/-- Rows 194488 to 194495. -/
theorem rows119 : run test 194488 8 = true := by decide +kernel
/-- Rows 194496 to 194503. -/
theorem rows120 : run test 194496 8 = true := by decide +kernel
/-- Rows 194504 to 194511. -/
theorem rows121 : run test 194504 8 = true := by decide +kernel
/-- Rows 194512 to 194519. -/
theorem rows122 : run test 194512 8 = true := by decide +kernel
/-- Rows 194520 to 194527. -/
theorem rows123 : run test 194520 8 = true := by decide +kernel
/-- Rows 194528 to 194535. -/
theorem rows124 : run test 194528 8 = true := by decide +kernel
/-- Rows 194536 to 194543. -/
theorem rows125 : run test 194536 8 = true := by decide +kernel
/-- Rows 194544 to 194551. -/
theorem rows126 : run test 194544 8 = true := by decide +kernel
/-- Rows 194552 to 194559. -/
theorem rows127 : run test 194552 8 = true := by decide +kernel

/-- Rows 193536 to 193663 pass. -/
theorem upto0016 : Upto test 193536 128 :=
  Upto.nil (p := test) (a := 193536) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 193536 to 193791 pass. -/
theorem upto0032 : Upto test 193536 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 193536 to 193919 pass. -/
theorem upto0048 : Upto test 193536 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 193536 to 194047 pass. -/
theorem upto0064 : Upto test 193536 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 193536 to 194175 pass. -/
theorem upto0080 : Upto test 193536 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 193536 to 194303 pass. -/
theorem upto0096 : Upto test 193536 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 193536 to 194431 pass. -/
theorem upto0112 : Upto test 193536 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 193536 to 194559 pass. -/
theorem rows : Upto test 193536 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part189
