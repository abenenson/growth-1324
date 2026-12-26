import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part077
import Growth1324.Upper.Data.Rows.Outputs.Part078
import Growth1324.Upper.Data.Rows.Outputs.Part079
import Growth1324.Upper.Data.Rows.Outputs.Part128
import Growth1324.Upper.Data.Rows.Outputs.Part130

/-! Rows 191488 to 192511 of the row test, window 187 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part187` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part187
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[430,431,432,433,434,738,739,745,746,747,748,749,750,751],[187],[53,
    54,92,93,94],[6072,6073,6074,6075,6078,6079,6080,6081,6082,6083,6084,6085,6087,6088,6089,6090,6091,6092,6093,6094,
    6095,6096,6097,6098,6099,6100,6101,6102,6103,6104,6105,6106,6107,6108,6109,6110,6111,6112,6113,6114,6115,6116,
    6117,6118,6119,6120,6121,6122,6123,6124,6125,6126,6127,6128,6129,6130,6131,6132,6133,6134,6135,6136,6137,6138,
    6139,6140,6141,6142,6143,6144,6145,6146,6147,6148,6149,6150,6151,6152,6153,6154,6155,6156,6157,6158,6159,6160,
    6161,6162,6163,6164,6165,6166,6167,6168,6169,6170,6171,6172,6173,6174,6175,6176,6177,6178,6179,6180,6181,6182,
    6183,6184,6185,6186,6187,6188,6189,6190,6191,6192,6193,6194,6195,6196,6197,6198,6199,6200,6201,10039,10040,10042,
    10043,10045,10046,10047,10048,10049,10050,10051,10052,10053,10054,10055,10056,10057,10058,10059,10060,10142,10143,
    10144,10145,10146,10147,10148,10149,10150,10152,10153,10154,10155,10156,10157,10161,10162,10163,10164,10165,10166,
    10167,10168,10169,10170,10171,10172,10173,10174,10175,10176,10177,10178,10179,10180,10181,10182,10183,10184,10185,
    10186,10187,10188,10189,10190,10191,10192,10193,10194,10195,10196,10197,10198,10199,10200,10201,10202,10203,10204,
    10205,10206],[53,54,92,93,94],[515,516,710,711,712,720,721,722],[30],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 739 (.fork 433 (.fork 431 (.fork 430 (.one 430 Edges.chunk00430) (.one 431
    Edges.chunk00431)) (.fork 432 (.one 432 Edges.chunk00432) (.one 433 Edges.chunk00433))) (.fork 738 (.fork 434
    (.one 434 Edges.chunk00434) (.one 738 Edges.chunk00738)) (.one 739 Edges.chunk00739))) (.fork 748 (.fork 746
    (.fork 745 (.one 745 Edges.chunk00745) (.one 746 Edges.chunk00746)) (.fork 747 (.one 747 Edges.chunk00747)
    (.one 748 Edges.chunk00748))) (.fork 750 (.fork 749 (.one 749 Edges.chunk00749) (.one 750 Edges.chunk00750))
    (.one 751 Edges.chunk00751))))
  gauge := ChunkTree.get (.one 187 Gauges.chunk00187)
  start := ChunkTree.get (.fork 92 (.fork 54 (.fork 53 (.one 53 OutputStarts.chunk00053) (.one 54
    OutputStarts.chunk00054)) (.one 92 OutputStarts.chunk00092)) (.fork 93 (.one 93 OutputStarts.chunk00093) (.one 94
    OutputStarts.chunk00094)))
  out := ChunkTree.get (.fork 6178 (.fork 6126 (.fork 6100 (.fork 6087 (.fork 6080 (.fork 6075 (.fork 6073
    (.fork 6072 (.one 6072 Outputs.chunk06072) (.one 6073 Outputs.chunk06073)) (.fork 6074 (.one 6074
    Outputs.chunk06074) (.one 6075 Outputs.chunk06075))) (.fork 6079 (.fork 6078 (.one 6078 Outputs.chunk06078)
    (.one 6079 Outputs.chunk06079)) (.one 6080 Outputs.chunk06080))) (.fork 6083 (.fork 6082 (.fork 6081 (.one 6081
    Outputs.chunk06081) (.one 6082 Outputs.chunk06082)) (.one 6083 Outputs.chunk06083)) (.fork 6085 (.fork 6084
    (.one 6084 Outputs.chunk06084) (.one 6085 Outputs.chunk06085)) (.one 6087 Outputs.chunk06087)))) (.fork 6094
    (.fork 6091 (.fork 6089 (.fork 6088 (.one 6088 Outputs.chunk06088) (.one 6089 Outputs.chunk06089)) (.fork 6090
    (.one 6090 Outputs.chunk06090) (.one 6091 Outputs.chunk06091))) (.fork 6093 (.fork 6092 (.one 6092
    Outputs.chunk06092) (.one 6093 Outputs.chunk06093)) (.one 6094 Outputs.chunk06094))) (.fork 6097 (.fork 6096
    (.fork 6095 (.one 6095 Outputs.chunk06095) (.one 6096 Outputs.chunk06096)) (.one 6097 Outputs.chunk06097))
    (.fork 6099 (.fork 6098 (.one 6098 Outputs.chunk06098) (.one 6099 Outputs.chunk06099)) (.one 6100
    Outputs.chunk06100))))) (.fork 6113 (.fork 6107 (.fork 6104 (.fork 6102 (.fork 6101 (.one 6101
    Outputs.chunk06101) (.one 6102 Outputs.chunk06102)) (.fork 6103 (.one 6103 Outputs.chunk06103) (.one 6104
    Outputs.chunk06104))) (.fork 6106 (.fork 6105 (.one 6105 Outputs.chunk06105) (.one 6106 Outputs.chunk06106))
    (.one 6107 Outputs.chunk06107))) (.fork 6110 (.fork 6109 (.fork 6108 (.one 6108 Outputs.chunk06108) (.one 6109
    Outputs.chunk06109)) (.one 6110 Outputs.chunk06110)) (.fork 6112 (.fork 6111 (.one 6111 Outputs.chunk06111)
    (.one 6112 Outputs.chunk06112)) (.one 6113 Outputs.chunk06113)))) (.fork 6120 (.fork 6117 (.fork 6115 (.fork 6114
    (.one 6114 Outputs.chunk06114) (.one 6115 Outputs.chunk06115)) (.fork 6116 (.one 6116 Outputs.chunk06116)
    (.one 6117 Outputs.chunk06117))) (.fork 6119 (.fork 6118 (.one 6118 Outputs.chunk06118) (.one 6119
    Outputs.chunk06119)) (.one 6120 Outputs.chunk06120))) (.fork 6123 (.fork 6122 (.fork 6121 (.one 6121
    Outputs.chunk06121) (.one 6122 Outputs.chunk06122)) (.one 6123 Outputs.chunk06123)) (.fork 6125 (.fork 6124
    (.one 6124 Outputs.chunk06124) (.one 6125 Outputs.chunk06125)) (.one 6126 Outputs.chunk06126)))))) (.fork 6152
    (.fork 6139 (.fork 6133 (.fork 6130 (.fork 6128 (.fork 6127 (.one 6127 Outputs.chunk06127) (.one 6128
    Outputs.chunk06128)) (.fork 6129 (.one 6129 Outputs.chunk06129) (.one 6130 Outputs.chunk06130))) (.fork 6132
    (.fork 6131 (.one 6131 Outputs.chunk06131) (.one 6132 Outputs.chunk06132)) (.one 6133 Outputs.chunk06133)))
    (.fork 6136 (.fork 6135 (.fork 6134 (.one 6134 Outputs.chunk06134) (.one 6135 Outputs.chunk06135)) (.one 6136
    Outputs.chunk06136)) (.fork 6138 (.fork 6137 (.one 6137 Outputs.chunk06137) (.one 6138 Outputs.chunk06138))
    (.one 6139 Outputs.chunk06139)))) (.fork 6146 (.fork 6143 (.fork 6141 (.fork 6140 (.one 6140 Outputs.chunk06140)
    (.one 6141 Outputs.chunk06141)) (.fork 6142 (.one 6142 Outputs.chunk06142) (.one 6143 Outputs.chunk06143)))
    (.fork 6145 (.fork 6144 (.one 6144 Outputs.chunk06144) (.one 6145 Outputs.chunk06145)) (.one 6146
    Outputs.chunk06146))) (.fork 6149 (.fork 6148 (.fork 6147 (.one 6147 Outputs.chunk06147) (.one 6148
    Outputs.chunk06148)) (.one 6149 Outputs.chunk06149)) (.fork 6151 (.fork 6150 (.one 6150 Outputs.chunk06150)
    (.one 6151 Outputs.chunk06151)) (.one 6152 Outputs.chunk06152))))) (.fork 6165 (.fork 6159 (.fork 6156
    (.fork 6154 (.fork 6153 (.one 6153 Outputs.chunk06153) (.one 6154 Outputs.chunk06154)) (.fork 6155 (.one 6155
    Outputs.chunk06155) (.one 6156 Outputs.chunk06156))) (.fork 6158 (.fork 6157 (.one 6157 Outputs.chunk06157)
    (.one 6158 Outputs.chunk06158)) (.one 6159 Outputs.chunk06159))) (.fork 6162 (.fork 6161 (.fork 6160 (.one 6160
    Outputs.chunk06160) (.one 6161 Outputs.chunk06161)) (.one 6162 Outputs.chunk06162)) (.fork 6164 (.fork 6163
    (.one 6163 Outputs.chunk06163) (.one 6164 Outputs.chunk06164)) (.one 6165 Outputs.chunk06165)))) (.fork 6172
    (.fork 6169 (.fork 6167 (.fork 6166 (.one 6166 Outputs.chunk06166) (.one 6167 Outputs.chunk06167)) (.fork 6168
    (.one 6168 Outputs.chunk06168) (.one 6169 Outputs.chunk06169))) (.fork 6171 (.fork 6170 (.one 6170
    Outputs.chunk06170) (.one 6171 Outputs.chunk06171)) (.one 6172 Outputs.chunk06172))) (.fork 6175 (.fork 6174
    (.fork 6173 (.one 6173 Outputs.chunk06173) (.one 6174 Outputs.chunk06174)) (.one 6175 Outputs.chunk06175))
    (.fork 6177 (.fork 6176 (.one 6176 Outputs.chunk06176) (.one 6177 Outputs.chunk06177)) (.one 6178
    Outputs.chunk06178))))))) (.fork 10150 (.fork 10042 (.fork 6191 (.fork 6185 (.fork 6182 (.fork 6180 (.fork 6179
    (.one 6179 Outputs.chunk06179) (.one 6180 Outputs.chunk06180)) (.fork 6181 (.one 6181 Outputs.chunk06181)
    (.one 6182 Outputs.chunk06182))) (.fork 6184 (.fork 6183 (.one 6183 Outputs.chunk06183) (.one 6184
    Outputs.chunk06184)) (.one 6185 Outputs.chunk06185))) (.fork 6188 (.fork 6187 (.fork 6186 (.one 6186
    Outputs.chunk06186) (.one 6187 Outputs.chunk06187)) (.one 6188 Outputs.chunk06188)) (.fork 6190 (.fork 6189
    (.one 6189 Outputs.chunk06189) (.one 6190 Outputs.chunk06190)) (.one 6191 Outputs.chunk06191)))) (.fork 6198
    (.fork 6195 (.fork 6193 (.fork 6192 (.one 6192 Outputs.chunk06192) (.one 6193 Outputs.chunk06193)) (.fork 6194
    (.one 6194 Outputs.chunk06194) (.one 6195 Outputs.chunk06195))) (.fork 6197 (.fork 6196 (.one 6196
    Outputs.chunk06196) (.one 6197 Outputs.chunk06197)) (.one 6198 Outputs.chunk06198))) (.fork 6201 (.fork 6200
    (.fork 6199 (.one 6199 Outputs.chunk06199) (.one 6200 Outputs.chunk06200)) (.one 6201 Outputs.chunk06201))
    (.fork 10040 (.fork 10039 (.one 10039 Outputs.chunk10039) (.one 10040 Outputs.chunk10040)) (.one 10042
    Outputs.chunk10042))))) (.fork 10056 (.fork 10050 (.fork 10047 (.fork 10045 (.fork 10043 (.one 10043
    Outputs.chunk10043) (.one 10045 Outputs.chunk10045)) (.fork 10046 (.one 10046 Outputs.chunk10046) (.one 10047
    Outputs.chunk10047))) (.fork 10049 (.fork 10048 (.one 10048 Outputs.chunk10048) (.one 10049 Outputs.chunk10049))
    (.one 10050 Outputs.chunk10050))) (.fork 10053 (.fork 10052 (.fork 10051 (.one 10051 Outputs.chunk10051)
    (.one 10052 Outputs.chunk10052)) (.one 10053 Outputs.chunk10053)) (.fork 10055 (.fork 10054 (.one 10054
    Outputs.chunk10054) (.one 10055 Outputs.chunk10055)) (.one 10056 Outputs.chunk10056)))) (.fork 10144 (.fork 10060
    (.fork 10058 (.fork 10057 (.one 10057 Outputs.chunk10057) (.one 10058 Outputs.chunk10058)) (.fork 10059
    (.one 10059 Outputs.chunk10059) (.one 10060 Outputs.chunk10060))) (.fork 10143 (.fork 10142 (.one 10142
    Outputs.chunk10142) (.one 10143 Outputs.chunk10143)) (.one 10144 Outputs.chunk10144))) (.fork 10147 (.fork 10146
    (.fork 10145 (.one 10145 Outputs.chunk10145) (.one 10146 Outputs.chunk10146)) (.one 10147 Outputs.chunk10147))
    (.fork 10149 (.fork 10148 (.one 10148 Outputs.chunk10148) (.one 10149 Outputs.chunk10149)) (.one 10150
    Outputs.chunk10150)))))) (.fork 10180 (.fork 10167 (.fork 10161 (.fork 10155 (.fork 10153 (.fork 10152
    (.one 10152 Outputs.chunk10152) (.one 10153 Outputs.chunk10153)) (.fork 10154 (.one 10154 Outputs.chunk10154)
    (.one 10155 Outputs.chunk10155))) (.fork 10157 (.fork 10156 (.one 10156 Outputs.chunk10156) (.one 10157
    Outputs.chunk10157)) (.one 10161 Outputs.chunk10161))) (.fork 10164 (.fork 10163 (.fork 10162 (.one 10162
    Outputs.chunk10162) (.one 10163 Outputs.chunk10163)) (.one 10164 Outputs.chunk10164)) (.fork 10166 (.fork 10165
    (.one 10165 Outputs.chunk10165) (.one 10166 Outputs.chunk10166)) (.one 10167 Outputs.chunk10167)))) (.fork 10174
    (.fork 10171 (.fork 10169 (.fork 10168 (.one 10168 Outputs.chunk10168) (.one 10169 Outputs.chunk10169))
    (.fork 10170 (.one 10170 Outputs.chunk10170) (.one 10171 Outputs.chunk10171))) (.fork 10173 (.fork 10172
    (.one 10172 Outputs.chunk10172) (.one 10173 Outputs.chunk10173)) (.one 10174 Outputs.chunk10174))) (.fork 10177
    (.fork 10176 (.fork 10175 (.one 10175 Outputs.chunk10175) (.one 10176 Outputs.chunk10176)) (.one 10177
    Outputs.chunk10177)) (.fork 10179 (.fork 10178 (.one 10178 Outputs.chunk10178) (.one 10179 Outputs.chunk10179))
    (.one 10180 Outputs.chunk10180))))) (.fork 10193 (.fork 10187 (.fork 10184 (.fork 10182 (.fork 10181 (.one 10181
    Outputs.chunk10181) (.one 10182 Outputs.chunk10182)) (.fork 10183 (.one 10183 Outputs.chunk10183) (.one 10184
    Outputs.chunk10184))) (.fork 10186 (.fork 10185 (.one 10185 Outputs.chunk10185) (.one 10186 Outputs.chunk10186))
    (.one 10187 Outputs.chunk10187))) (.fork 10190 (.fork 10189 (.fork 10188 (.one 10188 Outputs.chunk10188)
    (.one 10189 Outputs.chunk10189)) (.one 10190 Outputs.chunk10190)) (.fork 10192 (.fork 10191 (.one 10191
    Outputs.chunk10191) (.one 10192 Outputs.chunk10192)) (.one 10193 Outputs.chunk10193)))) (.fork 10200 (.fork 10197
    (.fork 10195 (.fork 10194 (.one 10194 Outputs.chunk10194) (.one 10195 Outputs.chunk10195)) (.fork 10196
    (.one 10196 Outputs.chunk10196) (.one 10197 Outputs.chunk10197))) (.fork 10199 (.fork 10198 (.one 10198
    Outputs.chunk10198) (.one 10199 Outputs.chunk10199)) (.one 10200 Outputs.chunk10200))) (.fork 10203 (.fork 10202
    (.fork 10201 (.one 10201 Outputs.chunk10201) (.one 10202 Outputs.chunk10202)) (.one 10203 Outputs.chunk10203))
    (.fork 10205 (.fork 10204 (.one 10204 Outputs.chunk10204) (.one 10205 Outputs.chunk10205)) (.one 10206
    Outputs.chunk10206))))))))
  cstart := ChunkTree.get (.fork 92 (.fork 54 (.fork 53 (.one 53 CopyStarts.chunk00053) (.one 54
    CopyStarts.chunk00054)) (.one 92 CopyStarts.chunk00092)) (.fork 93 (.one 93 CopyStarts.chunk00093) (.one 94
    CopyStarts.chunk00094)))
  copy := ChunkTree.get (.fork 711 (.fork 516 (.fork 515 (.one 515 Copies.chunk00515) (.one 516 Copies.chunk00516))
    (.fork 710 (.one 710 Copies.chunk00710) (.one 711 Copies.chunk00711))) (.fork 720 (.fork 712 (.one 712
    Copies.chunk00712) (.one 720 Copies.chunk00720)) (.fork 721 (.one 721 Copies.chunk00721) (.one 722
    Copies.chunk00722))))
  label := ChunkTree.get (.one 30 Labels.chunk00030)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 191488 to 191495. -/
theorem rows000 : run test 191488 8 = true := by decide +kernel
/-- Rows 191496 to 191503. -/
theorem rows001 : run test 191496 8 = true := by decide +kernel
/-- Rows 191504 to 191511. -/
theorem rows002 : run test 191504 8 = true := by decide +kernel
/-- Rows 191512 to 191519. -/
theorem rows003 : run test 191512 8 = true := by decide +kernel
/-- Rows 191520 to 191527. -/
theorem rows004 : run test 191520 8 = true := by decide +kernel
/-- Rows 191528 to 191535. -/
theorem rows005 : run test 191528 8 = true := by decide +kernel
/-- Rows 191536 to 191543. -/
theorem rows006 : run test 191536 8 = true := by decide +kernel
/-- Rows 191544 to 191551. -/
theorem rows007 : run test 191544 8 = true := by decide +kernel
/-- Rows 191552 to 191559. -/
theorem rows008 : run test 191552 8 = true := by decide +kernel
/-- Rows 191560 to 191567. -/
theorem rows009 : run test 191560 8 = true := by decide +kernel
/-- Rows 191568 to 191575. -/
theorem rows010 : run test 191568 8 = true := by decide +kernel
/-- Rows 191576 to 191583. -/
theorem rows011 : run test 191576 8 = true := by decide +kernel
/-- Rows 191584 to 191591. -/
theorem rows012 : run test 191584 8 = true := by decide +kernel
/-- Rows 191592 to 191599. -/
theorem rows013 : run test 191592 8 = true := by decide +kernel
/-- Rows 191600 to 191607. -/
theorem rows014 : run test 191600 8 = true := by decide +kernel
/-- Rows 191608 to 191615. -/
theorem rows015 : run test 191608 8 = true := by decide +kernel
/-- Rows 191616 to 191623. -/
theorem rows016 : run test 191616 8 = true := by decide +kernel
/-- Rows 191624 to 191631. -/
theorem rows017 : run test 191624 8 = true := by decide +kernel
/-- Rows 191632 to 191639. -/
theorem rows018 : run test 191632 8 = true := by decide +kernel
/-- Rows 191640 to 191647. -/
theorem rows019 : run test 191640 8 = true := by decide +kernel
/-- Rows 191648 to 191655. -/
theorem rows020 : run test 191648 8 = true := by decide +kernel
/-- Rows 191656 to 191663. -/
theorem rows021 : run test 191656 8 = true := by decide +kernel
/-- Rows 191664 to 191671. -/
theorem rows022 : run test 191664 8 = true := by decide +kernel
/-- Rows 191672 to 191679. -/
theorem rows023 : run test 191672 8 = true := by decide +kernel
/-- Rows 191680 to 191687. -/
theorem rows024 : run test 191680 8 = true := by decide +kernel
/-- Rows 191688 to 191695. -/
theorem rows025 : run test 191688 8 = true := by decide +kernel
/-- Rows 191696 to 191703. -/
theorem rows026 : run test 191696 8 = true := by decide +kernel
/-- Rows 191704 to 191711. -/
theorem rows027 : run test 191704 8 = true := by decide +kernel
/-- Rows 191712 to 191719. -/
theorem rows028 : run test 191712 8 = true := by decide +kernel
/-- Rows 191720 to 191727. -/
theorem rows029 : run test 191720 8 = true := by decide +kernel
/-- Rows 191728 to 191735. -/
theorem rows030 : run test 191728 8 = true := by decide +kernel
/-- Rows 191736 to 191743. -/
theorem rows031 : run test 191736 8 = true := by decide +kernel
/-- Rows 191744 to 191751. -/
theorem rows032 : run test 191744 8 = true := by decide +kernel
/-- Rows 191752 to 191759. -/
theorem rows033 : run test 191752 8 = true := by decide +kernel
/-- Rows 191760 to 191767. -/
theorem rows034 : run test 191760 8 = true := by decide +kernel
/-- Rows 191768 to 191775. -/
theorem rows035 : run test 191768 8 = true := by decide +kernel
/-- Rows 191776 to 191783. -/
theorem rows036 : run test 191776 8 = true := by decide +kernel
/-- Rows 191784 to 191791. -/
theorem rows037 : run test 191784 8 = true := by decide +kernel
/-- Rows 191792 to 191799. -/
theorem rows038 : run test 191792 8 = true := by decide +kernel
/-- Rows 191800 to 191807. -/
theorem rows039 : run test 191800 8 = true := by decide +kernel
/-- Rows 191808 to 191815. -/
theorem rows040 : run test 191808 8 = true := by decide +kernel
/-- Rows 191816 to 191823. -/
theorem rows041 : run test 191816 8 = true := by decide +kernel
/-- Rows 191824 to 191831. -/
theorem rows042 : run test 191824 8 = true := by decide +kernel
/-- Rows 191832 to 191839. -/
theorem rows043 : run test 191832 8 = true := by decide +kernel
/-- Rows 191840 to 191847. -/
theorem rows044 : run test 191840 8 = true := by decide +kernel
/-- Rows 191848 to 191855. -/
theorem rows045 : run test 191848 8 = true := by decide +kernel
/-- Rows 191856 to 191863. -/
theorem rows046 : run test 191856 8 = true := by decide +kernel
/-- Rows 191864 to 191871. -/
theorem rows047 : run test 191864 8 = true := by decide +kernel
/-- Rows 191872 to 191879. -/
theorem rows048 : run test 191872 8 = true := by decide +kernel
/-- Rows 191880 to 191887. -/
theorem rows049 : run test 191880 8 = true := by decide +kernel
/-- Rows 191888 to 191895. -/
theorem rows050 : run test 191888 8 = true := by decide +kernel
/-- Rows 191896 to 191903. -/
theorem rows051 : run test 191896 8 = true := by decide +kernel
/-- Rows 191904 to 191911. -/
theorem rows052 : run test 191904 8 = true := by decide +kernel
/-- Rows 191912 to 191919. -/
theorem rows053 : run test 191912 8 = true := by decide +kernel
/-- Rows 191920 to 191927. -/
theorem rows054 : run test 191920 8 = true := by decide +kernel
/-- Rows 191928 to 191935. -/
theorem rows055 : run test 191928 8 = true := by decide +kernel
/-- Rows 191936 to 191943. -/
theorem rows056 : run test 191936 8 = true := by decide +kernel
/-- Rows 191944 to 191951. -/
theorem rows057 : run test 191944 8 = true := by decide +kernel
/-- Rows 191952 to 191959. -/
theorem rows058 : run test 191952 8 = true := by decide +kernel
/-- Rows 191960 to 191967. -/
theorem rows059 : run test 191960 8 = true := by decide +kernel
/-- Rows 191968 to 191975. -/
theorem rows060 : run test 191968 8 = true := by decide +kernel
/-- Rows 191976 to 191983. -/
theorem rows061 : run test 191976 8 = true := by decide +kernel
/-- Rows 191984 to 191991. -/
theorem rows062 : run test 191984 8 = true := by decide +kernel
/-- Rows 191992 to 191999. -/
theorem rows063 : run test 191992 8 = true := by decide +kernel
/-- Rows 192000 to 192007. -/
theorem rows064 : run test 192000 8 = true := by decide +kernel
/-- Rows 192008 to 192015. -/
theorem rows065 : run test 192008 8 = true := by decide +kernel
/-- Rows 192016 to 192023. -/
theorem rows066 : run test 192016 8 = true := by decide +kernel
/-- Rows 192024 to 192031. -/
theorem rows067 : run test 192024 8 = true := by decide +kernel
/-- Rows 192032 to 192039. -/
theorem rows068 : run test 192032 8 = true := by decide +kernel
/-- Rows 192040 to 192047. -/
theorem rows069 : run test 192040 8 = true := by decide +kernel
/-- Rows 192048 to 192055. -/
theorem rows070 : run test 192048 8 = true := by decide +kernel
/-- Rows 192056 to 192063. -/
theorem rows071 : run test 192056 8 = true := by decide +kernel
/-- Rows 192064 to 192071. -/
theorem rows072 : run test 192064 8 = true := by decide +kernel
/-- Rows 192072 to 192079. -/
theorem rows073 : run test 192072 8 = true := by decide +kernel
/-- Rows 192080 to 192087. -/
theorem rows074 : run test 192080 8 = true := by decide +kernel
/-- Rows 192088 to 192095. -/
theorem rows075 : run test 192088 8 = true := by decide +kernel
/-- Rows 192096 to 192103. -/
theorem rows076 : run test 192096 8 = true := by decide +kernel
/-- Rows 192104 to 192111. -/
theorem rows077 : run test 192104 8 = true := by decide +kernel
/-- Rows 192112 to 192119. -/
theorem rows078 : run test 192112 8 = true := by decide +kernel
/-- Rows 192120 to 192127. -/
theorem rows079 : run test 192120 8 = true := by decide +kernel
/-- Rows 192128 to 192135. -/
theorem rows080 : run test 192128 8 = true := by decide +kernel
/-- Rows 192136 to 192143. -/
theorem rows081 : run test 192136 8 = true := by decide +kernel
/-- Rows 192144 to 192151. -/
theorem rows082 : run test 192144 8 = true := by decide +kernel
/-- Rows 192152 to 192159. -/
theorem rows083 : run test 192152 8 = true := by decide +kernel
/-- Rows 192160 to 192167. -/
theorem rows084 : run test 192160 8 = true := by decide +kernel
/-- Rows 192168 to 192175. -/
theorem rows085 : run test 192168 8 = true := by decide +kernel
/-- Rows 192176 to 192183. -/
theorem rows086 : run test 192176 8 = true := by decide +kernel
/-- Rows 192184 to 192191. -/
theorem rows087 : run test 192184 8 = true := by decide +kernel
/-- Rows 192192 to 192199. -/
theorem rows088 : run test 192192 8 = true := by decide +kernel
/-- Rows 192200 to 192207. -/
theorem rows089 : run test 192200 8 = true := by decide +kernel
/-- Rows 192208 to 192215. -/
theorem rows090 : run test 192208 8 = true := by decide +kernel
/-- Rows 192216 to 192223. -/
theorem rows091 : run test 192216 8 = true := by decide +kernel
/-- Rows 192224 to 192231. -/
theorem rows092 : run test 192224 8 = true := by decide +kernel
/-- Rows 192232 to 192239. -/
theorem rows093 : run test 192232 8 = true := by decide +kernel
/-- Rows 192240 to 192247. -/
theorem rows094 : run test 192240 8 = true := by decide +kernel
/-- Rows 192248 to 192255. -/
theorem rows095 : run test 192248 8 = true := by decide +kernel
/-- Rows 192256 to 192263. -/
theorem rows096 : run test 192256 8 = true := by decide +kernel
/-- Rows 192264 to 192271. -/
theorem rows097 : run test 192264 8 = true := by decide +kernel
/-- Rows 192272 to 192279. -/
theorem rows098 : run test 192272 8 = true := by decide +kernel
/-- Rows 192280 to 192287. -/
theorem rows099 : run test 192280 8 = true := by decide +kernel
/-- Rows 192288 to 192295. -/
theorem rows100 : run test 192288 8 = true := by decide +kernel
/-- Rows 192296 to 192303. -/
theorem rows101 : run test 192296 8 = true := by decide +kernel
/-- Rows 192304 to 192311. -/
theorem rows102 : run test 192304 8 = true := by decide +kernel
/-- Rows 192312 to 192319. -/
theorem rows103 : run test 192312 8 = true := by decide +kernel
/-- Rows 192320 to 192327. -/
theorem rows104 : run test 192320 8 = true := by decide +kernel
/-- Rows 192328 to 192335. -/
theorem rows105 : run test 192328 8 = true := by decide +kernel
/-- Rows 192336 to 192343. -/
theorem rows106 : run test 192336 8 = true := by decide +kernel
/-- Rows 192344 to 192351. -/
theorem rows107 : run test 192344 8 = true := by decide +kernel
/-- Rows 192352 to 192359. -/
theorem rows108 : run test 192352 8 = true := by decide +kernel
/-- Rows 192360 to 192367. -/
theorem rows109 : run test 192360 8 = true := by decide +kernel
/-- Rows 192368 to 192375. -/
theorem rows110 : run test 192368 8 = true := by decide +kernel
/-- Rows 192376 to 192383. -/
theorem rows111 : run test 192376 8 = true := by decide +kernel
/-- Rows 192384 to 192391. -/
theorem rows112 : run test 192384 8 = true := by decide +kernel
/-- Rows 192392 to 192399. -/
theorem rows113 : run test 192392 8 = true := by decide +kernel
/-- Rows 192400 to 192407. -/
theorem rows114 : run test 192400 8 = true := by decide +kernel
/-- Rows 192408 to 192415. -/
theorem rows115 : run test 192408 8 = true := by decide +kernel
/-- Rows 192416 to 192423. -/
theorem rows116 : run test 192416 8 = true := by decide +kernel
/-- Rows 192424 to 192431. -/
theorem rows117 : run test 192424 8 = true := by decide +kernel
/-- Rows 192432 to 192439. -/
theorem rows118 : run test 192432 8 = true := by decide +kernel
/-- Rows 192440 to 192447. -/
theorem rows119 : run test 192440 8 = true := by decide +kernel
/-- Rows 192448 to 192455. -/
theorem rows120 : run test 192448 8 = true := by decide +kernel
/-- Rows 192456 to 192463. -/
theorem rows121 : run test 192456 8 = true := by decide +kernel
/-- Rows 192464 to 192471. -/
theorem rows122 : run test 192464 8 = true := by decide +kernel
/-- Rows 192472 to 192479. -/
theorem rows123 : run test 192472 8 = true := by decide +kernel
/-- Rows 192480 to 192487. -/
theorem rows124 : run test 192480 8 = true := by decide +kernel
/-- Rows 192488 to 192495. -/
theorem rows125 : run test 192488 8 = true := by decide +kernel
/-- Rows 192496 to 192503. -/
theorem rows126 : run test 192496 8 = true := by decide +kernel
/-- Rows 192504 to 192511. -/
theorem rows127 : run test 192504 8 = true := by decide +kernel

/-- Rows 191488 to 191615 pass. -/
theorem upto0016 : Upto test 191488 128 :=
  Upto.nil (p := test) (a := 191488) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 191488 to 191743 pass. -/
theorem upto0032 : Upto test 191488 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 191488 to 191871 pass. -/
theorem upto0048 : Upto test 191488 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 191488 to 191999 pass. -/
theorem upto0064 : Upto test 191488 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 191488 to 192127 pass. -/
theorem upto0080 : Upto test 191488 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 191488 to 192255 pass. -/
theorem upto0096 : Upto test 191488 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 191488 to 192383 pass. -/
theorem upto0112 : Upto test 191488 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 191488 to 192511 pass. -/
theorem rows : Upto test 191488 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part187
