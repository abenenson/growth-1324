import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part060
import Growth1324.Upper.Data.Rows.Outputs.Part061
import Growth1324.Upper.Data.Rows.Outputs.Part074
import Growth1324.Upper.Data.Rows.Outputs.Part075
import Growth1324.Upper.Data.Rows.Outputs.Part076
import Growth1324.Upper.Data.Rows.Outputs.Part077
import Growth1324.Upper.Data.Rows.Outputs.Part078
import Growth1324.Upper.Data.Rows.Outputs.Part079
import Growth1324.Upper.Data.Rows.Outputs.Part080
import Growth1324.Upper.Data.Rows.Outputs.Part081
import Growth1324.Upper.Data.Rows.Outputs.Part082

/-! Rows 114688 to 115711 of the row test, window 112 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part112` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part112
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[353,354,358,420,424,425,431,432,433,434,435,436,447,448,449,450,451],
    [112],[44,52,53,54,55,56],[4688,4689,4690,4691,4692,4693,4694,4695,4696,4697,4698,4699,4700,4701,4702,4703,4704,
    4705,4706,4707,4708,4709,4710,4711,4712,4713,4714,4715,4716,4717,4718,4719,4720,4721,4722,4723,4724,4725,4726,
    4727,4728,4774,4775,4776,4777,4778,4779,4780,4781,4782,4785,4786,4787,4788,4789,4790,4791,4792,4793,5844,5845,
    5846,5847,5848,5849,5850,5896,5897,5900,5903,5904,5905,5906,5907,5908,5909,5910,5911,5913,5914,5915,5916,5917,
    5918,5919,5920,5922,5923,5924,5925,5926,5927,5928,5929,5930,5931,5932,6082,6083,6084,6085,6088,6089,6090,6091,
    6092,6093,6094,6095,6096,6097,6098,6099,6100,6101,6102,6103,6104,6105,6106,6107,6108,6109,6110,6111,6112,6113,
    6114,6115,6116,6117,6118,6119,6120,6121,6122,6123,6124,6125,6126,6127,6128,6129,6130,6131,6132,6133,6134,6135,
    6136,6137,6138,6139,6140,6141,6142,6143,6144,6145,6146,6147,6148,6149,6150,6151,6152,6153,6154,6155,6156,6157,
    6158,6159,6160,6161,6162,6163,6164,6165,6166,6167,6168,6169,6170,6171,6172,6173,6174,6175,6176,6177,6178,6179,
    6180,6181,6182,6183,6184,6185,6186,6187,6188,6189,6190,6191,6192,6193,6194,6195,6196,6197,6198,6199,6200,6201,
    6202,6203,6204,6205,6206,6207,6208,6210,6211,6212,6213,6214,6215,6216,6217,6218,6219,6220,6221,6222,6223,6224,
    6225,6226,6227,6228,6229,6230,6231,6232,6233,6234,6235,6236,6237,6238,6239,6240,6241,6242,6243,6244,6245,6246,
    6247,6248,6249,6250,6251,6296,6297,6298,6299,6300,6301,6302,6303,6304,6305,6306,6307,6308,6309,6310,6311,6312,
    6313,6314,6315,6316,6317,6318,6319,6320,6321,6322,6323,6324,6325,6326,6327,6328,6329,6330,6331,6332,6333,6334,
    6335,6336,6337,6338,6339,6340,6341,6342,6343,6344,6345,6346,6347,6348,6349,6350,6351,6352,6353,6354,6355,6356,
    6357,6358,6359,6360,6361,6362,6363,6364,6365,6366,6367,6368,6369,6370,6371,6372,6373,6374,6375,6376,6377,6378,
    6379,6380,6381,6382,6383,6384,6385,6386,6387,6388,6389,6390,6391,6392,6393,6394,6395,6396,6397,6398,6399,6400,
    6401,6402,6403,6404],[44,53,54,55,56],[414,415,416,417,418,503,504,505,506,507,508,509,515,516,517,518,519,520,
    522],[13,14],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 433 (.fork 424 (.fork 358 (.fork 354 (.fork 353 (.one 353 Edges.chunk00353) (.one 354
    Edges.chunk00354)) (.one 358 Edges.chunk00358)) (.fork 420 (.one 420 Edges.chunk00420) (.one 424
    Edges.chunk00424))) (.fork 431 (.fork 425 (.one 425 Edges.chunk00425) (.one 431 Edges.chunk00431)) (.fork 432
    (.one 432 Edges.chunk00432) (.one 433 Edges.chunk00433)))) (.fork 447 (.fork 435 (.fork 434 (.one 434
    Edges.chunk00434) (.one 435 Edges.chunk00435)) (.fork 436 (.one 436 Edges.chunk00436) (.one 447
    Edges.chunk00447))) (.fork 449 (.fork 448 (.one 448 Edges.chunk00448) (.one 449 Edges.chunk00449)) (.fork 450
    (.one 450 Edges.chunk00450) (.one 451 Edges.chunk00451)))))
  gauge := ChunkTree.get (.one 112 Gauges.chunk00112)
  start := ChunkTree.get (.fork 53 (.fork 52 (.fork 44 (.one 44 OutputStarts.chunk00044) (.one 52
    OutputStarts.chunk00052)) (.one 53 OutputStarts.chunk00053)) (.fork 55 (.fork 54 (.one 54
    OutputStarts.chunk00054) (.one 55 OutputStarts.chunk00055)) (.one 56 OutputStarts.chunk00056)))
  out := ChunkTree.get (.fork 6173 (.fork 5929 (.fork 4779 (.fork 4711 (.fork 4699 (.fork 4693 (.fork 4690
    (.fork 4689 (.fork 4688 (.one 4688 Outputs.chunk04688) (.one 4689 Outputs.chunk04689)) (.one 4690
    Outputs.chunk04690)) (.fork 4692 (.fork 4691 (.one 4691 Outputs.chunk04691) (.one 4692 Outputs.chunk04692))
    (.one 4693 Outputs.chunk04693))) (.fork 4696 (.fork 4695 (.fork 4694 (.one 4694 Outputs.chunk04694) (.one 4695
    Outputs.chunk04695)) (.one 4696 Outputs.chunk04696)) (.fork 4698 (.fork 4697 (.one 4697 Outputs.chunk04697)
    (.one 4698 Outputs.chunk04698)) (.one 4699 Outputs.chunk04699)))) (.fork 4705 (.fork 4702 (.fork 4701 (.fork 4700
    (.one 4700 Outputs.chunk04700) (.one 4701 Outputs.chunk04701)) (.one 4702 Outputs.chunk04702)) (.fork 4704
    (.fork 4703 (.one 4703 Outputs.chunk04703) (.one 4704 Outputs.chunk04704)) (.one 4705 Outputs.chunk04705)))
    (.fork 4708 (.fork 4707 (.fork 4706 (.one 4706 Outputs.chunk04706) (.one 4707 Outputs.chunk04707)) (.one 4708
    Outputs.chunk04708)) (.fork 4710 (.fork 4709 (.one 4709 Outputs.chunk04709) (.one 4710 Outputs.chunk04710))
    (.one 4711 Outputs.chunk04711))))) (.fork 4723 (.fork 4717 (.fork 4714 (.fork 4713 (.fork 4712 (.one 4712
    Outputs.chunk04712) (.one 4713 Outputs.chunk04713)) (.one 4714 Outputs.chunk04714)) (.fork 4716 (.fork 4715
    (.one 4715 Outputs.chunk04715) (.one 4716 Outputs.chunk04716)) (.one 4717 Outputs.chunk04717))) (.fork 4720
    (.fork 4719 (.fork 4718 (.one 4718 Outputs.chunk04718) (.one 4719 Outputs.chunk04719)) (.one 4720
    Outputs.chunk04720)) (.fork 4722 (.fork 4721 (.one 4721 Outputs.chunk04721) (.one 4722 Outputs.chunk04722))
    (.one 4723 Outputs.chunk04723)))) (.fork 4774 (.fork 4726 (.fork 4725 (.fork 4724 (.one 4724 Outputs.chunk04724)
    (.one 4725 Outputs.chunk04725)) (.one 4726 Outputs.chunk04726)) (.fork 4728 (.fork 4727 (.one 4727
    Outputs.chunk04727) (.one 4728 Outputs.chunk04728)) (.one 4774 Outputs.chunk04774))) (.fork 4777 (.fork 4776
    (.fork 4775 (.one 4775 Outputs.chunk04775) (.one 4776 Outputs.chunk04776)) (.one 4777 Outputs.chunk04777))
    (.fork 4778 (.one 4778 Outputs.chunk04778) (.one 4779 Outputs.chunk04779)))))) (.fork 5904 (.fork 4793
    (.fork 4787 (.fork 4782 (.fork 4781 (.fork 4780 (.one 4780 Outputs.chunk04780) (.one 4781 Outputs.chunk04781))
    (.one 4782 Outputs.chunk04782)) (.fork 4786 (.fork 4785 (.one 4785 Outputs.chunk04785) (.one 4786
    Outputs.chunk04786)) (.one 4787 Outputs.chunk04787))) (.fork 4790 (.fork 4789 (.fork 4788 (.one 4788
    Outputs.chunk04788) (.one 4789 Outputs.chunk04789)) (.one 4790 Outputs.chunk04790)) (.fork 4792 (.fork 4791
    (.one 4791 Outputs.chunk04791) (.one 4792 Outputs.chunk04792)) (.one 4793 Outputs.chunk04793)))) (.fork 5849
    (.fork 5846 (.fork 5845 (.fork 5844 (.one 5844 Outputs.chunk05844) (.one 5845 Outputs.chunk05845)) (.one 5846
    Outputs.chunk05846)) (.fork 5848 (.fork 5847 (.one 5847 Outputs.chunk05847) (.one 5848 Outputs.chunk05848))
    (.one 5849 Outputs.chunk05849))) (.fork 5897 (.fork 5896 (.fork 5850 (.one 5850 Outputs.chunk05850) (.one 5896
    Outputs.chunk05896)) (.one 5897 Outputs.chunk05897)) (.fork 5903 (.fork 5900 (.one 5900 Outputs.chunk05900)
    (.one 5903 Outputs.chunk05903)) (.one 5904 Outputs.chunk05904))))) (.fork 5917 (.fork 5910 (.fork 5907
    (.fork 5906 (.fork 5905 (.one 5905 Outputs.chunk05905) (.one 5906 Outputs.chunk05906)) (.one 5907
    Outputs.chunk05907)) (.fork 5909 (.fork 5908 (.one 5908 Outputs.chunk05908) (.one 5909 Outputs.chunk05909))
    (.one 5910 Outputs.chunk05910))) (.fork 5914 (.fork 5913 (.fork 5911 (.one 5911 Outputs.chunk05911) (.one 5913
    Outputs.chunk05913)) (.one 5914 Outputs.chunk05914)) (.fork 5916 (.fork 5915 (.one 5915 Outputs.chunk05915)
    (.one 5916 Outputs.chunk05916)) (.one 5917 Outputs.chunk05917)))) (.fork 5924 (.fork 5920 (.fork 5919 (.fork 5918
    (.one 5918 Outputs.chunk05918) (.one 5919 Outputs.chunk05919)) (.one 5920 Outputs.chunk05920)) (.fork 5923
    (.fork 5922 (.one 5922 Outputs.chunk05922) (.one 5923 Outputs.chunk05923)) (.one 5924 Outputs.chunk05924)))
    (.fork 5927 (.fork 5926 (.fork 5925 (.one 5925 Outputs.chunk05925) (.one 5926 Outputs.chunk05926)) (.one 5927
    Outputs.chunk05927)) (.fork 5928 (.one 5928 Outputs.chunk05928) (.one 5929 Outputs.chunk05929))))))) (.fork 6127
    (.fork 6104 (.fork 6092 (.fork 6084 (.fork 5932 (.fork 5931 (.fork 5930 (.one 5930 Outputs.chunk05930) (.one 5931
    Outputs.chunk05931)) (.one 5932 Outputs.chunk05932)) (.fork 6083 (.fork 6082 (.one 6082 Outputs.chunk06082)
    (.one 6083 Outputs.chunk06083)) (.one 6084 Outputs.chunk06084))) (.fork 6089 (.fork 6088 (.fork 6085 (.one 6085
    Outputs.chunk06085) (.one 6088 Outputs.chunk06088)) (.one 6089 Outputs.chunk06089)) (.fork 6091 (.fork 6090
    (.one 6090 Outputs.chunk06090) (.one 6091 Outputs.chunk06091)) (.one 6092 Outputs.chunk06092)))) (.fork 6098
    (.fork 6095 (.fork 6094 (.fork 6093 (.one 6093 Outputs.chunk06093) (.one 6094 Outputs.chunk06094)) (.one 6095
    Outputs.chunk06095)) (.fork 6097 (.fork 6096 (.one 6096 Outputs.chunk06096) (.one 6097 Outputs.chunk06097))
    (.one 6098 Outputs.chunk06098))) (.fork 6101 (.fork 6100 (.fork 6099 (.one 6099 Outputs.chunk06099) (.one 6100
    Outputs.chunk06100)) (.one 6101 Outputs.chunk06101)) (.fork 6103 (.fork 6102 (.one 6102 Outputs.chunk06102)
    (.one 6103 Outputs.chunk06103)) (.one 6104 Outputs.chunk06104))))) (.fork 6116 (.fork 6110 (.fork 6107
    (.fork 6106 (.fork 6105 (.one 6105 Outputs.chunk06105) (.one 6106 Outputs.chunk06106)) (.one 6107
    Outputs.chunk06107)) (.fork 6109 (.fork 6108 (.one 6108 Outputs.chunk06108) (.one 6109 Outputs.chunk06109))
    (.one 6110 Outputs.chunk06110))) (.fork 6113 (.fork 6112 (.fork 6111 (.one 6111 Outputs.chunk06111) (.one 6112
    Outputs.chunk06112)) (.one 6113 Outputs.chunk06113)) (.fork 6115 (.fork 6114 (.one 6114 Outputs.chunk06114)
    (.one 6115 Outputs.chunk06115)) (.one 6116 Outputs.chunk06116)))) (.fork 6122 (.fork 6119 (.fork 6118 (.fork 6117
    (.one 6117 Outputs.chunk06117) (.one 6118 Outputs.chunk06118)) (.one 6119 Outputs.chunk06119)) (.fork 6121
    (.fork 6120 (.one 6120 Outputs.chunk06120) (.one 6121 Outputs.chunk06121)) (.one 6122 Outputs.chunk06122)))
    (.fork 6125 (.fork 6124 (.fork 6123 (.one 6123 Outputs.chunk06123) (.one 6124 Outputs.chunk06124)) (.one 6125
    Outputs.chunk06125)) (.fork 6126 (.one 6126 Outputs.chunk06126) (.one 6127 Outputs.chunk06127)))))) (.fork 6150
    (.fork 6139 (.fork 6133 (.fork 6130 (.fork 6129 (.fork 6128 (.one 6128 Outputs.chunk06128) (.one 6129
    Outputs.chunk06129)) (.one 6130 Outputs.chunk06130)) (.fork 6132 (.fork 6131 (.one 6131 Outputs.chunk06131)
    (.one 6132 Outputs.chunk06132)) (.one 6133 Outputs.chunk06133))) (.fork 6136 (.fork 6135 (.fork 6134 (.one 6134
    Outputs.chunk06134) (.one 6135 Outputs.chunk06135)) (.one 6136 Outputs.chunk06136)) (.fork 6138 (.fork 6137
    (.one 6137 Outputs.chunk06137) (.one 6138 Outputs.chunk06138)) (.one 6139 Outputs.chunk06139)))) (.fork 6145
    (.fork 6142 (.fork 6141 (.fork 6140 (.one 6140 Outputs.chunk06140) (.one 6141 Outputs.chunk06141)) (.one 6142
    Outputs.chunk06142)) (.fork 6144 (.fork 6143 (.one 6143 Outputs.chunk06143) (.one 6144 Outputs.chunk06144))
    (.one 6145 Outputs.chunk06145))) (.fork 6148 (.fork 6147 (.fork 6146 (.one 6146 Outputs.chunk06146) (.one 6147
    Outputs.chunk06147)) (.one 6148 Outputs.chunk06148)) (.fork 6149 (.one 6149 Outputs.chunk06149) (.one 6150
    Outputs.chunk06150))))) (.fork 6162 (.fork 6156 (.fork 6153 (.fork 6152 (.fork 6151 (.one 6151
    Outputs.chunk06151) (.one 6152 Outputs.chunk06152)) (.one 6153 Outputs.chunk06153)) (.fork 6155 (.fork 6154
    (.one 6154 Outputs.chunk06154) (.one 6155 Outputs.chunk06155)) (.one 6156 Outputs.chunk06156))) (.fork 6159
    (.fork 6158 (.fork 6157 (.one 6157 Outputs.chunk06157) (.one 6158 Outputs.chunk06158)) (.one 6159
    Outputs.chunk06159)) (.fork 6161 (.fork 6160 (.one 6160 Outputs.chunk06160) (.one 6161 Outputs.chunk06161))
    (.one 6162 Outputs.chunk06162)))) (.fork 6168 (.fork 6165 (.fork 6164 (.fork 6163 (.one 6163 Outputs.chunk06163)
    (.one 6164 Outputs.chunk06164)) (.one 6165 Outputs.chunk06165)) (.fork 6167 (.fork 6166 (.one 6166
    Outputs.chunk06166) (.one 6167 Outputs.chunk06167)) (.one 6168 Outputs.chunk06168))) (.fork 6171 (.fork 6170
    (.fork 6169 (.one 6169 Outputs.chunk06169) (.one 6170 Outputs.chunk06170)) (.one 6171 Outputs.chunk06171))
    (.fork 6172 (.one 6172 Outputs.chunk06172) (.one 6173 Outputs.chunk06173)))))))) (.fork 6311 (.fork 6221
    (.fork 6197 (.fork 6185 (.fork 6179 (.fork 6176 (.fork 6175 (.fork 6174 (.one 6174 Outputs.chunk06174) (.one 6175
    Outputs.chunk06175)) (.one 6176 Outputs.chunk06176)) (.fork 6178 (.fork 6177 (.one 6177 Outputs.chunk06177)
    (.one 6178 Outputs.chunk06178)) (.one 6179 Outputs.chunk06179))) (.fork 6182 (.fork 6181 (.fork 6180 (.one 6180
    Outputs.chunk06180) (.one 6181 Outputs.chunk06181)) (.one 6182 Outputs.chunk06182)) (.fork 6184 (.fork 6183
    (.one 6183 Outputs.chunk06183) (.one 6184 Outputs.chunk06184)) (.one 6185 Outputs.chunk06185)))) (.fork 6191
    (.fork 6188 (.fork 6187 (.fork 6186 (.one 6186 Outputs.chunk06186) (.one 6187 Outputs.chunk06187)) (.one 6188
    Outputs.chunk06188)) (.fork 6190 (.fork 6189 (.one 6189 Outputs.chunk06189) (.one 6190 Outputs.chunk06190))
    (.one 6191 Outputs.chunk06191))) (.fork 6194 (.fork 6193 (.fork 6192 (.one 6192 Outputs.chunk06192) (.one 6193
    Outputs.chunk06193)) (.one 6194 Outputs.chunk06194)) (.fork 6196 (.fork 6195 (.one 6195 Outputs.chunk06195)
    (.one 6196 Outputs.chunk06196)) (.one 6197 Outputs.chunk06197))))) (.fork 6210 (.fork 6203 (.fork 6200
    (.fork 6199 (.fork 6198 (.one 6198 Outputs.chunk06198) (.one 6199 Outputs.chunk06199)) (.one 6200
    Outputs.chunk06200)) (.fork 6202 (.fork 6201 (.one 6201 Outputs.chunk06201) (.one 6202 Outputs.chunk06202))
    (.one 6203 Outputs.chunk06203))) (.fork 6206 (.fork 6205 (.fork 6204 (.one 6204 Outputs.chunk06204) (.one 6205
    Outputs.chunk06205)) (.one 6206 Outputs.chunk06206)) (.fork 6208 (.fork 6207 (.one 6207 Outputs.chunk06207)
    (.one 6208 Outputs.chunk06208)) (.one 6210 Outputs.chunk06210)))) (.fork 6216 (.fork 6213 (.fork 6212 (.fork 6211
    (.one 6211 Outputs.chunk06211) (.one 6212 Outputs.chunk06212)) (.one 6213 Outputs.chunk06213)) (.fork 6215
    (.fork 6214 (.one 6214 Outputs.chunk06214) (.one 6215 Outputs.chunk06215)) (.one 6216 Outputs.chunk06216)))
    (.fork 6219 (.fork 6218 (.fork 6217 (.one 6217 Outputs.chunk06217) (.one 6218 Outputs.chunk06218)) (.one 6219
    Outputs.chunk06219)) (.fork 6220 (.one 6220 Outputs.chunk06220) (.one 6221 Outputs.chunk06221)))))) (.fork 6244
    (.fork 6233 (.fork 6227 (.fork 6224 (.fork 6223 (.fork 6222 (.one 6222 Outputs.chunk06222) (.one 6223
    Outputs.chunk06223)) (.one 6224 Outputs.chunk06224)) (.fork 6226 (.fork 6225 (.one 6225 Outputs.chunk06225)
    (.one 6226 Outputs.chunk06226)) (.one 6227 Outputs.chunk06227))) (.fork 6230 (.fork 6229 (.fork 6228 (.one 6228
    Outputs.chunk06228) (.one 6229 Outputs.chunk06229)) (.one 6230 Outputs.chunk06230)) (.fork 6232 (.fork 6231
    (.one 6231 Outputs.chunk06231) (.one 6232 Outputs.chunk06232)) (.one 6233 Outputs.chunk06233)))) (.fork 6239
    (.fork 6236 (.fork 6235 (.fork 6234 (.one 6234 Outputs.chunk06234) (.one 6235 Outputs.chunk06235)) (.one 6236
    Outputs.chunk06236)) (.fork 6238 (.fork 6237 (.one 6237 Outputs.chunk06237) (.one 6238 Outputs.chunk06238))
    (.one 6239 Outputs.chunk06239))) (.fork 6242 (.fork 6241 (.fork 6240 (.one 6240 Outputs.chunk06240) (.one 6241
    Outputs.chunk06241)) (.one 6242 Outputs.chunk06242)) (.fork 6243 (.one 6243 Outputs.chunk06243) (.one 6244
    Outputs.chunk06244))))) (.fork 6300 (.fork 6250 (.fork 6247 (.fork 6246 (.fork 6245 (.one 6245
    Outputs.chunk06245) (.one 6246 Outputs.chunk06246)) (.one 6247 Outputs.chunk06247)) (.fork 6249 (.fork 6248
    (.one 6248 Outputs.chunk06248) (.one 6249 Outputs.chunk06249)) (.one 6250 Outputs.chunk06250))) (.fork 6297
    (.fork 6296 (.fork 6251 (.one 6251 Outputs.chunk06251) (.one 6296 Outputs.chunk06296)) (.one 6297
    Outputs.chunk06297)) (.fork 6299 (.fork 6298 (.one 6298 Outputs.chunk06298) (.one 6299 Outputs.chunk06299))
    (.one 6300 Outputs.chunk06300)))) (.fork 6306 (.fork 6303 (.fork 6302 (.fork 6301 (.one 6301 Outputs.chunk06301)
    (.one 6302 Outputs.chunk06302)) (.one 6303 Outputs.chunk06303)) (.fork 6305 (.fork 6304 (.one 6304
    Outputs.chunk06304) (.one 6305 Outputs.chunk06305)) (.one 6306 Outputs.chunk06306))) (.fork 6309 (.fork 6308
    (.fork 6307 (.one 6307 Outputs.chunk06307) (.one 6308 Outputs.chunk06308)) (.one 6309 Outputs.chunk06309))
    (.fork 6310 (.one 6310 Outputs.chunk06310) (.one 6311 Outputs.chunk06311))))))) (.fork 6358 (.fork 6335
    (.fork 6323 (.fork 6317 (.fork 6314 (.fork 6313 (.fork 6312 (.one 6312 Outputs.chunk06312) (.one 6313
    Outputs.chunk06313)) (.one 6314 Outputs.chunk06314)) (.fork 6316 (.fork 6315 (.one 6315 Outputs.chunk06315)
    (.one 6316 Outputs.chunk06316)) (.one 6317 Outputs.chunk06317))) (.fork 6320 (.fork 6319 (.fork 6318 (.one 6318
    Outputs.chunk06318) (.one 6319 Outputs.chunk06319)) (.one 6320 Outputs.chunk06320)) (.fork 6322 (.fork 6321
    (.one 6321 Outputs.chunk06321) (.one 6322 Outputs.chunk06322)) (.one 6323 Outputs.chunk06323)))) (.fork 6329
    (.fork 6326 (.fork 6325 (.fork 6324 (.one 6324 Outputs.chunk06324) (.one 6325 Outputs.chunk06325)) (.one 6326
    Outputs.chunk06326)) (.fork 6328 (.fork 6327 (.one 6327 Outputs.chunk06327) (.one 6328 Outputs.chunk06328))
    (.one 6329 Outputs.chunk06329))) (.fork 6332 (.fork 6331 (.fork 6330 (.one 6330 Outputs.chunk06330) (.one 6331
    Outputs.chunk06331)) (.one 6332 Outputs.chunk06332)) (.fork 6334 (.fork 6333 (.one 6333 Outputs.chunk06333)
    (.one 6334 Outputs.chunk06334)) (.one 6335 Outputs.chunk06335))))) (.fork 6347 (.fork 6341 (.fork 6338
    (.fork 6337 (.fork 6336 (.one 6336 Outputs.chunk06336) (.one 6337 Outputs.chunk06337)) (.one 6338
    Outputs.chunk06338)) (.fork 6340 (.fork 6339 (.one 6339 Outputs.chunk06339) (.one 6340 Outputs.chunk06340))
    (.one 6341 Outputs.chunk06341))) (.fork 6344 (.fork 6343 (.fork 6342 (.one 6342 Outputs.chunk06342) (.one 6343
    Outputs.chunk06343)) (.one 6344 Outputs.chunk06344)) (.fork 6346 (.fork 6345 (.one 6345 Outputs.chunk06345)
    (.one 6346 Outputs.chunk06346)) (.one 6347 Outputs.chunk06347)))) (.fork 6353 (.fork 6350 (.fork 6349 (.fork 6348
    (.one 6348 Outputs.chunk06348) (.one 6349 Outputs.chunk06349)) (.one 6350 Outputs.chunk06350)) (.fork 6352
    (.fork 6351 (.one 6351 Outputs.chunk06351) (.one 6352 Outputs.chunk06352)) (.one 6353 Outputs.chunk06353)))
    (.fork 6356 (.fork 6355 (.fork 6354 (.one 6354 Outputs.chunk06354) (.one 6355 Outputs.chunk06355)) (.one 6356
    Outputs.chunk06356)) (.fork 6357 (.one 6357 Outputs.chunk06357) (.one 6358 Outputs.chunk06358)))))) (.fork 6381
    (.fork 6370 (.fork 6364 (.fork 6361 (.fork 6360 (.fork 6359 (.one 6359 Outputs.chunk06359) (.one 6360
    Outputs.chunk06360)) (.one 6361 Outputs.chunk06361)) (.fork 6363 (.fork 6362 (.one 6362 Outputs.chunk06362)
    (.one 6363 Outputs.chunk06363)) (.one 6364 Outputs.chunk06364))) (.fork 6367 (.fork 6366 (.fork 6365 (.one 6365
    Outputs.chunk06365) (.one 6366 Outputs.chunk06366)) (.one 6367 Outputs.chunk06367)) (.fork 6369 (.fork 6368
    (.one 6368 Outputs.chunk06368) (.one 6369 Outputs.chunk06369)) (.one 6370 Outputs.chunk06370)))) (.fork 6376
    (.fork 6373 (.fork 6372 (.fork 6371 (.one 6371 Outputs.chunk06371) (.one 6372 Outputs.chunk06372)) (.one 6373
    Outputs.chunk06373)) (.fork 6375 (.fork 6374 (.one 6374 Outputs.chunk06374) (.one 6375 Outputs.chunk06375))
    (.one 6376 Outputs.chunk06376))) (.fork 6379 (.fork 6378 (.fork 6377 (.one 6377 Outputs.chunk06377) (.one 6378
    Outputs.chunk06378)) (.one 6379 Outputs.chunk06379)) (.fork 6380 (.one 6380 Outputs.chunk06380) (.one 6381
    Outputs.chunk06381))))) (.fork 6393 (.fork 6387 (.fork 6384 (.fork 6383 (.fork 6382 (.one 6382
    Outputs.chunk06382) (.one 6383 Outputs.chunk06383)) (.one 6384 Outputs.chunk06384)) (.fork 6386 (.fork 6385
    (.one 6385 Outputs.chunk06385) (.one 6386 Outputs.chunk06386)) (.one 6387 Outputs.chunk06387))) (.fork 6390
    (.fork 6389 (.fork 6388 (.one 6388 Outputs.chunk06388) (.one 6389 Outputs.chunk06389)) (.one 6390
    Outputs.chunk06390)) (.fork 6392 (.fork 6391 (.one 6391 Outputs.chunk06391) (.one 6392 Outputs.chunk06392))
    (.one 6393 Outputs.chunk06393)))) (.fork 6399 (.fork 6396 (.fork 6395 (.fork 6394 (.one 6394 Outputs.chunk06394)
    (.one 6395 Outputs.chunk06395)) (.one 6396 Outputs.chunk06396)) (.fork 6398 (.fork 6397 (.one 6397
    Outputs.chunk06397) (.one 6398 Outputs.chunk06398)) (.one 6399 Outputs.chunk06399))) (.fork 6402 (.fork 6401
    (.fork 6400 (.one 6400 Outputs.chunk06400) (.one 6401 Outputs.chunk06401)) (.one 6402 Outputs.chunk06402))
    (.fork 6403 (.one 6403 Outputs.chunk06403) (.one 6404 Outputs.chunk06404)))))))))
  cstart := ChunkTree.get (.fork 54 (.fork 53 (.fork 44 (.one 44 CopyStarts.chunk00044) (.one 53
    CopyStarts.chunk00053)) (.one 54 CopyStarts.chunk00054)) (.fork 55 (.one 55 CopyStarts.chunk00055) (.one 56
    CopyStarts.chunk00056)))
  copy := ChunkTree.get (.fork 507 (.fork 418 (.fork 416 (.fork 415 (.fork 414 (.one 414 Copies.chunk00414) (.one 415
    Copies.chunk00415)) (.one 416 Copies.chunk00416)) (.fork 417 (.one 417 Copies.chunk00417) (.one 418
    Copies.chunk00418))) (.fork 505 (.fork 504 (.fork 503 (.one 503 Copies.chunk00503) (.one 504 Copies.chunk00504))
    (.one 505 Copies.chunk00505)) (.fork 506 (.one 506 Copies.chunk00506) (.one 507 Copies.chunk00507)))) (.fork 517
    (.fork 515 (.fork 509 (.fork 508 (.one 508 Copies.chunk00508) (.one 509 Copies.chunk00509)) (.one 515
    Copies.chunk00515)) (.fork 516 (.one 516 Copies.chunk00516) (.one 517 Copies.chunk00517))) (.fork 519 (.fork 518
    (.one 518 Copies.chunk00518) (.one 519 Copies.chunk00519)) (.fork 520 (.one 520 Copies.chunk00520) (.one 522
    Copies.chunk00522)))))
  label := ChunkTree.get (.fork 13 (.one 13 Labels.chunk00013) (.one 14 Labels.chunk00014))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 114688 to 114695. -/
theorem rows000 : run test 114688 8 = true := by decide +kernel
/-- Rows 114696 to 114703. -/
theorem rows001 : run test 114696 8 = true := by decide +kernel
/-- Rows 114704 to 114711. -/
theorem rows002 : run test 114704 8 = true := by decide +kernel
/-- Rows 114712 to 114719. -/
theorem rows003 : run test 114712 8 = true := by decide +kernel
/-- Rows 114720 to 114727. -/
theorem rows004 : run test 114720 8 = true := by decide +kernel
/-- Rows 114728 to 114735. -/
theorem rows005 : run test 114728 8 = true := by decide +kernel
/-- Rows 114736 to 114743. -/
theorem rows006 : run test 114736 8 = true := by decide +kernel
/-- Rows 114744 to 114751. -/
theorem rows007 : run test 114744 8 = true := by decide +kernel
/-- Rows 114752 to 114759. -/
theorem rows008 : run test 114752 8 = true := by decide +kernel
/-- Rows 114760 to 114767. -/
theorem rows009 : run test 114760 8 = true := by decide +kernel
/-- Rows 114768 to 114775. -/
theorem rows010 : run test 114768 8 = true := by decide +kernel
/-- Rows 114776 to 114783. -/
theorem rows011 : run test 114776 8 = true := by decide +kernel
/-- Rows 114784 to 114791. -/
theorem rows012 : run test 114784 8 = true := by decide +kernel
/-- Rows 114792 to 114799. -/
theorem rows013 : run test 114792 8 = true := by decide +kernel
/-- Rows 114800 to 114807. -/
theorem rows014 : run test 114800 8 = true := by decide +kernel
/-- Rows 114808 to 114815. -/
theorem rows015 : run test 114808 8 = true := by decide +kernel
/-- Rows 114816 to 114823. -/
theorem rows016 : run test 114816 8 = true := by decide +kernel
/-- Rows 114824 to 114831. -/
theorem rows017 : run test 114824 8 = true := by decide +kernel
/-- Rows 114832 to 114839. -/
theorem rows018 : run test 114832 8 = true := by decide +kernel
/-- Rows 114840 to 114847. -/
theorem rows019 : run test 114840 8 = true := by decide +kernel
/-- Rows 114848 to 114855. -/
theorem rows020 : run test 114848 8 = true := by decide +kernel
/-- Rows 114856 to 114863. -/
theorem rows021 : run test 114856 8 = true := by decide +kernel
/-- Rows 114864 to 114871. -/
theorem rows022 : run test 114864 8 = true := by decide +kernel
/-- Rows 114872 to 114879. -/
theorem rows023 : run test 114872 8 = true := by decide +kernel
/-- Rows 114880 to 114887. -/
theorem rows024 : run test 114880 8 = true := by decide +kernel
/-- Rows 114888 to 114895. -/
theorem rows025 : run test 114888 8 = true := by decide +kernel
/-- Rows 114896 to 114903. -/
theorem rows026 : run test 114896 8 = true := by decide +kernel
/-- Rows 114904 to 114911. -/
theorem rows027 : run test 114904 8 = true := by decide +kernel
/-- Rows 114912 to 114919. -/
theorem rows028 : run test 114912 8 = true := by decide +kernel
/-- Rows 114920 to 114927. -/
theorem rows029 : run test 114920 8 = true := by decide +kernel
/-- Rows 114928 to 114935. -/
theorem rows030 : run test 114928 8 = true := by decide +kernel
/-- Rows 114936 to 114943. -/
theorem rows031 : run test 114936 8 = true := by decide +kernel
/-- Rows 114944 to 114951. -/
theorem rows032 : run test 114944 8 = true := by decide +kernel
/-- Rows 114952 to 114959. -/
theorem rows033 : run test 114952 8 = true := by decide +kernel
/-- Rows 114960 to 114967. -/
theorem rows034 : run test 114960 8 = true := by decide +kernel
/-- Rows 114968 to 114975. -/
theorem rows035 : run test 114968 8 = true := by decide +kernel
/-- Rows 114976 to 114983. -/
theorem rows036 : run test 114976 8 = true := by decide +kernel
/-- Rows 114984 to 114991. -/
theorem rows037 : run test 114984 8 = true := by decide +kernel
/-- Rows 114992 to 114999. -/
theorem rows038 : run test 114992 8 = true := by decide +kernel
/-- Rows 115000 to 115007. -/
theorem rows039 : run test 115000 8 = true := by decide +kernel
/-- Rows 115008 to 115015. -/
theorem rows040 : run test 115008 8 = true := by decide +kernel
/-- Rows 115016 to 115023. -/
theorem rows041 : run test 115016 8 = true := by decide +kernel
/-- Rows 115024 to 115031. -/
theorem rows042 : run test 115024 8 = true := by decide +kernel
/-- Rows 115032 to 115039. -/
theorem rows043 : run test 115032 8 = true := by decide +kernel
/-- Rows 115040 to 115047. -/
theorem rows044 : run test 115040 8 = true := by decide +kernel
/-- Rows 115048 to 115055. -/
theorem rows045 : run test 115048 8 = true := by decide +kernel
/-- Rows 115056 to 115063. -/
theorem rows046 : run test 115056 8 = true := by decide +kernel
/-- Rows 115064 to 115071. -/
theorem rows047 : run test 115064 8 = true := by decide +kernel
/-- Rows 115072 to 115079. -/
theorem rows048 : run test 115072 8 = true := by decide +kernel
/-- Rows 115080 to 115087. -/
theorem rows049 : run test 115080 8 = true := by decide +kernel
/-- Rows 115088 to 115095. -/
theorem rows050 : run test 115088 8 = true := by decide +kernel
/-- Rows 115096 to 115103. -/
theorem rows051 : run test 115096 8 = true := by decide +kernel
/-- Rows 115104 to 115111. -/
theorem rows052 : run test 115104 8 = true := by decide +kernel
/-- Rows 115112 to 115119. -/
theorem rows053 : run test 115112 8 = true := by decide +kernel
/-- Rows 115120 to 115127. -/
theorem rows054 : run test 115120 8 = true := by decide +kernel
/-- Rows 115128 to 115135. -/
theorem rows055 : run test 115128 8 = true := by decide +kernel
/-- Rows 115136 to 115143. -/
theorem rows056 : run test 115136 8 = true := by decide +kernel
/-- Rows 115144 to 115151. -/
theorem rows057 : run test 115144 8 = true := by decide +kernel
/-- Rows 115152 to 115159. -/
theorem rows058 : run test 115152 8 = true := by decide +kernel
/-- Rows 115160 to 115167. -/
theorem rows059 : run test 115160 8 = true := by decide +kernel
/-- Rows 115168 to 115175. -/
theorem rows060 : run test 115168 8 = true := by decide +kernel
/-- Rows 115176 to 115183. -/
theorem rows061 : run test 115176 8 = true := by decide +kernel
/-- Rows 115184 to 115191. -/
theorem rows062 : run test 115184 8 = true := by decide +kernel
/-- Rows 115192 to 115199. -/
theorem rows063 : run test 115192 8 = true := by decide +kernel
/-- Rows 115200 to 115207. -/
theorem rows064 : run test 115200 8 = true := by decide +kernel
/-- Rows 115208 to 115215. -/
theorem rows065 : run test 115208 8 = true := by decide +kernel
/-- Rows 115216 to 115223. -/
theorem rows066 : run test 115216 8 = true := by decide +kernel
/-- Rows 115224 to 115231. -/
theorem rows067 : run test 115224 8 = true := by decide +kernel
/-- Rows 115232 to 115239. -/
theorem rows068 : run test 115232 8 = true := by decide +kernel
/-- Rows 115240 to 115247. -/
theorem rows069 : run test 115240 8 = true := by decide +kernel
/-- Rows 115248 to 115255. -/
theorem rows070 : run test 115248 8 = true := by decide +kernel
/-- Rows 115256 to 115263. -/
theorem rows071 : run test 115256 8 = true := by decide +kernel
/-- Rows 115264 to 115271. -/
theorem rows072 : run test 115264 8 = true := by decide +kernel
/-- Rows 115272 to 115279. -/
theorem rows073 : run test 115272 8 = true := by decide +kernel
/-- Rows 115280 to 115287. -/
theorem rows074 : run test 115280 8 = true := by decide +kernel
/-- Rows 115288 to 115295. -/
theorem rows075 : run test 115288 8 = true := by decide +kernel
/-- Rows 115296 to 115303. -/
theorem rows076 : run test 115296 8 = true := by decide +kernel
/-- Rows 115304 to 115311. -/
theorem rows077 : run test 115304 8 = true := by decide +kernel
/-- Rows 115312 to 115319. -/
theorem rows078 : run test 115312 8 = true := by decide +kernel
/-- Rows 115320 to 115327. -/
theorem rows079 : run test 115320 8 = true := by decide +kernel
/-- Rows 115328 to 115335. -/
theorem rows080 : run test 115328 8 = true := by decide +kernel
/-- Rows 115336 to 115343. -/
theorem rows081 : run test 115336 8 = true := by decide +kernel
/-- Rows 115344 to 115351. -/
theorem rows082 : run test 115344 8 = true := by decide +kernel
/-- Rows 115352 to 115359. -/
theorem rows083 : run test 115352 8 = true := by decide +kernel
/-- Rows 115360 to 115367. -/
theorem rows084 : run test 115360 8 = true := by decide +kernel
/-- Rows 115368 to 115375. -/
theorem rows085 : run test 115368 8 = true := by decide +kernel
/-- Rows 115376 to 115383. -/
theorem rows086 : run test 115376 8 = true := by decide +kernel
/-- Rows 115384 to 115391. -/
theorem rows087 : run test 115384 8 = true := by decide +kernel
/-- Rows 115392 to 115399. -/
theorem rows088 : run test 115392 8 = true := by decide +kernel
/-- Rows 115400 to 115407. -/
theorem rows089 : run test 115400 8 = true := by decide +kernel
/-- Rows 115408 to 115415. -/
theorem rows090 : run test 115408 8 = true := by decide +kernel
/-- Rows 115416 to 115423. -/
theorem rows091 : run test 115416 8 = true := by decide +kernel
/-- Rows 115424 to 115431. -/
theorem rows092 : run test 115424 8 = true := by decide +kernel
/-- Rows 115432 to 115439. -/
theorem rows093 : run test 115432 8 = true := by decide +kernel
/-- Rows 115440 to 115447. -/
theorem rows094 : run test 115440 8 = true := by decide +kernel
/-- Rows 115448 to 115455. -/
theorem rows095 : run test 115448 8 = true := by decide +kernel
/-- Rows 115456 to 115463. -/
theorem rows096 : run test 115456 8 = true := by decide +kernel
/-- Rows 115464 to 115471. -/
theorem rows097 : run test 115464 8 = true := by decide +kernel
/-- Rows 115472 to 115479. -/
theorem rows098 : run test 115472 8 = true := by decide +kernel
/-- Rows 115480 to 115487. -/
theorem rows099 : run test 115480 8 = true := by decide +kernel
/-- Rows 115488 to 115495. -/
theorem rows100 : run test 115488 8 = true := by decide +kernel
/-- Rows 115496 to 115503. -/
theorem rows101 : run test 115496 8 = true := by decide +kernel
/-- Rows 115504 to 115511. -/
theorem rows102 : run test 115504 8 = true := by decide +kernel
/-- Rows 115512 to 115519. -/
theorem rows103 : run test 115512 8 = true := by decide +kernel
/-- Rows 115520 to 115527. -/
theorem rows104 : run test 115520 8 = true := by decide +kernel
/-- Rows 115528 to 115535. -/
theorem rows105 : run test 115528 8 = true := by decide +kernel
/-- Rows 115536 to 115543. -/
theorem rows106 : run test 115536 8 = true := by decide +kernel
/-- Rows 115544 to 115551. -/
theorem rows107 : run test 115544 8 = true := by decide +kernel
/-- Rows 115552 to 115559. -/
theorem rows108 : run test 115552 8 = true := by decide +kernel
/-- Rows 115560 to 115567. -/
theorem rows109 : run test 115560 8 = true := by decide +kernel
/-- Rows 115568 to 115575. -/
theorem rows110 : run test 115568 8 = true := by decide +kernel
/-- Rows 115576 to 115583. -/
theorem rows111 : run test 115576 8 = true := by decide +kernel
/-- Rows 115584 to 115591. -/
theorem rows112 : run test 115584 8 = true := by decide +kernel
/-- Rows 115592 to 115599. -/
theorem rows113 : run test 115592 8 = true := by decide +kernel
/-- Rows 115600 to 115607. -/
theorem rows114 : run test 115600 8 = true := by decide +kernel
/-- Rows 115608 to 115615. -/
theorem rows115 : run test 115608 8 = true := by decide +kernel
/-- Rows 115616 to 115623. -/
theorem rows116 : run test 115616 8 = true := by decide +kernel
/-- Rows 115624 to 115631. -/
theorem rows117 : run test 115624 8 = true := by decide +kernel
/-- Rows 115632 to 115639. -/
theorem rows118 : run test 115632 8 = true := by decide +kernel
/-- Rows 115640 to 115647. -/
theorem rows119 : run test 115640 8 = true := by decide +kernel
/-- Rows 115648 to 115655. -/
theorem rows120 : run test 115648 8 = true := by decide +kernel
/-- Rows 115656 to 115663. -/
theorem rows121 : run test 115656 8 = true := by decide +kernel
/-- Rows 115664 to 115671. -/
theorem rows122 : run test 115664 8 = true := by decide +kernel
/-- Rows 115672 to 115679. -/
theorem rows123 : run test 115672 8 = true := by decide +kernel
/-- Rows 115680 to 115687. -/
theorem rows124 : run test 115680 8 = true := by decide +kernel
/-- Rows 115688 to 115695. -/
theorem rows125 : run test 115688 8 = true := by decide +kernel
/-- Rows 115696 to 115703. -/
theorem rows126 : run test 115696 8 = true := by decide +kernel
/-- Rows 115704 to 115711. -/
theorem rows127 : run test 115704 8 = true := by decide +kernel

/-- Rows 114688 to 114815 pass. -/
theorem upto0016 : Upto test 114688 128 :=
  Upto.nil (p := test) (a := 114688) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 114688 to 114943 pass. -/
theorem upto0032 : Upto test 114688 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 114688 to 115071 pass. -/
theorem upto0048 : Upto test 114688 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 114688 to 115199 pass. -/
theorem upto0064 : Upto test 114688 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 114688 to 115327 pass. -/
theorem upto0080 : Upto test 114688 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 114688 to 115455 pass. -/
theorem upto0096 : Upto test 114688 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 114688 to 115583 pass. -/
theorem upto0112 : Upto test 114688 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 114688 to 115711 pass. -/
theorem rows : Upto test 114688 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part112
