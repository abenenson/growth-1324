import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part076
import Growth1324.Upper.Data.Rows.Outputs.Part077
import Growth1324.Upper.Data.Rows.Outputs.Part078
import Growth1324.Upper.Data.Rows.Outputs.Part079
import Growth1324.Upper.Data.Rows.Outputs.Part080
import Growth1324.Upper.Data.Rows.Outputs.Part081
import Growth1324.Upper.Data.Rows.Outputs.Part082
import Growth1324.Upper.Data.Rows.Outputs.Part173

/-! Rows 286720 to 287743 of the row test, window 280 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part280` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part280
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[426,427,428,429,430,431,432,433,434,435,436,447,448,449,450,451,452,
    453,454,456,1119,1120,1121,1122,1123],[280],[53,54,55,56,57,139,140],[5955,5956,5957,5958,5959,5960,5961,5962,
    5963,5964,5965,5966,5967,5968,5969,5970,5971,5972,5973,5974,5975,5976,5977,5978,5979,5980,5981,5982,5983,5984,
    5985,5986,5987,5988,5991,5992,5994,5995,5996,5997,5998,6001,6004,6005,6006,6007,6008,6010,6011,6014,6015,6016,
    6017,6019,6020,6023,6024,6025,6026,6027,6028,6029,6030,6031,6032,6033,6034,6035,6036,6037,6038,6039,6040,6041,
    6042,6043,6044,6045,6046,6047,6048,6049,6050,6051,6052,6053,6054,6055,6056,6057,6058,6059,6060,6061,6062,6063,
    6064,6065,6066,6067,6068,6069,6070,6071,6072,6073,6074,6075,6078,6079,6080,6082,6083,6084,6085,6086,6088,6091,
    6092,6093,6094,6095,6096,6097,6098,6099,6100,6101,6102,6103,6104,6105,6106,6107,6108,6109,6110,6111,6112,6113,
    6114,6115,6116,6117,6118,6119,6120,6121,6122,6124,6125,6126,6127,6128,6129,6130,6131,6132,6133,6134,6135,6136,
    6137,6138,6139,6140,6141,6142,6143,6144,6145,6146,6147,6150,6152,6153,6154,6155,6156,6157,6158,6159,6160,6161,
    6162,6163,6164,6165,6166,6167,6168,6169,6170,6171,6172,6173,6174,6175,6176,6177,6178,6179,6180,6181,6182,6183,
    6184,6185,6186,6187,6188,6189,6190,6191,6192,6193,6194,6195,6196,6197,6198,6199,6200,6201,6202,6203,6204,6205,
    6206,6207,6208,6209,6210,6211,6212,6213,6214,6215,6216,6217,6218,6219,6220,6221,6222,6223,6224,6225,6226,6227,
    6228,6229,6230,6231,6232,6233,6234,6235,6236,6237,6238,6239,6240,6241,6242,6243,6244,6245,6246,6247,6248,6249,
    6250,6251,6296,6297,6300,6301,6303,6304,6305,6306,6307,6308,6309,6310,6311,6312,6313,6314,6315,6316,6317,6318,
    6319,6320,6321,6322,6323,6324,6325,6326,6327,6328,6329,6330,6331,6332,6333,6334,6335,6336,6337,6338,6339,6340,
    6341,6342,6343,6344,6345,6346,6347,6348,6349,6350,6351,6352,6360,6361,6364,6365,6366,6367,6369,6370,6371,6373,
    6374,6375,6376,6377,6378,6379,6380,6381,6382,6383,6384,6385,6386,6387,6388,6389,6390,6391,6392,6393,6394,6395,
    6396,6397,6398,6399,6400,6401,6402,6403,6404,6405,6406,6407,6408,6409,6410,6417,6418,6419,6420,6421,6422,6423,
    6424,6425,6426,6427,6428,6429,6430,6431,6432,6433,6434,6435,6436,6437,6438,6439,6440,6441,6455,6456,6457,6458,
    6459,6460,6461,13507,13508,13509,13510,13511,13512,13513,13514,13515,13516,13517,13518,13519,13520,13521,13522,
    13523,13524,13525,13526,13527,13528,13529,13530,13531,13532,13533,13534,13535,13536,13537,13538,13539,13540,13541,
    13542,13543,13544],[53,54,55,56,57,139,140],[510,511,513,514,515,516,517,518,520,522,523,524,525,526,527,922,923,
    924,925],[52,53],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 448 (.fork 432 (.fork 429 (.fork 427 (.fork 426 (.one 426 Edges.chunk00426) (.one 427
    Edges.chunk00427)) (.fork 428 (.one 428 Edges.chunk00428) (.one 429 Edges.chunk00429))) (.fork 431 (.fork 430
    (.one 430 Edges.chunk00430) (.one 431 Edges.chunk00431)) (.one 432 Edges.chunk00432))) (.fork 435 (.fork 434
    (.fork 433 (.one 433 Edges.chunk00433) (.one 434 Edges.chunk00434)) (.one 435 Edges.chunk00435)) (.fork 447
    (.fork 436 (.one 436 Edges.chunk00436) (.one 447 Edges.chunk00447)) (.one 448 Edges.chunk00448)))) (.fork 454
    (.fork 451 (.fork 450 (.fork 449 (.one 449 Edges.chunk00449) (.one 450 Edges.chunk00450)) (.one 451
    Edges.chunk00451)) (.fork 453 (.fork 452 (.one 452 Edges.chunk00452) (.one 453 Edges.chunk00453)) (.one 454
    Edges.chunk00454))) (.fork 1120 (.fork 1119 (.fork 456 (.one 456 Edges.chunk00456) (.one 1119 Edges.chunk01119))
    (.one 1120 Edges.chunk01120)) (.fork 1122 (.fork 1121 (.one 1121 Edges.chunk01121) (.one 1122 Edges.chunk01122))
    (.one 1123 Edges.chunk01123)))))
  gauge := ChunkTree.get (.one 280 Gauges.chunk00280)
  start := ChunkTree.get (.fork 56 (.fork 54 (.fork 53 (.one 53 OutputStarts.chunk00053) (.one 54
    OutputStarts.chunk00054)) (.fork 55 (.one 55 OutputStarts.chunk00055) (.one 56 OutputStarts.chunk00056)))
    (.fork 139 (.fork 57 (.one 57 OutputStarts.chunk00057) (.one 139 OutputStarts.chunk00139)) (.one 140
    OutputStarts.chunk00140)))
  out := ChunkTree.get (.fork 6200 (.fork 6082 (.fork 6023 (.fork 5982 (.fork 5968 (.fork 5961 (.fork 5958
    (.fork 5956 (.fork 5955 (.one 5955 Outputs.chunk05955) (.one 5956 Outputs.chunk05956)) (.fork 5957 (.one 5957
    Outputs.chunk05957) (.one 5958 Outputs.chunk05958))) (.fork 5960 (.fork 5959 (.one 5959 Outputs.chunk05959)
    (.one 5960 Outputs.chunk05960)) (.one 5961 Outputs.chunk05961))) (.fork 5965 (.fork 5963 (.fork 5962 (.one 5962
    Outputs.chunk05962) (.one 5963 Outputs.chunk05963)) (.fork 5964 (.one 5964 Outputs.chunk05964) (.one 5965
    Outputs.chunk05965))) (.fork 5967 (.fork 5966 (.one 5966 Outputs.chunk05966) (.one 5967 Outputs.chunk05967))
    (.one 5968 Outputs.chunk05968)))) (.fork 5975 (.fork 5972 (.fork 5970 (.fork 5969 (.one 5969 Outputs.chunk05969)
    (.one 5970 Outputs.chunk05970)) (.fork 5971 (.one 5971 Outputs.chunk05971) (.one 5972 Outputs.chunk05972)))
    (.fork 5974 (.fork 5973 (.one 5973 Outputs.chunk05973) (.one 5974 Outputs.chunk05974)) (.one 5975
    Outputs.chunk05975))) (.fork 5979 (.fork 5977 (.fork 5976 (.one 5976 Outputs.chunk05976) (.one 5977
    Outputs.chunk05977)) (.fork 5978 (.one 5978 Outputs.chunk05978) (.one 5979 Outputs.chunk05979))) (.fork 5981
    (.fork 5980 (.one 5980 Outputs.chunk05980) (.one 5981 Outputs.chunk05981)) (.one 5982 Outputs.chunk05982)))))
    (.fork 6001 (.fork 5991 (.fork 5986 (.fork 5984 (.fork 5983 (.one 5983 Outputs.chunk05983) (.one 5984
    Outputs.chunk05984)) (.fork 5985 (.one 5985 Outputs.chunk05985) (.one 5986 Outputs.chunk05986))) (.fork 5988
    (.fork 5987 (.one 5987 Outputs.chunk05987) (.one 5988 Outputs.chunk05988)) (.one 5991 Outputs.chunk05991)))
    (.fork 5996 (.fork 5994 (.fork 5992 (.one 5992 Outputs.chunk05992) (.one 5994 Outputs.chunk05994)) (.fork 5995
    (.one 5995 Outputs.chunk05995) (.one 5996 Outputs.chunk05996))) (.fork 5998 (.fork 5997 (.one 5997
    Outputs.chunk05997) (.one 5998 Outputs.chunk05998)) (.one 6001 Outputs.chunk06001)))) (.fork 6011 (.fork 6007
    (.fork 6005 (.fork 6004 (.one 6004 Outputs.chunk06004) (.one 6005 Outputs.chunk06005)) (.fork 6006 (.one 6006
    Outputs.chunk06006) (.one 6007 Outputs.chunk06007))) (.fork 6010 (.fork 6008 (.one 6008 Outputs.chunk06008)
    (.one 6010 Outputs.chunk06010)) (.one 6011 Outputs.chunk06011))) (.fork 6017 (.fork 6015 (.fork 6014 (.one 6014
    Outputs.chunk06014) (.one 6015 Outputs.chunk06015)) (.fork 6016 (.one 6016 Outputs.chunk06016) (.one 6017
    Outputs.chunk06017))) (.fork 6020 (.fork 6019 (.one 6019 Outputs.chunk06019) (.one 6020 Outputs.chunk06020))
    (.one 6023 Outputs.chunk06023)))))) (.fork 6051 (.fork 6037 (.fork 6030 (.fork 6027 (.fork 6025 (.fork 6024
    (.one 6024 Outputs.chunk06024) (.one 6025 Outputs.chunk06025)) (.fork 6026 (.one 6026 Outputs.chunk06026)
    (.one 6027 Outputs.chunk06027))) (.fork 6029 (.fork 6028 (.one 6028 Outputs.chunk06028) (.one 6029
    Outputs.chunk06029)) (.one 6030 Outputs.chunk06030))) (.fork 6034 (.fork 6032 (.fork 6031 (.one 6031
    Outputs.chunk06031) (.one 6032 Outputs.chunk06032)) (.fork 6033 (.one 6033 Outputs.chunk06033) (.one 6034
    Outputs.chunk06034))) (.fork 6036 (.fork 6035 (.one 6035 Outputs.chunk06035) (.one 6036 Outputs.chunk06036))
    (.one 6037 Outputs.chunk06037)))) (.fork 6044 (.fork 6041 (.fork 6039 (.fork 6038 (.one 6038 Outputs.chunk06038)
    (.one 6039 Outputs.chunk06039)) (.fork 6040 (.one 6040 Outputs.chunk06040) (.one 6041 Outputs.chunk06041)))
    (.fork 6043 (.fork 6042 (.one 6042 Outputs.chunk06042) (.one 6043 Outputs.chunk06043)) (.one 6044
    Outputs.chunk06044))) (.fork 6048 (.fork 6046 (.fork 6045 (.one 6045 Outputs.chunk06045) (.one 6046
    Outputs.chunk06046)) (.fork 6047 (.one 6047 Outputs.chunk06047) (.one 6048 Outputs.chunk06048))) (.fork 6050
    (.fork 6049 (.one 6049 Outputs.chunk06049) (.one 6050 Outputs.chunk06050)) (.one 6051 Outputs.chunk06051)))))
    (.fork 6065 (.fork 6058 (.fork 6055 (.fork 6053 (.fork 6052 (.one 6052 Outputs.chunk06052) (.one 6053
    Outputs.chunk06053)) (.fork 6054 (.one 6054 Outputs.chunk06054) (.one 6055 Outputs.chunk06055))) (.fork 6057
    (.fork 6056 (.one 6056 Outputs.chunk06056) (.one 6057 Outputs.chunk06057)) (.one 6058 Outputs.chunk06058)))
    (.fork 6062 (.fork 6060 (.fork 6059 (.one 6059 Outputs.chunk06059) (.one 6060 Outputs.chunk06060)) (.fork 6061
    (.one 6061 Outputs.chunk06061) (.one 6062 Outputs.chunk06062))) (.fork 6064 (.fork 6063 (.one 6063
    Outputs.chunk06063) (.one 6064 Outputs.chunk06064)) (.one 6065 Outputs.chunk06065)))) (.fork 6072 (.fork 6069
    (.fork 6067 (.fork 6066 (.one 6066 Outputs.chunk06066) (.one 6067 Outputs.chunk06067)) (.fork 6068 (.one 6068
    Outputs.chunk06068) (.one 6069 Outputs.chunk06069))) (.fork 6071 (.fork 6070 (.one 6070 Outputs.chunk06070)
    (.one 6071 Outputs.chunk06071)) (.one 6072 Outputs.chunk06072))) (.fork 6078 (.fork 6074 (.fork 6073 (.one 6073
    Outputs.chunk06073) (.one 6074 Outputs.chunk06074)) (.fork 6075 (.one 6075 Outputs.chunk06075) (.one 6078
    Outputs.chunk06078))) (.fork 6080 (.fork 6079 (.one 6079 Outputs.chunk06079) (.one 6080 Outputs.chunk06080))
    (.one 6082 Outputs.chunk06082))))))) (.fork 6142 (.fork 6113 (.fork 6099 (.fork 6092 (.fork 6086 (.fork 6084
    (.fork 6083 (.one 6083 Outputs.chunk06083) (.one 6084 Outputs.chunk06084)) (.fork 6085 (.one 6085
    Outputs.chunk06085) (.one 6086 Outputs.chunk06086))) (.fork 6091 (.fork 6088 (.one 6088 Outputs.chunk06088)
    (.one 6091 Outputs.chunk06091)) (.one 6092 Outputs.chunk06092))) (.fork 6096 (.fork 6094 (.fork 6093 (.one 6093
    Outputs.chunk06093) (.one 6094 Outputs.chunk06094)) (.fork 6095 (.one 6095 Outputs.chunk06095) (.one 6096
    Outputs.chunk06096))) (.fork 6098 (.fork 6097 (.one 6097 Outputs.chunk06097) (.one 6098 Outputs.chunk06098))
    (.one 6099 Outputs.chunk06099)))) (.fork 6106 (.fork 6103 (.fork 6101 (.fork 6100 (.one 6100 Outputs.chunk06100)
    (.one 6101 Outputs.chunk06101)) (.fork 6102 (.one 6102 Outputs.chunk06102) (.one 6103 Outputs.chunk06103)))
    (.fork 6105 (.fork 6104 (.one 6104 Outputs.chunk06104) (.one 6105 Outputs.chunk06105)) (.one 6106
    Outputs.chunk06106))) (.fork 6110 (.fork 6108 (.fork 6107 (.one 6107 Outputs.chunk06107) (.one 6108
    Outputs.chunk06108)) (.fork 6109 (.one 6109 Outputs.chunk06109) (.one 6110 Outputs.chunk06110))) (.fork 6112
    (.fork 6111 (.one 6111 Outputs.chunk06111) (.one 6112 Outputs.chunk06112)) (.one 6113 Outputs.chunk06113)))))
    (.fork 6128 (.fork 6120 (.fork 6117 (.fork 6115 (.fork 6114 (.one 6114 Outputs.chunk06114) (.one 6115
    Outputs.chunk06115)) (.fork 6116 (.one 6116 Outputs.chunk06116) (.one 6117 Outputs.chunk06117))) (.fork 6119
    (.fork 6118 (.one 6118 Outputs.chunk06118) (.one 6119 Outputs.chunk06119)) (.one 6120 Outputs.chunk06120)))
    (.fork 6125 (.fork 6122 (.fork 6121 (.one 6121 Outputs.chunk06121) (.one 6122 Outputs.chunk06122)) (.fork 6124
    (.one 6124 Outputs.chunk06124) (.one 6125 Outputs.chunk06125))) (.fork 6127 (.fork 6126 (.one 6126
    Outputs.chunk06126) (.one 6127 Outputs.chunk06127)) (.one 6128 Outputs.chunk06128)))) (.fork 6135 (.fork 6132
    (.fork 6130 (.fork 6129 (.one 6129 Outputs.chunk06129) (.one 6130 Outputs.chunk06130)) (.fork 6131 (.one 6131
    Outputs.chunk06131) (.one 6132 Outputs.chunk06132))) (.fork 6134 (.fork 6133 (.one 6133 Outputs.chunk06133)
    (.one 6134 Outputs.chunk06134)) (.one 6135 Outputs.chunk06135))) (.fork 6139 (.fork 6137 (.fork 6136 (.one 6136
    Outputs.chunk06136) (.one 6137 Outputs.chunk06137)) (.fork 6138 (.one 6138 Outputs.chunk06138) (.one 6139
    Outputs.chunk06139))) (.fork 6141 (.fork 6140 (.one 6140 Outputs.chunk06140) (.one 6141 Outputs.chunk06141))
    (.one 6142 Outputs.chunk06142)))))) (.fork 6173 (.fork 6159 (.fork 6152 (.fork 6146 (.fork 6144 (.fork 6143
    (.one 6143 Outputs.chunk06143) (.one 6144 Outputs.chunk06144)) (.fork 6145 (.one 6145 Outputs.chunk06145)
    (.one 6146 Outputs.chunk06146))) (.fork 6150 (.fork 6147 (.one 6147 Outputs.chunk06147) (.one 6150
    Outputs.chunk06150)) (.one 6152 Outputs.chunk06152))) (.fork 6156 (.fork 6154 (.fork 6153 (.one 6153
    Outputs.chunk06153) (.one 6154 Outputs.chunk06154)) (.fork 6155 (.one 6155 Outputs.chunk06155) (.one 6156
    Outputs.chunk06156))) (.fork 6158 (.fork 6157 (.one 6157 Outputs.chunk06157) (.one 6158 Outputs.chunk06158))
    (.one 6159 Outputs.chunk06159)))) (.fork 6166 (.fork 6163 (.fork 6161 (.fork 6160 (.one 6160 Outputs.chunk06160)
    (.one 6161 Outputs.chunk06161)) (.fork 6162 (.one 6162 Outputs.chunk06162) (.one 6163 Outputs.chunk06163)))
    (.fork 6165 (.fork 6164 (.one 6164 Outputs.chunk06164) (.one 6165 Outputs.chunk06165)) (.one 6166
    Outputs.chunk06166))) (.fork 6170 (.fork 6168 (.fork 6167 (.one 6167 Outputs.chunk06167) (.one 6168
    Outputs.chunk06168)) (.fork 6169 (.one 6169 Outputs.chunk06169) (.one 6170 Outputs.chunk06170))) (.fork 6172
    (.fork 6171 (.one 6171 Outputs.chunk06171) (.one 6172 Outputs.chunk06172)) (.one 6173 Outputs.chunk06173)))))
    (.fork 6187 (.fork 6180 (.fork 6177 (.fork 6175 (.fork 6174 (.one 6174 Outputs.chunk06174) (.one 6175
    Outputs.chunk06175)) (.fork 6176 (.one 6176 Outputs.chunk06176) (.one 6177 Outputs.chunk06177))) (.fork 6179
    (.fork 6178 (.one 6178 Outputs.chunk06178) (.one 6179 Outputs.chunk06179)) (.one 6180 Outputs.chunk06180)))
    (.fork 6184 (.fork 6182 (.fork 6181 (.one 6181 Outputs.chunk06181) (.one 6182 Outputs.chunk06182)) (.fork 6183
    (.one 6183 Outputs.chunk06183) (.one 6184 Outputs.chunk06184))) (.fork 6186 (.fork 6185 (.one 6185
    Outputs.chunk06185) (.one 6186 Outputs.chunk06186)) (.one 6187 Outputs.chunk06187)))) (.fork 6194 (.fork 6191
    (.fork 6189 (.fork 6188 (.one 6188 Outputs.chunk06188) (.one 6189 Outputs.chunk06189)) (.fork 6190 (.one 6190
    Outputs.chunk06190) (.one 6191 Outputs.chunk06191))) (.fork 6193 (.fork 6192 (.one 6192 Outputs.chunk06192)
    (.one 6193 Outputs.chunk06193)) (.one 6194 Outputs.chunk06194))) (.fork 6197 (.fork 6196 (.fork 6195 (.one 6195
    Outputs.chunk06195) (.one 6196 Outputs.chunk06196)) (.one 6197 Outputs.chunk06197)) (.fork 6199 (.fork 6198
    (.one 6198 Outputs.chunk06198) (.one 6199 Outputs.chunk06199)) (.one 6200 Outputs.chunk06200)))))))) (.fork 6367
    (.fork 6303 (.fork 6228 (.fork 6214 (.fork 6207 (.fork 6204 (.fork 6202 (.fork 6201 (.one 6201
    Outputs.chunk06201) (.one 6202 Outputs.chunk06202)) (.fork 6203 (.one 6203 Outputs.chunk06203) (.one 6204
    Outputs.chunk06204))) (.fork 6206 (.fork 6205 (.one 6205 Outputs.chunk06205) (.one 6206 Outputs.chunk06206))
    (.one 6207 Outputs.chunk06207))) (.fork 6211 (.fork 6209 (.fork 6208 (.one 6208 Outputs.chunk06208) (.one 6209
    Outputs.chunk06209)) (.fork 6210 (.one 6210 Outputs.chunk06210) (.one 6211 Outputs.chunk06211))) (.fork 6213
    (.fork 6212 (.one 6212 Outputs.chunk06212) (.one 6213 Outputs.chunk06213)) (.one 6214 Outputs.chunk06214))))
    (.fork 6221 (.fork 6218 (.fork 6216 (.fork 6215 (.one 6215 Outputs.chunk06215) (.one 6216 Outputs.chunk06216))
    (.fork 6217 (.one 6217 Outputs.chunk06217) (.one 6218 Outputs.chunk06218))) (.fork 6220 (.fork 6219 (.one 6219
    Outputs.chunk06219) (.one 6220 Outputs.chunk06220)) (.one 6221 Outputs.chunk06221))) (.fork 6225 (.fork 6223
    (.fork 6222 (.one 6222 Outputs.chunk06222) (.one 6223 Outputs.chunk06223)) (.fork 6224 (.one 6224
    Outputs.chunk06224) (.one 6225 Outputs.chunk06225))) (.fork 6227 (.fork 6226 (.one 6226 Outputs.chunk06226)
    (.one 6227 Outputs.chunk06227)) (.one 6228 Outputs.chunk06228))))) (.fork 6242 (.fork 6235 (.fork 6232
    (.fork 6230 (.fork 6229 (.one 6229 Outputs.chunk06229) (.one 6230 Outputs.chunk06230)) (.fork 6231 (.one 6231
    Outputs.chunk06231) (.one 6232 Outputs.chunk06232))) (.fork 6234 (.fork 6233 (.one 6233 Outputs.chunk06233)
    (.one 6234 Outputs.chunk06234)) (.one 6235 Outputs.chunk06235))) (.fork 6239 (.fork 6237 (.fork 6236 (.one 6236
    Outputs.chunk06236) (.one 6237 Outputs.chunk06237)) (.fork 6238 (.one 6238 Outputs.chunk06238) (.one 6239
    Outputs.chunk06239))) (.fork 6241 (.fork 6240 (.one 6240 Outputs.chunk06240) (.one 6241 Outputs.chunk06241))
    (.one 6242 Outputs.chunk06242)))) (.fork 6249 (.fork 6246 (.fork 6244 (.fork 6243 (.one 6243 Outputs.chunk06243)
    (.one 6244 Outputs.chunk06244)) (.fork 6245 (.one 6245 Outputs.chunk06245) (.one 6246 Outputs.chunk06246)))
    (.fork 6248 (.fork 6247 (.one 6247 Outputs.chunk06247) (.one 6248 Outputs.chunk06248)) (.one 6249
    Outputs.chunk06249))) (.fork 6297 (.fork 6251 (.fork 6250 (.one 6250 Outputs.chunk06250) (.one 6251
    Outputs.chunk06251)) (.fork 6296 (.one 6296 Outputs.chunk06296) (.one 6297 Outputs.chunk06297))) (.fork 6301
    (.fork 6300 (.one 6300 Outputs.chunk06300) (.one 6301 Outputs.chunk06301)) (.one 6303 Outputs.chunk06303))))))
    (.fork 6331 (.fork 6317 (.fork 6310 (.fork 6307 (.fork 6305 (.fork 6304 (.one 6304 Outputs.chunk06304) (.one 6305
    Outputs.chunk06305)) (.fork 6306 (.one 6306 Outputs.chunk06306) (.one 6307 Outputs.chunk06307))) (.fork 6309
    (.fork 6308 (.one 6308 Outputs.chunk06308) (.one 6309 Outputs.chunk06309)) (.one 6310 Outputs.chunk06310)))
    (.fork 6314 (.fork 6312 (.fork 6311 (.one 6311 Outputs.chunk06311) (.one 6312 Outputs.chunk06312)) (.fork 6313
    (.one 6313 Outputs.chunk06313) (.one 6314 Outputs.chunk06314))) (.fork 6316 (.fork 6315 (.one 6315
    Outputs.chunk06315) (.one 6316 Outputs.chunk06316)) (.one 6317 Outputs.chunk06317)))) (.fork 6324 (.fork 6321
    (.fork 6319 (.fork 6318 (.one 6318 Outputs.chunk06318) (.one 6319 Outputs.chunk06319)) (.fork 6320 (.one 6320
    Outputs.chunk06320) (.one 6321 Outputs.chunk06321))) (.fork 6323 (.fork 6322 (.one 6322 Outputs.chunk06322)
    (.one 6323 Outputs.chunk06323)) (.one 6324 Outputs.chunk06324))) (.fork 6328 (.fork 6326 (.fork 6325 (.one 6325
    Outputs.chunk06325) (.one 6326 Outputs.chunk06326)) (.fork 6327 (.one 6327 Outputs.chunk06327) (.one 6328
    Outputs.chunk06328))) (.fork 6330 (.fork 6329 (.one 6329 Outputs.chunk06329) (.one 6330 Outputs.chunk06330))
    (.one 6331 Outputs.chunk06331))))) (.fork 6345 (.fork 6338 (.fork 6335 (.fork 6333 (.fork 6332 (.one 6332
    Outputs.chunk06332) (.one 6333 Outputs.chunk06333)) (.fork 6334 (.one 6334 Outputs.chunk06334) (.one 6335
    Outputs.chunk06335))) (.fork 6337 (.fork 6336 (.one 6336 Outputs.chunk06336) (.one 6337 Outputs.chunk06337))
    (.one 6338 Outputs.chunk06338))) (.fork 6342 (.fork 6340 (.fork 6339 (.one 6339 Outputs.chunk06339) (.one 6340
    Outputs.chunk06340)) (.fork 6341 (.one 6341 Outputs.chunk06341) (.one 6342 Outputs.chunk06342))) (.fork 6344
    (.fork 6343 (.one 6343 Outputs.chunk06343) (.one 6344 Outputs.chunk06344)) (.one 6345 Outputs.chunk06345))))
    (.fork 6352 (.fork 6349 (.fork 6347 (.fork 6346 (.one 6346 Outputs.chunk06346) (.one 6347 Outputs.chunk06347))
    (.fork 6348 (.one 6348 Outputs.chunk06348) (.one 6349 Outputs.chunk06349))) (.fork 6351 (.fork 6350 (.one 6350
    Outputs.chunk06350) (.one 6351 Outputs.chunk06351)) (.one 6352 Outputs.chunk06352))) (.fork 6364 (.fork 6361
    (.fork 6360 (.one 6360 Outputs.chunk06360) (.one 6361 Outputs.chunk06361)) (.one 6364 Outputs.chunk06364))
    (.fork 6366 (.fork 6365 (.one 6365 Outputs.chunk06365) (.one 6366 Outputs.chunk06366)) (.one 6367
    Outputs.chunk06367))))))) (.fork 6431 (.fork 6397 (.fork 6383 (.fork 6376 (.fork 6373 (.fork 6370 (.fork 6369
    (.one 6369 Outputs.chunk06369) (.one 6370 Outputs.chunk06370)) (.fork 6371 (.one 6371 Outputs.chunk06371)
    (.one 6373 Outputs.chunk06373))) (.fork 6375 (.fork 6374 (.one 6374 Outputs.chunk06374) (.one 6375
    Outputs.chunk06375)) (.one 6376 Outputs.chunk06376))) (.fork 6380 (.fork 6378 (.fork 6377 (.one 6377
    Outputs.chunk06377) (.one 6378 Outputs.chunk06378)) (.fork 6379 (.one 6379 Outputs.chunk06379) (.one 6380
    Outputs.chunk06380))) (.fork 6382 (.fork 6381 (.one 6381 Outputs.chunk06381) (.one 6382 Outputs.chunk06382))
    (.one 6383 Outputs.chunk06383)))) (.fork 6390 (.fork 6387 (.fork 6385 (.fork 6384 (.one 6384 Outputs.chunk06384)
    (.one 6385 Outputs.chunk06385)) (.fork 6386 (.one 6386 Outputs.chunk06386) (.one 6387 Outputs.chunk06387)))
    (.fork 6389 (.fork 6388 (.one 6388 Outputs.chunk06388) (.one 6389 Outputs.chunk06389)) (.one 6390
    Outputs.chunk06390))) (.fork 6394 (.fork 6392 (.fork 6391 (.one 6391 Outputs.chunk06391) (.one 6392
    Outputs.chunk06392)) (.fork 6393 (.one 6393 Outputs.chunk06393) (.one 6394 Outputs.chunk06394))) (.fork 6396
    (.fork 6395 (.one 6395 Outputs.chunk06395) (.one 6396 Outputs.chunk06396)) (.one 6397 Outputs.chunk06397)))))
    (.fork 6417 (.fork 6404 (.fork 6401 (.fork 6399 (.fork 6398 (.one 6398 Outputs.chunk06398) (.one 6399
    Outputs.chunk06399)) (.fork 6400 (.one 6400 Outputs.chunk06400) (.one 6401 Outputs.chunk06401))) (.fork 6403
    (.fork 6402 (.one 6402 Outputs.chunk06402) (.one 6403 Outputs.chunk06403)) (.one 6404 Outputs.chunk06404)))
    (.fork 6408 (.fork 6406 (.fork 6405 (.one 6405 Outputs.chunk06405) (.one 6406 Outputs.chunk06406)) (.fork 6407
    (.one 6407 Outputs.chunk06407) (.one 6408 Outputs.chunk06408))) (.fork 6410 (.fork 6409 (.one 6409
    Outputs.chunk06409) (.one 6410 Outputs.chunk06410)) (.one 6417 Outputs.chunk06417)))) (.fork 6424 (.fork 6421
    (.fork 6419 (.fork 6418 (.one 6418 Outputs.chunk06418) (.one 6419 Outputs.chunk06419)) (.fork 6420 (.one 6420
    Outputs.chunk06420) (.one 6421 Outputs.chunk06421))) (.fork 6423 (.fork 6422 (.one 6422 Outputs.chunk06422)
    (.one 6423 Outputs.chunk06423)) (.one 6424 Outputs.chunk06424))) (.fork 6428 (.fork 6426 (.fork 6425 (.one 6425
    Outputs.chunk06425) (.one 6426 Outputs.chunk06426)) (.fork 6427 (.one 6427 Outputs.chunk06427) (.one 6428
    Outputs.chunk06428))) (.fork 6430 (.fork 6429 (.one 6429 Outputs.chunk06429) (.one 6430 Outputs.chunk06430))
    (.one 6431 Outputs.chunk06431)))))) (.fork 13517 (.fork 6458 (.fork 6438 (.fork 6435 (.fork 6433 (.fork 6432
    (.one 6432 Outputs.chunk06432) (.one 6433 Outputs.chunk06433)) (.fork 6434 (.one 6434 Outputs.chunk06434)
    (.one 6435 Outputs.chunk06435))) (.fork 6437 (.fork 6436 (.one 6436 Outputs.chunk06436) (.one 6437
    Outputs.chunk06437)) (.one 6438 Outputs.chunk06438))) (.fork 6455 (.fork 6440 (.fork 6439 (.one 6439
    Outputs.chunk06439) (.one 6440 Outputs.chunk06440)) (.fork 6441 (.one 6441 Outputs.chunk06441) (.one 6455
    Outputs.chunk06455))) (.fork 6457 (.fork 6456 (.one 6456 Outputs.chunk06456) (.one 6457 Outputs.chunk06457))
    (.one 6458 Outputs.chunk06458)))) (.fork 13510 (.fork 13507 (.fork 6460 (.fork 6459 (.one 6459
    Outputs.chunk06459) (.one 6460 Outputs.chunk06460)) (.fork 6461 (.one 6461 Outputs.chunk06461) (.one 13507
    Outputs.chunk13507))) (.fork 13509 (.fork 13508 (.one 13508 Outputs.chunk13508) (.one 13509 Outputs.chunk13509))
    (.one 13510 Outputs.chunk13510))) (.fork 13514 (.fork 13512 (.fork 13511 (.one 13511 Outputs.chunk13511)
    (.one 13512 Outputs.chunk13512)) (.fork 13513 (.one 13513 Outputs.chunk13513) (.one 13514 Outputs.chunk13514)))
    (.fork 13516 (.fork 13515 (.one 13515 Outputs.chunk13515) (.one 13516 Outputs.chunk13516)) (.one 13517
    Outputs.chunk13517))))) (.fork 13531 (.fork 13524 (.fork 13521 (.fork 13519 (.fork 13518 (.one 13518
    Outputs.chunk13518) (.one 13519 Outputs.chunk13519)) (.fork 13520 (.one 13520 Outputs.chunk13520) (.one 13521
    Outputs.chunk13521))) (.fork 13523 (.fork 13522 (.one 13522 Outputs.chunk13522) (.one 13523 Outputs.chunk13523))
    (.one 13524 Outputs.chunk13524))) (.fork 13528 (.fork 13526 (.fork 13525 (.one 13525 Outputs.chunk13525)
    (.one 13526 Outputs.chunk13526)) (.fork 13527 (.one 13527 Outputs.chunk13527) (.one 13528 Outputs.chunk13528)))
    (.fork 13530 (.fork 13529 (.one 13529 Outputs.chunk13529) (.one 13530 Outputs.chunk13530)) (.one 13531
    Outputs.chunk13531)))) (.fork 13538 (.fork 13535 (.fork 13533 (.fork 13532 (.one 13532 Outputs.chunk13532)
    (.one 13533 Outputs.chunk13533)) (.fork 13534 (.one 13534 Outputs.chunk13534) (.one 13535 Outputs.chunk13535)))
    (.fork 13537 (.fork 13536 (.one 13536 Outputs.chunk13536) (.one 13537 Outputs.chunk13537)) (.one 13538
    Outputs.chunk13538))) (.fork 13541 (.fork 13540 (.fork 13539 (.one 13539 Outputs.chunk13539) (.one 13540
    Outputs.chunk13540)) (.one 13541 Outputs.chunk13541)) (.fork 13543 (.fork 13542 (.one 13542 Outputs.chunk13542)
    (.one 13543 Outputs.chunk13543)) (.one 13544 Outputs.chunk13544)))))))))
  cstart := ChunkTree.get (.fork 56 (.fork 54 (.fork 53 (.one 53 CopyStarts.chunk00053) (.one 54
    CopyStarts.chunk00054)) (.fork 55 (.one 55 CopyStarts.chunk00055) (.one 56 CopyStarts.chunk00056))) (.fork 139
    (.fork 57 (.one 57 CopyStarts.chunk00057) (.one 139 CopyStarts.chunk00139)) (.one 140 CopyStarts.chunk00140)))
  copy := ChunkTree.get (.fork 522 (.fork 515 (.fork 513 (.fork 511 (.fork 510 (.one 510 Copies.chunk00510) (.one 511
    Copies.chunk00511)) (.one 513 Copies.chunk00513)) (.fork 514 (.one 514 Copies.chunk00514) (.one 515
    Copies.chunk00515))) (.fork 518 (.fork 517 (.fork 516 (.one 516 Copies.chunk00516) (.one 517 Copies.chunk00517))
    (.one 518 Copies.chunk00518)) (.fork 520 (.one 520 Copies.chunk00520) (.one 522 Copies.chunk00522)))) (.fork 527
    (.fork 525 (.fork 524 (.fork 523 (.one 523 Copies.chunk00523) (.one 524 Copies.chunk00524)) (.one 525
    Copies.chunk00525)) (.fork 526 (.one 526 Copies.chunk00526) (.one 527 Copies.chunk00527))) (.fork 923 (.fork 922
    (.one 922 Copies.chunk00922) (.one 923 Copies.chunk00923)) (.fork 924 (.one 924 Copies.chunk00924) (.one 925
    Copies.chunk00925)))))
  label := ChunkTree.get (.fork 52 (.one 52 Labels.chunk00052) (.one 53 Labels.chunk00053))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 286720 to 286727. -/
theorem rows000 : run test 286720 8 = true := by decide +kernel
/-- Rows 286728 to 286735. -/
theorem rows001 : run test 286728 8 = true := by decide +kernel
/-- Rows 286736 to 286743. -/
theorem rows002 : run test 286736 8 = true := by decide +kernel
/-- Rows 286744 to 286751. -/
theorem rows003 : run test 286744 8 = true := by decide +kernel
/-- Rows 286752 to 286759. -/
theorem rows004 : run test 286752 8 = true := by decide +kernel
/-- Rows 286760 to 286767. -/
theorem rows005 : run test 286760 8 = true := by decide +kernel
/-- Rows 286768 to 286775. -/
theorem rows006 : run test 286768 8 = true := by decide +kernel
/-- Rows 286776 to 286783. -/
theorem rows007 : run test 286776 8 = true := by decide +kernel
/-- Rows 286784 to 286791. -/
theorem rows008 : run test 286784 8 = true := by decide +kernel
/-- Rows 286792 to 286799. -/
theorem rows009 : run test 286792 8 = true := by decide +kernel
/-- Rows 286800 to 286807. -/
theorem rows010 : run test 286800 8 = true := by decide +kernel
/-- Rows 286808 to 286815. -/
theorem rows011 : run test 286808 8 = true := by decide +kernel
/-- Rows 286816 to 286823. -/
theorem rows012 : run test 286816 8 = true := by decide +kernel
/-- Rows 286824 to 286831. -/
theorem rows013 : run test 286824 8 = true := by decide +kernel
/-- Rows 286832 to 286839. -/
theorem rows014 : run test 286832 8 = true := by decide +kernel
/-- Rows 286840 to 286847. -/
theorem rows015 : run test 286840 8 = true := by decide +kernel
/-- Rows 286848 to 286855. -/
theorem rows016 : run test 286848 8 = true := by decide +kernel
/-- Rows 286856 to 286863. -/
theorem rows017 : run test 286856 8 = true := by decide +kernel
/-- Rows 286864 to 286871. -/
theorem rows018 : run test 286864 8 = true := by decide +kernel
/-- Rows 286872 to 286879. -/
theorem rows019 : run test 286872 8 = true := by decide +kernel
/-- Rows 286880 to 286887. -/
theorem rows020 : run test 286880 8 = true := by decide +kernel
/-- Rows 286888 to 286895. -/
theorem rows021 : run test 286888 8 = true := by decide +kernel
/-- Rows 286896 to 286903. -/
theorem rows022 : run test 286896 8 = true := by decide +kernel
/-- Rows 286904 to 286911. -/
theorem rows023 : run test 286904 8 = true := by decide +kernel
/-- Rows 286912 to 286919. -/
theorem rows024 : run test 286912 8 = true := by decide +kernel
/-- Rows 286920 to 286927. -/
theorem rows025 : run test 286920 8 = true := by decide +kernel
/-- Rows 286928 to 286935. -/
theorem rows026 : run test 286928 8 = true := by decide +kernel
/-- Rows 286936 to 286943. -/
theorem rows027 : run test 286936 8 = true := by decide +kernel
/-- Rows 286944 to 286951. -/
theorem rows028 : run test 286944 8 = true := by decide +kernel
/-- Rows 286952 to 286959. -/
theorem rows029 : run test 286952 8 = true := by decide +kernel
/-- Rows 286960 to 286967. -/
theorem rows030 : run test 286960 8 = true := by decide +kernel
/-- Rows 286968 to 286975. -/
theorem rows031 : run test 286968 8 = true := by decide +kernel
/-- Rows 286976 to 286983. -/
theorem rows032 : run test 286976 8 = true := by decide +kernel
/-- Rows 286984 to 286991. -/
theorem rows033 : run test 286984 8 = true := by decide +kernel
/-- Rows 286992 to 286999. -/
theorem rows034 : run test 286992 8 = true := by decide +kernel
/-- Rows 287000 to 287007. -/
theorem rows035 : run test 287000 8 = true := by decide +kernel
/-- Rows 287008 to 287015. -/
theorem rows036 : run test 287008 8 = true := by decide +kernel
/-- Rows 287016 to 287023. -/
theorem rows037 : run test 287016 8 = true := by decide +kernel
/-- Rows 287024 to 287031. -/
theorem rows038 : run test 287024 8 = true := by decide +kernel
/-- Rows 287032 to 287039. -/
theorem rows039 : run test 287032 8 = true := by decide +kernel
/-- Rows 287040 to 287047. -/
theorem rows040 : run test 287040 8 = true := by decide +kernel
/-- Rows 287048 to 287055. -/
theorem rows041 : run test 287048 8 = true := by decide +kernel
/-- Rows 287056 to 287063. -/
theorem rows042 : run test 287056 8 = true := by decide +kernel
/-- Rows 287064 to 287071. -/
theorem rows043 : run test 287064 8 = true := by decide +kernel
/-- Rows 287072 to 287079. -/
theorem rows044 : run test 287072 8 = true := by decide +kernel
/-- Rows 287080 to 287087. -/
theorem rows045 : run test 287080 8 = true := by decide +kernel
/-- Rows 287088 to 287095. -/
theorem rows046 : run test 287088 8 = true := by decide +kernel
/-- Rows 287096 to 287103. -/
theorem rows047 : run test 287096 8 = true := by decide +kernel
/-- Rows 287104 to 287111. -/
theorem rows048 : run test 287104 8 = true := by decide +kernel
/-- Rows 287112 to 287119. -/
theorem rows049 : run test 287112 8 = true := by decide +kernel
/-- Rows 287120 to 287127. -/
theorem rows050 : run test 287120 8 = true := by decide +kernel
/-- Rows 287128 to 287135. -/
theorem rows051 : run test 287128 8 = true := by decide +kernel
/-- Rows 287136 to 287143. -/
theorem rows052 : run test 287136 8 = true := by decide +kernel
/-- Rows 287144 to 287151. -/
theorem rows053 : run test 287144 8 = true := by decide +kernel
/-- Rows 287152 to 287159. -/
theorem rows054 : run test 287152 8 = true := by decide +kernel
/-- Rows 287160 to 287167. -/
theorem rows055 : run test 287160 8 = true := by decide +kernel
/-- Rows 287168 to 287175. -/
theorem rows056 : run test 287168 8 = true := by decide +kernel
/-- Rows 287176 to 287183. -/
theorem rows057 : run test 287176 8 = true := by decide +kernel
/-- Rows 287184 to 287191. -/
theorem rows058 : run test 287184 8 = true := by decide +kernel
/-- Rows 287192 to 287199. -/
theorem rows059 : run test 287192 8 = true := by decide +kernel
/-- Rows 287200 to 287207. -/
theorem rows060 : run test 287200 8 = true := by decide +kernel
/-- Rows 287208 to 287215. -/
theorem rows061 : run test 287208 8 = true := by decide +kernel
/-- Rows 287216 to 287223. -/
theorem rows062 : run test 287216 8 = true := by decide +kernel
/-- Rows 287224 to 287231. -/
theorem rows063 : run test 287224 8 = true := by decide +kernel
/-- Rows 287232 to 287239. -/
theorem rows064 : run test 287232 8 = true := by decide +kernel
/-- Rows 287240 to 287247. -/
theorem rows065 : run test 287240 8 = true := by decide +kernel
/-- Rows 287248 to 287255. -/
theorem rows066 : run test 287248 8 = true := by decide +kernel
/-- Rows 287256 to 287263. -/
theorem rows067 : run test 287256 8 = true := by decide +kernel
/-- Rows 287264 to 287271. -/
theorem rows068 : run test 287264 8 = true := by decide +kernel
/-- Rows 287272 to 287279. -/
theorem rows069 : run test 287272 8 = true := by decide +kernel
/-- Rows 287280 to 287287. -/
theorem rows070 : run test 287280 8 = true := by decide +kernel
/-- Rows 287288 to 287295. -/
theorem rows071 : run test 287288 8 = true := by decide +kernel
/-- Rows 287296 to 287303. -/
theorem rows072 : run test 287296 8 = true := by decide +kernel
/-- Rows 287304 to 287311. -/
theorem rows073 : run test 287304 8 = true := by decide +kernel
/-- Rows 287312 to 287319. -/
theorem rows074 : run test 287312 8 = true := by decide +kernel
/-- Rows 287320 to 287327. -/
theorem rows075 : run test 287320 8 = true := by decide +kernel
/-- Rows 287328 to 287335. -/
theorem rows076 : run test 287328 8 = true := by decide +kernel
/-- Rows 287336 to 287343. -/
theorem rows077 : run test 287336 8 = true := by decide +kernel
/-- Rows 287344 to 287351. -/
theorem rows078 : run test 287344 8 = true := by decide +kernel
/-- Rows 287352 to 287359. -/
theorem rows079 : run test 287352 8 = true := by decide +kernel
/-- Rows 287360 to 287367. -/
theorem rows080 : run test 287360 8 = true := by decide +kernel
/-- Rows 287368 to 287375. -/
theorem rows081 : run test 287368 8 = true := by decide +kernel
/-- Rows 287376 to 287383. -/
theorem rows082 : run test 287376 8 = true := by decide +kernel
/-- Rows 287384 to 287391. -/
theorem rows083 : run test 287384 8 = true := by decide +kernel
/-- Rows 287392 to 287399. -/
theorem rows084 : run test 287392 8 = true := by decide +kernel
/-- Rows 287400 to 287407. -/
theorem rows085 : run test 287400 8 = true := by decide +kernel
/-- Rows 287408 to 287415. -/
theorem rows086 : run test 287408 8 = true := by decide +kernel
/-- Rows 287416 to 287423. -/
theorem rows087 : run test 287416 8 = true := by decide +kernel
/-- Rows 287424 to 287431. -/
theorem rows088 : run test 287424 8 = true := by decide +kernel
/-- Rows 287432 to 287439. -/
theorem rows089 : run test 287432 8 = true := by decide +kernel
/-- Rows 287440 to 287447. -/
theorem rows090 : run test 287440 8 = true := by decide +kernel
/-- Rows 287448 to 287455. -/
theorem rows091 : run test 287448 8 = true := by decide +kernel
/-- Rows 287456 to 287463. -/
theorem rows092 : run test 287456 8 = true := by decide +kernel
/-- Rows 287464 to 287471. -/
theorem rows093 : run test 287464 8 = true := by decide +kernel
/-- Rows 287472 to 287479. -/
theorem rows094 : run test 287472 8 = true := by decide +kernel
/-- Rows 287480 to 287487. -/
theorem rows095 : run test 287480 8 = true := by decide +kernel
/-- Rows 287488 to 287495. -/
theorem rows096 : run test 287488 8 = true := by decide +kernel
/-- Rows 287496 to 287503. -/
theorem rows097 : run test 287496 8 = true := by decide +kernel
/-- Rows 287504 to 287511. -/
theorem rows098 : run test 287504 8 = true := by decide +kernel
/-- Rows 287512 to 287519. -/
theorem rows099 : run test 287512 8 = true := by decide +kernel
/-- Rows 287520 to 287527. -/
theorem rows100 : run test 287520 8 = true := by decide +kernel
/-- Rows 287528 to 287535. -/
theorem rows101 : run test 287528 8 = true := by decide +kernel
/-- Rows 287536 to 287543. -/
theorem rows102 : run test 287536 8 = true := by decide +kernel
/-- Rows 287544 to 287551. -/
theorem rows103 : run test 287544 8 = true := by decide +kernel
/-- Rows 287552 to 287559. -/
theorem rows104 : run test 287552 8 = true := by decide +kernel
/-- Rows 287560 to 287567. -/
theorem rows105 : run test 287560 8 = true := by decide +kernel
/-- Rows 287568 to 287575. -/
theorem rows106 : run test 287568 8 = true := by decide +kernel
/-- Rows 287576 to 287583. -/
theorem rows107 : run test 287576 8 = true := by decide +kernel
/-- Rows 287584 to 287591. -/
theorem rows108 : run test 287584 8 = true := by decide +kernel
/-- Rows 287592 to 287599. -/
theorem rows109 : run test 287592 8 = true := by decide +kernel
/-- Rows 287600 to 287607. -/
theorem rows110 : run test 287600 8 = true := by decide +kernel
/-- Rows 287608 to 287615. -/
theorem rows111 : run test 287608 8 = true := by decide +kernel
/-- Rows 287616 to 287623. -/
theorem rows112 : run test 287616 8 = true := by decide +kernel
/-- Rows 287624 to 287631. -/
theorem rows113 : run test 287624 8 = true := by decide +kernel
/-- Rows 287632 to 287639. -/
theorem rows114 : run test 287632 8 = true := by decide +kernel
/-- Rows 287640 to 287647. -/
theorem rows115 : run test 287640 8 = true := by decide +kernel
/-- Rows 287648 to 287655. -/
theorem rows116 : run test 287648 8 = true := by decide +kernel
/-- Rows 287656 to 287663. -/
theorem rows117 : run test 287656 8 = true := by decide +kernel
/-- Rows 287664 to 287671. -/
theorem rows118 : run test 287664 8 = true := by decide +kernel
/-- Rows 287672 to 287679. -/
theorem rows119 : run test 287672 8 = true := by decide +kernel
/-- Rows 287680 to 287687. -/
theorem rows120 : run test 287680 8 = true := by decide +kernel
/-- Rows 287688 to 287695. -/
theorem rows121 : run test 287688 8 = true := by decide +kernel
/-- Rows 287696 to 287703. -/
theorem rows122 : run test 287696 8 = true := by decide +kernel
/-- Rows 287704 to 287711. -/
theorem rows123 : run test 287704 8 = true := by decide +kernel
/-- Rows 287712 to 287719. -/
theorem rows124 : run test 287712 8 = true := by decide +kernel
/-- Rows 287720 to 287727. -/
theorem rows125 : run test 287720 8 = true := by decide +kernel
/-- Rows 287728 to 287735. -/
theorem rows126 : run test 287728 8 = true := by decide +kernel
/-- Rows 287736 to 287743. -/
theorem rows127 : run test 287736 8 = true := by decide +kernel

/-- Rows 286720 to 286847 pass. -/
theorem upto0016 : Upto test 286720 128 :=
  Upto.nil (p := test) (a := 286720) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 286720 to 286975 pass. -/
theorem upto0032 : Upto test 286720 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 286720 to 287103 pass. -/
theorem upto0048 : Upto test 286720 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 286720 to 287231 pass. -/
theorem upto0064 : Upto test 286720 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 286720 to 287359 pass. -/
theorem upto0080 : Upto test 286720 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 286720 to 287487 pass. -/
theorem upto0096 : Upto test 286720 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 286720 to 287615 pass. -/
theorem upto0112 : Upto test 286720 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 286720 to 287743 pass. -/
theorem rows : Upto test 286720 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part280
