import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part053
import Growth1324.Upper.Data.Rows.Outputs.Part054
import Growth1324.Upper.Data.Rows.Outputs.Part055
import Growth1324.Upper.Data.Rows.Outputs.Part073
import Growth1324.Upper.Data.Rows.Outputs.Part074
import Growth1324.Upper.Data.Rows.Outputs.Part076
import Growth1324.Upper.Data.Rows.Outputs.Part077
import Growth1324.Upper.Data.Rows.Outputs.Part078
import Growth1324.Upper.Data.Rows.Outputs.Part079

/-! Rows 110592 to 111615 of the row test, window 108 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part108` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part108
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[336,337,338,339,340,417,418,428,429,431,432,433,434,435],[108],[42,
    52,53,54],[4174,4175,4176,4177,4178,4179,4180,4181,4182,4183,4184,4185,4186,4187,4188,4189,4190,4191,4192,4193,
    4194,4195,4196,4197,4198,4199,4200,4201,4202,4203,4204,4205,4206,4207,4208,4209,4211,4212,4213,4214,4215,4216,
    4217,4218,4219,4220,4221,4222,4223,4224,4225,4226,4227,4228,4229,4230,4231,4232,4233,4234,4235,4236,4237,4238,
    4239,4240,4241,4242,4243,4244,4245,4246,4247,4248,4249,4250,4251,4252,4253,4254,4255,4256,4257,4258,4259,4260,
    4261,4262,4263,4264,4265,4266,4267,4269,4270,4271,4272,4273,4274,4275,4276,4277,4278,4279,4280,4281,4282,4283,
    4284,4285,4286,4287,4288,4289,4290,4291,4292,4293,4294,4295,4296,4297,4298,4299,4300,4301,4302,5767,5768,5769,
    5770,5771,5772,5773,5774,5775,5776,5777,5778,5779,5780,5781,5783,5784,5785,5786,5787,6004,6005,6006,6007,6008,
    6010,6014,6015,6016,6017,6019,6094,6101,6108,6109,6110,6111,6112,6113,6114,6115,6116,6117,6118,6119,6120,6121,
    6122,6123,6124,6125,6126,6127,6128,6129,6130,6131,6132,6133,6134,6135,6136,6137,6138,6139,6140,6141,6142,6143,
    6144,6145,6146,6147,6148,6149,6150,6151,6152,6153,6154,6155,6156,6157,6158,6159,6160,6161,6162,6163,6164,6165,
    6166,6167,6168,6169,6170,6171,6172,6173,6174,6175,6176,6177,6178,6179,6180,6181,6182,6183,6184,6185,6186,6187,
    6188,6189,6190,6191,6192,6193,6194,6195,6196,6197,6198,6199,6200,6201,6202,6203,6204,6205,6206,6207,6208,6209,
    6210,6211,6212,6213,6214,6215,6216,6217,6218,6219,6220,6221,6222,6223,6224,6225,6226,6227,6228,6229,6230,6231,
    6232,6233,6234],[42,52,53,54],[405,406,407,408,497,512,513,514],[13],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 418 (.fork 339 (.fork 337 (.fork 336 (.one 336 Edges.chunk00336) (.one 337
    Edges.chunk00337)) (.fork 338 (.one 338 Edges.chunk00338) (.one 339 Edges.chunk00339))) (.fork 417 (.fork 340
    (.one 340 Edges.chunk00340) (.one 417 Edges.chunk00417)) (.one 418 Edges.chunk00418))) (.fork 432 (.fork 429
    (.fork 428 (.one 428 Edges.chunk00428) (.one 429 Edges.chunk00429)) (.fork 431 (.one 431 Edges.chunk00431)
    (.one 432 Edges.chunk00432))) (.fork 434 (.fork 433 (.one 433 Edges.chunk00433) (.one 434 Edges.chunk00434))
    (.one 435 Edges.chunk00435))))
  gauge := ChunkTree.get (.one 108 Gauges.chunk00108)
  start := ChunkTree.get (.fork 52 (.fork 42 (.one 42 OutputStarts.chunk00042) (.one 52 OutputStarts.chunk00052))
    (.fork 53 (.one 53 OutputStarts.chunk00053) (.one 54 OutputStarts.chunk00054)))
  out := ChunkTree.get (.fork 5784 (.fork 4246 (.fork 4209 (.fork 4191 (.fork 4182 (.fork 4178 (.fork 4176
    (.fork 4175 (.fork 4174 (.one 4174 Outputs.chunk04174) (.one 4175 Outputs.chunk04175)) (.one 4176
    Outputs.chunk04176)) (.fork 4177 (.one 4177 Outputs.chunk04177) (.one 4178 Outputs.chunk04178))) (.fork 4180
    (.fork 4179 (.one 4179 Outputs.chunk04179) (.one 4180 Outputs.chunk04180)) (.fork 4181 (.one 4181
    Outputs.chunk04181) (.one 4182 Outputs.chunk04182)))) (.fork 4187 (.fork 4185 (.fork 4184 (.fork 4183 (.one 4183
    Outputs.chunk04183) (.one 4184 Outputs.chunk04184)) (.one 4185 Outputs.chunk04185)) (.fork 4186 (.one 4186
    Outputs.chunk04186) (.one 4187 Outputs.chunk04187))) (.fork 4189 (.fork 4188 (.one 4188 Outputs.chunk04188)
    (.one 4189 Outputs.chunk04189)) (.fork 4190 (.one 4190 Outputs.chunk04190) (.one 4191 Outputs.chunk04191)))))
    (.fork 4200 (.fork 4196 (.fork 4194 (.fork 4193 (.fork 4192 (.one 4192 Outputs.chunk04192) (.one 4193
    Outputs.chunk04193)) (.one 4194 Outputs.chunk04194)) (.fork 4195 (.one 4195 Outputs.chunk04195) (.one 4196
    Outputs.chunk04196))) (.fork 4198 (.fork 4197 (.one 4197 Outputs.chunk04197) (.one 4198 Outputs.chunk04198))
    (.fork 4199 (.one 4199 Outputs.chunk04199) (.one 4200 Outputs.chunk04200)))) (.fork 4205 (.fork 4203 (.fork 4202
    (.fork 4201 (.one 4201 Outputs.chunk04201) (.one 4202 Outputs.chunk04202)) (.one 4203 Outputs.chunk04203))
    (.fork 4204 (.one 4204 Outputs.chunk04204) (.one 4205 Outputs.chunk04205))) (.fork 4207 (.fork 4206 (.one 4206
    Outputs.chunk04206) (.one 4207 Outputs.chunk04207)) (.fork 4208 (.one 4208 Outputs.chunk04208) (.one 4209
    Outputs.chunk04209)))))) (.fork 4228 (.fork 4219 (.fork 4215 (.fork 4213 (.fork 4212 (.fork 4211 (.one 4211
    Outputs.chunk04211) (.one 4212 Outputs.chunk04212)) (.one 4213 Outputs.chunk04213)) (.fork 4214 (.one 4214
    Outputs.chunk04214) (.one 4215 Outputs.chunk04215))) (.fork 4217 (.fork 4216 (.one 4216 Outputs.chunk04216)
    (.one 4217 Outputs.chunk04217)) (.fork 4218 (.one 4218 Outputs.chunk04218) (.one 4219 Outputs.chunk04219))))
    (.fork 4224 (.fork 4222 (.fork 4221 (.fork 4220 (.one 4220 Outputs.chunk04220) (.one 4221 Outputs.chunk04221))
    (.one 4222 Outputs.chunk04222)) (.fork 4223 (.one 4223 Outputs.chunk04223) (.one 4224 Outputs.chunk04224)))
    (.fork 4226 (.fork 4225 (.one 4225 Outputs.chunk04225) (.one 4226 Outputs.chunk04226)) (.fork 4227 (.one 4227
    Outputs.chunk04227) (.one 4228 Outputs.chunk04228))))) (.fork 4237 (.fork 4233 (.fork 4231 (.fork 4230
    (.fork 4229 (.one 4229 Outputs.chunk04229) (.one 4230 Outputs.chunk04230)) (.one 4231 Outputs.chunk04231))
    (.fork 4232 (.one 4232 Outputs.chunk04232) (.one 4233 Outputs.chunk04233))) (.fork 4235 (.fork 4234 (.one 4234
    Outputs.chunk04234) (.one 4235 Outputs.chunk04235)) (.fork 4236 (.one 4236 Outputs.chunk04236) (.one 4237
    Outputs.chunk04237)))) (.fork 4242 (.fork 4240 (.fork 4239 (.fork 4238 (.one 4238 Outputs.chunk04238) (.one 4239
    Outputs.chunk04239)) (.one 4240 Outputs.chunk04240)) (.fork 4241 (.one 4241 Outputs.chunk04241) (.one 4242
    Outputs.chunk04242))) (.fork 4244 (.fork 4243 (.one 4243 Outputs.chunk04243) (.one 4244 Outputs.chunk04244))
    (.fork 4245 (.one 4245 Outputs.chunk04245) (.one 4246 Outputs.chunk04246))))))) (.fork 4283 (.fork 4264
    (.fork 4255 (.fork 4251 (.fork 4249 (.fork 4248 (.fork 4247 (.one 4247 Outputs.chunk04247) (.one 4248
    Outputs.chunk04248)) (.one 4249 Outputs.chunk04249)) (.fork 4250 (.one 4250 Outputs.chunk04250) (.one 4251
    Outputs.chunk04251))) (.fork 4253 (.fork 4252 (.one 4252 Outputs.chunk04252) (.one 4253 Outputs.chunk04253))
    (.fork 4254 (.one 4254 Outputs.chunk04254) (.one 4255 Outputs.chunk04255)))) (.fork 4260 (.fork 4258 (.fork 4257
    (.fork 4256 (.one 4256 Outputs.chunk04256) (.one 4257 Outputs.chunk04257)) (.one 4258 Outputs.chunk04258))
    (.fork 4259 (.one 4259 Outputs.chunk04259) (.one 4260 Outputs.chunk04260))) (.fork 4262 (.fork 4261 (.one 4261
    Outputs.chunk04261) (.one 4262 Outputs.chunk04262)) (.fork 4263 (.one 4263 Outputs.chunk04263) (.one 4264
    Outputs.chunk04264))))) (.fork 4274 (.fork 4270 (.fork 4267 (.fork 4266 (.fork 4265 (.one 4265
    Outputs.chunk04265) (.one 4266 Outputs.chunk04266)) (.one 4267 Outputs.chunk04267)) (.fork 4269 (.one 4269
    Outputs.chunk04269) (.one 4270 Outputs.chunk04270))) (.fork 4272 (.fork 4271 (.one 4271 Outputs.chunk04271)
    (.one 4272 Outputs.chunk04272)) (.fork 4273 (.one 4273 Outputs.chunk04273) (.one 4274 Outputs.chunk04274))))
    (.fork 4279 (.fork 4277 (.fork 4276 (.fork 4275 (.one 4275 Outputs.chunk04275) (.one 4276 Outputs.chunk04276))
    (.one 4277 Outputs.chunk04277)) (.fork 4278 (.one 4278 Outputs.chunk04278) (.one 4279 Outputs.chunk04279)))
    (.fork 4281 (.fork 4280 (.one 4280 Outputs.chunk04280) (.one 4281 Outputs.chunk04281)) (.fork 4282 (.one 4282
    Outputs.chunk04282) (.one 4283 Outputs.chunk04283)))))) (.fork 4301 (.fork 4292 (.fork 4288 (.fork 4286
    (.fork 4285 (.fork 4284 (.one 4284 Outputs.chunk04284) (.one 4285 Outputs.chunk04285)) (.one 4286
    Outputs.chunk04286)) (.fork 4287 (.one 4287 Outputs.chunk04287) (.one 4288 Outputs.chunk04288))) (.fork 4290
    (.fork 4289 (.one 4289 Outputs.chunk04289) (.one 4290 Outputs.chunk04290)) (.fork 4291 (.one 4291
    Outputs.chunk04291) (.one 4292 Outputs.chunk04292)))) (.fork 4297 (.fork 4295 (.fork 4294 (.fork 4293 (.one 4293
    Outputs.chunk04293) (.one 4294 Outputs.chunk04294)) (.one 4295 Outputs.chunk04295)) (.fork 4296 (.one 4296
    Outputs.chunk04296) (.one 4297 Outputs.chunk04297))) (.fork 4299 (.fork 4298 (.one 4298 Outputs.chunk04298)
    (.one 4299 Outputs.chunk04299)) (.fork 4300 (.one 4300 Outputs.chunk04300) (.one 4301 Outputs.chunk04301)))))
    (.fork 5774 (.fork 5770 (.fork 5768 (.fork 5767 (.fork 4302 (.one 4302 Outputs.chunk04302) (.one 5767
    Outputs.chunk05767)) (.one 5768 Outputs.chunk05768)) (.fork 5769 (.one 5769 Outputs.chunk05769) (.one 5770
    Outputs.chunk05770))) (.fork 5772 (.fork 5771 (.one 5771 Outputs.chunk05771) (.one 5772 Outputs.chunk05772))
    (.fork 5773 (.one 5773 Outputs.chunk05773) (.one 5774 Outputs.chunk05774)))) (.fork 5779 (.fork 5777 (.fork 5776
    (.fork 5775 (.one 5775 Outputs.chunk05775) (.one 5776 Outputs.chunk05776)) (.one 5777 Outputs.chunk05777))
    (.fork 5778 (.one 5778 Outputs.chunk05778) (.one 5779 Outputs.chunk05779))) (.fork 5781 (.fork 5780 (.one 5780
    Outputs.chunk05780) (.one 5781 Outputs.chunk05781)) (.fork 5783 (.one 5783 Outputs.chunk05783) (.one 5784
    Outputs.chunk05784)))))))) (.fork 6163 (.fork 6127 (.fork 6109 (.fork 6010 (.fork 6005 (.fork 5787 (.fork 5786
    (.fork 5785 (.one 5785 Outputs.chunk05785) (.one 5786 Outputs.chunk05786)) (.one 5787 Outputs.chunk05787))
    (.fork 6004 (.one 6004 Outputs.chunk06004) (.one 6005 Outputs.chunk06005))) (.fork 6007 (.fork 6006 (.one 6006
    Outputs.chunk06006) (.one 6007 Outputs.chunk06007)) (.fork 6008 (.one 6008 Outputs.chunk06008) (.one 6010
    Outputs.chunk06010)))) (.fork 6019 (.fork 6016 (.fork 6015 (.fork 6014 (.one 6014 Outputs.chunk06014) (.one 6015
    Outputs.chunk06015)) (.one 6016 Outputs.chunk06016)) (.fork 6017 (.one 6017 Outputs.chunk06017) (.one 6019
    Outputs.chunk06019))) (.fork 6101 (.fork 6094 (.one 6094 Outputs.chunk06094) (.one 6101 Outputs.chunk06101))
    (.fork 6108 (.one 6108 Outputs.chunk06108) (.one 6109 Outputs.chunk06109))))) (.fork 6118 (.fork 6114 (.fork 6112
    (.fork 6111 (.fork 6110 (.one 6110 Outputs.chunk06110) (.one 6111 Outputs.chunk06111)) (.one 6112
    Outputs.chunk06112)) (.fork 6113 (.one 6113 Outputs.chunk06113) (.one 6114 Outputs.chunk06114))) (.fork 6116
    (.fork 6115 (.one 6115 Outputs.chunk06115) (.one 6116 Outputs.chunk06116)) (.fork 6117 (.one 6117
    Outputs.chunk06117) (.one 6118 Outputs.chunk06118)))) (.fork 6123 (.fork 6121 (.fork 6120 (.fork 6119 (.one 6119
    Outputs.chunk06119) (.one 6120 Outputs.chunk06120)) (.one 6121 Outputs.chunk06121)) (.fork 6122 (.one 6122
    Outputs.chunk06122) (.one 6123 Outputs.chunk06123))) (.fork 6125 (.fork 6124 (.one 6124 Outputs.chunk06124)
    (.one 6125 Outputs.chunk06125)) (.fork 6126 (.one 6126 Outputs.chunk06126) (.one 6127 Outputs.chunk06127))))))
    (.fork 6145 (.fork 6136 (.fork 6132 (.fork 6130 (.fork 6129 (.fork 6128 (.one 6128 Outputs.chunk06128) (.one 6129
    Outputs.chunk06129)) (.one 6130 Outputs.chunk06130)) (.fork 6131 (.one 6131 Outputs.chunk06131) (.one 6132
    Outputs.chunk06132))) (.fork 6134 (.fork 6133 (.one 6133 Outputs.chunk06133) (.one 6134 Outputs.chunk06134))
    (.fork 6135 (.one 6135 Outputs.chunk06135) (.one 6136 Outputs.chunk06136)))) (.fork 6141 (.fork 6139 (.fork 6138
    (.fork 6137 (.one 6137 Outputs.chunk06137) (.one 6138 Outputs.chunk06138)) (.one 6139 Outputs.chunk06139))
    (.fork 6140 (.one 6140 Outputs.chunk06140) (.one 6141 Outputs.chunk06141))) (.fork 6143 (.fork 6142 (.one 6142
    Outputs.chunk06142) (.one 6143 Outputs.chunk06143)) (.fork 6144 (.one 6144 Outputs.chunk06144) (.one 6145
    Outputs.chunk06145))))) (.fork 6154 (.fork 6150 (.fork 6148 (.fork 6147 (.fork 6146 (.one 6146
    Outputs.chunk06146) (.one 6147 Outputs.chunk06147)) (.one 6148 Outputs.chunk06148)) (.fork 6149 (.one 6149
    Outputs.chunk06149) (.one 6150 Outputs.chunk06150))) (.fork 6152 (.fork 6151 (.one 6151 Outputs.chunk06151)
    (.one 6152 Outputs.chunk06152)) (.fork 6153 (.one 6153 Outputs.chunk06153) (.one 6154 Outputs.chunk06154))))
    (.fork 6159 (.fork 6157 (.fork 6156 (.fork 6155 (.one 6155 Outputs.chunk06155) (.one 6156 Outputs.chunk06156))
    (.one 6157 Outputs.chunk06157)) (.fork 6158 (.one 6158 Outputs.chunk06158) (.one 6159 Outputs.chunk06159)))
    (.fork 6161 (.fork 6160 (.one 6160 Outputs.chunk06160) (.one 6161 Outputs.chunk06161)) (.fork 6162 (.one 6162
    Outputs.chunk06162) (.one 6163 Outputs.chunk06163))))))) (.fork 6199 (.fork 6181 (.fork 6172 (.fork 6168
    (.fork 6166 (.fork 6165 (.fork 6164 (.one 6164 Outputs.chunk06164) (.one 6165 Outputs.chunk06165)) (.one 6166
    Outputs.chunk06166)) (.fork 6167 (.one 6167 Outputs.chunk06167) (.one 6168 Outputs.chunk06168))) (.fork 6170
    (.fork 6169 (.one 6169 Outputs.chunk06169) (.one 6170 Outputs.chunk06170)) (.fork 6171 (.one 6171
    Outputs.chunk06171) (.one 6172 Outputs.chunk06172)))) (.fork 6177 (.fork 6175 (.fork 6174 (.fork 6173 (.one 6173
    Outputs.chunk06173) (.one 6174 Outputs.chunk06174)) (.one 6175 Outputs.chunk06175)) (.fork 6176 (.one 6176
    Outputs.chunk06176) (.one 6177 Outputs.chunk06177))) (.fork 6179 (.fork 6178 (.one 6178 Outputs.chunk06178)
    (.one 6179 Outputs.chunk06179)) (.fork 6180 (.one 6180 Outputs.chunk06180) (.one 6181 Outputs.chunk06181)))))
    (.fork 6190 (.fork 6186 (.fork 6184 (.fork 6183 (.fork 6182 (.one 6182 Outputs.chunk06182) (.one 6183
    Outputs.chunk06183)) (.one 6184 Outputs.chunk06184)) (.fork 6185 (.one 6185 Outputs.chunk06185) (.one 6186
    Outputs.chunk06186))) (.fork 6188 (.fork 6187 (.one 6187 Outputs.chunk06187) (.one 6188 Outputs.chunk06188))
    (.fork 6189 (.one 6189 Outputs.chunk06189) (.one 6190 Outputs.chunk06190)))) (.fork 6195 (.fork 6193 (.fork 6192
    (.fork 6191 (.one 6191 Outputs.chunk06191) (.one 6192 Outputs.chunk06192)) (.one 6193 Outputs.chunk06193))
    (.fork 6194 (.one 6194 Outputs.chunk06194) (.one 6195 Outputs.chunk06195))) (.fork 6197 (.fork 6196 (.one 6196
    Outputs.chunk06196) (.one 6197 Outputs.chunk06197)) (.fork 6198 (.one 6198 Outputs.chunk06198) (.one 6199
    Outputs.chunk06199)))))) (.fork 6217 (.fork 6208 (.fork 6204 (.fork 6202 (.fork 6201 (.fork 6200 (.one 6200
    Outputs.chunk06200) (.one 6201 Outputs.chunk06201)) (.one 6202 Outputs.chunk06202)) (.fork 6203 (.one 6203
    Outputs.chunk06203) (.one 6204 Outputs.chunk06204))) (.fork 6206 (.fork 6205 (.one 6205 Outputs.chunk06205)
    (.one 6206 Outputs.chunk06206)) (.fork 6207 (.one 6207 Outputs.chunk06207) (.one 6208 Outputs.chunk06208))))
    (.fork 6213 (.fork 6211 (.fork 6210 (.fork 6209 (.one 6209 Outputs.chunk06209) (.one 6210 Outputs.chunk06210))
    (.one 6211 Outputs.chunk06211)) (.fork 6212 (.one 6212 Outputs.chunk06212) (.one 6213 Outputs.chunk06213)))
    (.fork 6215 (.fork 6214 (.one 6214 Outputs.chunk06214) (.one 6215 Outputs.chunk06215)) (.fork 6216 (.one 6216
    Outputs.chunk06216) (.one 6217 Outputs.chunk06217))))) (.fork 6226 (.fork 6222 (.fork 6220 (.fork 6219
    (.fork 6218 (.one 6218 Outputs.chunk06218) (.one 6219 Outputs.chunk06219)) (.one 6220 Outputs.chunk06220))
    (.fork 6221 (.one 6221 Outputs.chunk06221) (.one 6222 Outputs.chunk06222))) (.fork 6224 (.fork 6223 (.one 6223
    Outputs.chunk06223) (.one 6224 Outputs.chunk06224)) (.fork 6225 (.one 6225 Outputs.chunk06225) (.one 6226
    Outputs.chunk06226)))) (.fork 6230 (.fork 6228 (.fork 6227 (.one 6227 Outputs.chunk06227) (.one 6228
    Outputs.chunk06228)) (.fork 6229 (.one 6229 Outputs.chunk06229) (.one 6230 Outputs.chunk06230))) (.fork 6232
    (.fork 6231 (.one 6231 Outputs.chunk06231) (.one 6232 Outputs.chunk06232)) (.fork 6233 (.one 6233
    Outputs.chunk06233) (.one 6234 Outputs.chunk06234)))))))))
  cstart := ChunkTree.get (.fork 52 (.fork 42 (.one 42 CopyStarts.chunk00042) (.one 52 CopyStarts.chunk00052))
    (.fork 53 (.one 53 CopyStarts.chunk00053) (.one 54 CopyStarts.chunk00054)))
  copy := ChunkTree.get (.fork 408 (.fork 406 (.fork 405 (.one 405 Copies.chunk00405) (.one 406 Copies.chunk00406))
    (.fork 407 (.one 407 Copies.chunk00407) (.one 408 Copies.chunk00408))) (.fork 512 (.fork 497 (.one 497
    Copies.chunk00497) (.one 512 Copies.chunk00512)) (.fork 513 (.one 513 Copies.chunk00513) (.one 514
    Copies.chunk00514))))
  label := ChunkTree.get (.one 13 Labels.chunk00013)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 110592 to 110599. -/
theorem rows000 : run test 110592 8 = true := by decide +kernel
/-- Rows 110600 to 110607. -/
theorem rows001 : run test 110600 8 = true := by decide +kernel
/-- Rows 110608 to 110615. -/
theorem rows002 : run test 110608 8 = true := by decide +kernel
/-- Rows 110616 to 110623. -/
theorem rows003 : run test 110616 8 = true := by decide +kernel
/-- Rows 110624 to 110631. -/
theorem rows004 : run test 110624 8 = true := by decide +kernel
/-- Rows 110632 to 110639. -/
theorem rows005 : run test 110632 8 = true := by decide +kernel
/-- Rows 110640 to 110647. -/
theorem rows006 : run test 110640 8 = true := by decide +kernel
/-- Rows 110648 to 110655. -/
theorem rows007 : run test 110648 8 = true := by decide +kernel
/-- Rows 110656 to 110663. -/
theorem rows008 : run test 110656 8 = true := by decide +kernel
/-- Rows 110664 to 110671. -/
theorem rows009 : run test 110664 8 = true := by decide +kernel
/-- Rows 110672 to 110679. -/
theorem rows010 : run test 110672 8 = true := by decide +kernel
/-- Rows 110680 to 110687. -/
theorem rows011 : run test 110680 8 = true := by decide +kernel
/-- Rows 110688 to 110695. -/
theorem rows012 : run test 110688 8 = true := by decide +kernel
/-- Rows 110696 to 110703. -/
theorem rows013 : run test 110696 8 = true := by decide +kernel
/-- Rows 110704 to 110711. -/
theorem rows014 : run test 110704 8 = true := by decide +kernel
/-- Rows 110712 to 110719. -/
theorem rows015 : run test 110712 8 = true := by decide +kernel
/-- Rows 110720 to 110727. -/
theorem rows016 : run test 110720 8 = true := by decide +kernel
/-- Rows 110728 to 110735. -/
theorem rows017 : run test 110728 8 = true := by decide +kernel
/-- Rows 110736 to 110743. -/
theorem rows018 : run test 110736 8 = true := by decide +kernel
/-- Rows 110744 to 110751. -/
theorem rows019 : run test 110744 8 = true := by decide +kernel
/-- Rows 110752 to 110759. -/
theorem rows020 : run test 110752 8 = true := by decide +kernel
/-- Rows 110760 to 110767. -/
theorem rows021 : run test 110760 8 = true := by decide +kernel
/-- Rows 110768 to 110775. -/
theorem rows022 : run test 110768 8 = true := by decide +kernel
/-- Rows 110776 to 110783. -/
theorem rows023 : run test 110776 8 = true := by decide +kernel
/-- Rows 110784 to 110791. -/
theorem rows024 : run test 110784 8 = true := by decide +kernel
/-- Rows 110792 to 110799. -/
theorem rows025 : run test 110792 8 = true := by decide +kernel
/-- Rows 110800 to 110807. -/
theorem rows026 : run test 110800 8 = true := by decide +kernel
/-- Rows 110808 to 110815. -/
theorem rows027 : run test 110808 8 = true := by decide +kernel
/-- Rows 110816 to 110823. -/
theorem rows028 : run test 110816 8 = true := by decide +kernel
/-- Rows 110824 to 110831. -/
theorem rows029 : run test 110824 8 = true := by decide +kernel
/-- Rows 110832 to 110839. -/
theorem rows030 : run test 110832 8 = true := by decide +kernel
/-- Rows 110840 to 110847. -/
theorem rows031 : run test 110840 8 = true := by decide +kernel
/-- Rows 110848 to 110855. -/
theorem rows032 : run test 110848 8 = true := by decide +kernel
/-- Rows 110856 to 110863. -/
theorem rows033 : run test 110856 8 = true := by decide +kernel
/-- Rows 110864 to 110871. -/
theorem rows034 : run test 110864 8 = true := by decide +kernel
/-- Rows 110872 to 110879. -/
theorem rows035 : run test 110872 8 = true := by decide +kernel
/-- Rows 110880 to 110887. -/
theorem rows036 : run test 110880 8 = true := by decide +kernel
/-- Rows 110888 to 110895. -/
theorem rows037 : run test 110888 8 = true := by decide +kernel
/-- Rows 110896 to 110903. -/
theorem rows038 : run test 110896 8 = true := by decide +kernel
/-- Rows 110904 to 110911. -/
theorem rows039 : run test 110904 8 = true := by decide +kernel
/-- Rows 110912 to 110919. -/
theorem rows040 : run test 110912 8 = true := by decide +kernel
/-- Rows 110920 to 110927. -/
theorem rows041 : run test 110920 8 = true := by decide +kernel
/-- Rows 110928 to 110935. -/
theorem rows042 : run test 110928 8 = true := by decide +kernel
/-- Rows 110936 to 110943. -/
theorem rows043 : run test 110936 8 = true := by decide +kernel
/-- Rows 110944 to 110951. -/
theorem rows044 : run test 110944 8 = true := by decide +kernel
/-- Rows 110952 to 110959. -/
theorem rows045 : run test 110952 8 = true := by decide +kernel
/-- Rows 110960 to 110967. -/
theorem rows046 : run test 110960 8 = true := by decide +kernel
/-- Rows 110968 to 110975. -/
theorem rows047 : run test 110968 8 = true := by decide +kernel
/-- Rows 110976 to 110983. -/
theorem rows048 : run test 110976 8 = true := by decide +kernel
/-- Rows 110984 to 110991. -/
theorem rows049 : run test 110984 8 = true := by decide +kernel
/-- Rows 110992 to 110999. -/
theorem rows050 : run test 110992 8 = true := by decide +kernel
/-- Rows 111000 to 111007. -/
theorem rows051 : run test 111000 8 = true := by decide +kernel
/-- Rows 111008 to 111015. -/
theorem rows052 : run test 111008 8 = true := by decide +kernel
/-- Rows 111016 to 111023. -/
theorem rows053 : run test 111016 8 = true := by decide +kernel
/-- Rows 111024 to 111031. -/
theorem rows054 : run test 111024 8 = true := by decide +kernel
/-- Rows 111032 to 111039. -/
theorem rows055 : run test 111032 8 = true := by decide +kernel
/-- Rows 111040 to 111047. -/
theorem rows056 : run test 111040 8 = true := by decide +kernel
/-- Rows 111048 to 111055. -/
theorem rows057 : run test 111048 8 = true := by decide +kernel
/-- Rows 111056 to 111063. -/
theorem rows058 : run test 111056 8 = true := by decide +kernel
/-- Rows 111064 to 111071. -/
theorem rows059 : run test 111064 8 = true := by decide +kernel
/-- Rows 111072 to 111079. -/
theorem rows060 : run test 111072 8 = true := by decide +kernel
/-- Rows 111080 to 111087. -/
theorem rows061 : run test 111080 8 = true := by decide +kernel
/-- Rows 111088 to 111095. -/
theorem rows062 : run test 111088 8 = true := by decide +kernel
/-- Rows 111096 to 111103. -/
theorem rows063 : run test 111096 8 = true := by decide +kernel
/-- Rows 111104 to 111111. -/
theorem rows064 : run test 111104 8 = true := by decide +kernel
/-- Rows 111112 to 111119. -/
theorem rows065 : run test 111112 8 = true := by decide +kernel
/-- Rows 111120 to 111127. -/
theorem rows066 : run test 111120 8 = true := by decide +kernel
/-- Rows 111128 to 111135. -/
theorem rows067 : run test 111128 8 = true := by decide +kernel
/-- Rows 111136 to 111143. -/
theorem rows068 : run test 111136 8 = true := by decide +kernel
/-- Rows 111144 to 111151. -/
theorem rows069 : run test 111144 8 = true := by decide +kernel
/-- Rows 111152 to 111159. -/
theorem rows070 : run test 111152 8 = true := by decide +kernel
/-- Rows 111160 to 111167. -/
theorem rows071 : run test 111160 8 = true := by decide +kernel
/-- Rows 111168 to 111175. -/
theorem rows072 : run test 111168 8 = true := by decide +kernel
/-- Rows 111176 to 111183. -/
theorem rows073 : run test 111176 8 = true := by decide +kernel
/-- Rows 111184 to 111191. -/
theorem rows074 : run test 111184 8 = true := by decide +kernel
/-- Rows 111192 to 111199. -/
theorem rows075 : run test 111192 8 = true := by decide +kernel
/-- Rows 111200 to 111207. -/
theorem rows076 : run test 111200 8 = true := by decide +kernel
/-- Rows 111208 to 111215. -/
theorem rows077 : run test 111208 8 = true := by decide +kernel
/-- Rows 111216 to 111223. -/
theorem rows078 : run test 111216 8 = true := by decide +kernel
/-- Rows 111224 to 111231. -/
theorem rows079 : run test 111224 8 = true := by decide +kernel
/-- Rows 111232 to 111239. -/
theorem rows080 : run test 111232 8 = true := by decide +kernel
/-- Rows 111240 to 111247. -/
theorem rows081 : run test 111240 8 = true := by decide +kernel
/-- Rows 111248 to 111255. -/
theorem rows082 : run test 111248 8 = true := by decide +kernel
/-- Rows 111256 to 111263. -/
theorem rows083 : run test 111256 8 = true := by decide +kernel
/-- Rows 111264 to 111271. -/
theorem rows084 : run test 111264 8 = true := by decide +kernel
/-- Rows 111272 to 111279. -/
theorem rows085 : run test 111272 8 = true := by decide +kernel
/-- Rows 111280 to 111287. -/
theorem rows086 : run test 111280 8 = true := by decide +kernel
/-- Rows 111288 to 111295. -/
theorem rows087 : run test 111288 8 = true := by decide +kernel
/-- Rows 111296 to 111303. -/
theorem rows088 : run test 111296 8 = true := by decide +kernel
/-- Rows 111304 to 111311. -/
theorem rows089 : run test 111304 8 = true := by decide +kernel
/-- Rows 111312 to 111319. -/
theorem rows090 : run test 111312 8 = true := by decide +kernel
/-- Rows 111320 to 111327. -/
theorem rows091 : run test 111320 8 = true := by decide +kernel
/-- Rows 111328 to 111335. -/
theorem rows092 : run test 111328 8 = true := by decide +kernel
/-- Rows 111336 to 111343. -/
theorem rows093 : run test 111336 8 = true := by decide +kernel
/-- Rows 111344 to 111351. -/
theorem rows094 : run test 111344 8 = true := by decide +kernel
/-- Rows 111352 to 111359. -/
theorem rows095 : run test 111352 8 = true := by decide +kernel
/-- Rows 111360 to 111367. -/
theorem rows096 : run test 111360 8 = true := by decide +kernel
/-- Rows 111368 to 111375. -/
theorem rows097 : run test 111368 8 = true := by decide +kernel
/-- Rows 111376 to 111383. -/
theorem rows098 : run test 111376 8 = true := by decide +kernel
/-- Rows 111384 to 111391. -/
theorem rows099 : run test 111384 8 = true := by decide +kernel
/-- Rows 111392 to 111399. -/
theorem rows100 : run test 111392 8 = true := by decide +kernel
/-- Rows 111400 to 111407. -/
theorem rows101 : run test 111400 8 = true := by decide +kernel
/-- Rows 111408 to 111415. -/
theorem rows102 : run test 111408 8 = true := by decide +kernel
/-- Rows 111416 to 111423. -/
theorem rows103 : run test 111416 8 = true := by decide +kernel
/-- Rows 111424 to 111431. -/
theorem rows104 : run test 111424 8 = true := by decide +kernel
/-- Rows 111432 to 111439. -/
theorem rows105 : run test 111432 8 = true := by decide +kernel
/-- Rows 111440 to 111447. -/
theorem rows106 : run test 111440 8 = true := by decide +kernel
/-- Rows 111448 to 111455. -/
theorem rows107 : run test 111448 8 = true := by decide +kernel
/-- Rows 111456 to 111463. -/
theorem rows108 : run test 111456 8 = true := by decide +kernel
/-- Rows 111464 to 111471. -/
theorem rows109 : run test 111464 8 = true := by decide +kernel
/-- Rows 111472 to 111479. -/
theorem rows110 : run test 111472 8 = true := by decide +kernel
/-- Rows 111480 to 111487. -/
theorem rows111 : run test 111480 8 = true := by decide +kernel
/-- Rows 111488 to 111495. -/
theorem rows112 : run test 111488 8 = true := by decide +kernel
/-- Rows 111496 to 111503. -/
theorem rows113 : run test 111496 8 = true := by decide +kernel
/-- Rows 111504 to 111511. -/
theorem rows114 : run test 111504 8 = true := by decide +kernel
/-- Rows 111512 to 111519. -/
theorem rows115 : run test 111512 8 = true := by decide +kernel
/-- Rows 111520 to 111527. -/
theorem rows116 : run test 111520 8 = true := by decide +kernel
/-- Rows 111528 to 111535. -/
theorem rows117 : run test 111528 8 = true := by decide +kernel
/-- Rows 111536 to 111543. -/
theorem rows118 : run test 111536 8 = true := by decide +kernel
/-- Rows 111544 to 111551. -/
theorem rows119 : run test 111544 8 = true := by decide +kernel
/-- Rows 111552 to 111559. -/
theorem rows120 : run test 111552 8 = true := by decide +kernel
/-- Rows 111560 to 111567. -/
theorem rows121 : run test 111560 8 = true := by decide +kernel
/-- Rows 111568 to 111575. -/
theorem rows122 : run test 111568 8 = true := by decide +kernel
/-- Rows 111576 to 111583. -/
theorem rows123 : run test 111576 8 = true := by decide +kernel
/-- Rows 111584 to 111591. -/
theorem rows124 : run test 111584 8 = true := by decide +kernel
/-- Rows 111592 to 111599. -/
theorem rows125 : run test 111592 8 = true := by decide +kernel
/-- Rows 111600 to 111607. -/
theorem rows126 : run test 111600 8 = true := by decide +kernel
/-- Rows 111608 to 111615. -/
theorem rows127 : run test 111608 8 = true := by decide +kernel

/-- Rows 110592 to 110719 pass. -/
theorem upto0016 : Upto test 110592 128 :=
  Upto.nil (p := test) (a := 110592) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 110592 to 110847 pass. -/
theorem upto0032 : Upto test 110592 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 110592 to 110975 pass. -/
theorem upto0048 : Upto test 110592 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 110592 to 111103 pass. -/
theorem upto0064 : Upto test 110592 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 110592 to 111231 pass. -/
theorem upto0080 : Upto test 110592 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 110592 to 111359 pass. -/
theorem upto0096 : Upto test 110592 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 110592 to 111487 pass. -/
theorem upto0112 : Upto test 110592 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 110592 to 111615 pass. -/
theorem rows : Upto test 110592 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part108
