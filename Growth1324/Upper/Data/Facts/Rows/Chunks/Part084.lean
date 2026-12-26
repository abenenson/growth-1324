import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part041
import Growth1324.Upper.Data.Rows.Outputs.Part042
import Growth1324.Upper.Data.Rows.Outputs.Part047
import Growth1324.Upper.Data.Rows.Outputs.Part051
import Growth1324.Upper.Data.Rows.Outputs.Part052
import Growth1324.Upper.Data.Rows.Outputs.Part053
import Growth1324.Upper.Data.Rows.Outputs.Part054

/-! Rows 86016 to 87039 of the row test, window 84 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part084` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part084
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[299,317,318,332,333,335,336,337,338,339],[84],[37,39,41,42],[3256,
    3257,3258,3259,3260,3261,3262,3263,3264,3267,3268,3269,3270,3271,3272,3273,3274,3275,3279,3702,3703,3704,3705,
    3706,3707,3708,3709,3710,3712,3713,3714,3715,3716,3717,3718,3719,3720,3723,3724,4054,4055,4056,4059,4060,4064,
    4065,4066,4070,4074,4153,4154,4155,4156,4157,4158,4159,4160,4161,4162,4163,4164,4165,4166,4167,4168,4169,4170,
    4171,4172,4173,4174,4175,4176,4177,4178,4179,4180,4181,4182,4183,4184,4185,4186,4187,4188,4189,4190,4191,4192,
    4193,4194,4195,4196,4197,4198,4199,4200,4201,4202,4203,4204,4205,4206,4207,4208,4209,4210,4211,4212,4213,4214,
    4215,4216,4217,4218,4219,4220,4221,4222,4223,4224,4225,4226,4227,4228,4229,4230,4231,4232,4233,4234,4235,4236,
    4237,4238,4239,4240,4241,4242,4243,4244,4245,4246,4247,4248,4249,4250,4251,4252,4253,4254,4255,4256,4257,4258,
    4259,4260,4261,4262,4263,4264,4265,4266,4267,4268,4269,4270,4271,4272,4273,4274,4275,4276,4277,4278,4279],[37,39,
    41,42],[294,295,296,297,299,300,301,302,303,304,360,361,362,363,364,365,394,396,397,405,408],[6],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 333 (.fork 318 (.fork 317 (.fork 299 (.one 299 Edges.chunk00299) (.one 317
    Edges.chunk00317)) (.one 318 Edges.chunk00318)) (.fork 332 (.one 332 Edges.chunk00332) (.one 333
    Edges.chunk00333))) (.fork 337 (.fork 336 (.fork 335 (.one 335 Edges.chunk00335) (.one 336 Edges.chunk00336))
    (.one 337 Edges.chunk00337)) (.fork 338 (.one 338 Edges.chunk00338) (.one 339 Edges.chunk00339))))
  gauge := ChunkTree.get (.one 84 Gauges.chunk00084)
  start := ChunkTree.get (.fork 39 (.fork 37 (.one 37 OutputStarts.chunk00037) (.one 39 OutputStarts.chunk00039))
    (.fork 41 (.one 41 OutputStarts.chunk00041) (.one 42 OutputStarts.chunk00042)))
  out := ChunkTree.get (.fork 4191 (.fork 4060 (.fork 3704 (.fork 3268 (.fork 3261 (.fork 3258 (.fork 3257
    (.fork 3256 (.one 3256 Outputs.chunk03256) (.one 3257 Outputs.chunk03257)) (.one 3258 Outputs.chunk03258))
    (.fork 3260 (.fork 3259 (.one 3259 Outputs.chunk03259) (.one 3260 Outputs.chunk03260)) (.one 3261
    Outputs.chunk03261))) (.fork 3264 (.fork 3263 (.fork 3262 (.one 3262 Outputs.chunk03262) (.one 3263
    Outputs.chunk03263)) (.one 3264 Outputs.chunk03264)) (.fork 3267 (.one 3267 Outputs.chunk03267) (.one 3268
    Outputs.chunk03268)))) (.fork 3274 (.fork 3271 (.fork 3270 (.fork 3269 (.one 3269 Outputs.chunk03269) (.one 3270
    Outputs.chunk03270)) (.one 3271 Outputs.chunk03271)) (.fork 3273 (.fork 3272 (.one 3272 Outputs.chunk03272)
    (.one 3273 Outputs.chunk03273)) (.one 3274 Outputs.chunk03274))) (.fork 3702 (.fork 3279 (.fork 3275 (.one 3275
    Outputs.chunk03275) (.one 3279 Outputs.chunk03279)) (.one 3702 Outputs.chunk03702)) (.fork 3703 (.one 3703
    Outputs.chunk03703) (.one 3704 Outputs.chunk03704))))) (.fork 3716 (.fork 3710 (.fork 3707 (.fork 3706
    (.fork 3705 (.one 3705 Outputs.chunk03705) (.one 3706 Outputs.chunk03706)) (.one 3707 Outputs.chunk03707))
    (.fork 3709 (.fork 3708 (.one 3708 Outputs.chunk03708) (.one 3709 Outputs.chunk03709)) (.one 3710
    Outputs.chunk03710))) (.fork 3714 (.fork 3713 (.fork 3712 (.one 3712 Outputs.chunk03712) (.one 3713
    Outputs.chunk03713)) (.one 3714 Outputs.chunk03714)) (.fork 3715 (.one 3715 Outputs.chunk03715) (.one 3716
    Outputs.chunk03716)))) (.fork 3724 (.fork 3719 (.fork 3718 (.fork 3717 (.one 3717 Outputs.chunk03717) (.one 3718
    Outputs.chunk03718)) (.one 3719 Outputs.chunk03719)) (.fork 3723 (.fork 3720 (.one 3720 Outputs.chunk03720)
    (.one 3723 Outputs.chunk03723)) (.one 3724 Outputs.chunk03724))) (.fork 4056 (.fork 4055 (.fork 4054 (.one 4054
    Outputs.chunk04054) (.one 4055 Outputs.chunk04055)) (.one 4056 Outputs.chunk04056)) (.fork 4059 (.one 4059
    Outputs.chunk04059) (.one 4060 Outputs.chunk04060)))))) (.fork 4169 (.fork 4158 (.fork 4153 (.fork 4066
    (.fork 4065 (.fork 4064 (.one 4064 Outputs.chunk04064) (.one 4065 Outputs.chunk04065)) (.one 4066
    Outputs.chunk04066)) (.fork 4074 (.fork 4070 (.one 4070 Outputs.chunk04070) (.one 4074 Outputs.chunk04074))
    (.one 4153 Outputs.chunk04153))) (.fork 4156 (.fork 4155 (.fork 4154 (.one 4154 Outputs.chunk04154) (.one 4155
    Outputs.chunk04155)) (.one 4156 Outputs.chunk04156)) (.fork 4157 (.one 4157 Outputs.chunk04157) (.one 4158
    Outputs.chunk04158)))) (.fork 4164 (.fork 4161 (.fork 4160 (.fork 4159 (.one 4159 Outputs.chunk04159) (.one 4160
    Outputs.chunk04160)) (.one 4161 Outputs.chunk04161)) (.fork 4163 (.fork 4162 (.one 4162 Outputs.chunk04162)
    (.one 4163 Outputs.chunk04163)) (.one 4164 Outputs.chunk04164))) (.fork 4167 (.fork 4166 (.fork 4165 (.one 4165
    Outputs.chunk04165) (.one 4166 Outputs.chunk04166)) (.one 4167 Outputs.chunk04167)) (.fork 4168 (.one 4168
    Outputs.chunk04168) (.one 4169 Outputs.chunk04169))))) (.fork 4180 (.fork 4175 (.fork 4172 (.fork 4171
    (.fork 4170 (.one 4170 Outputs.chunk04170) (.one 4171 Outputs.chunk04171)) (.one 4172 Outputs.chunk04172))
    (.fork 4174 (.fork 4173 (.one 4173 Outputs.chunk04173) (.one 4174 Outputs.chunk04174)) (.one 4175
    Outputs.chunk04175))) (.fork 4178 (.fork 4177 (.fork 4176 (.one 4176 Outputs.chunk04176) (.one 4177
    Outputs.chunk04177)) (.one 4178 Outputs.chunk04178)) (.fork 4179 (.one 4179 Outputs.chunk04179) (.one 4180
    Outputs.chunk04180)))) (.fork 4186 (.fork 4183 (.fork 4182 (.fork 4181 (.one 4181 Outputs.chunk04181) (.one 4182
    Outputs.chunk04182)) (.one 4183 Outputs.chunk04183)) (.fork 4185 (.fork 4184 (.one 4184 Outputs.chunk04184)
    (.one 4185 Outputs.chunk04185)) (.one 4186 Outputs.chunk04186))) (.fork 4189 (.fork 4188 (.fork 4187 (.one 4187
    Outputs.chunk04187) (.one 4188 Outputs.chunk04188)) (.one 4189 Outputs.chunk04189)) (.fork 4190 (.one 4190
    Outputs.chunk04190) (.one 4191 Outputs.chunk04191))))))) (.fork 4235 (.fork 4213 (.fork 4202 (.fork 4197
    (.fork 4194 (.fork 4193 (.fork 4192 (.one 4192 Outputs.chunk04192) (.one 4193 Outputs.chunk04193)) (.one 4194
    Outputs.chunk04194)) (.fork 4196 (.fork 4195 (.one 4195 Outputs.chunk04195) (.one 4196 Outputs.chunk04196))
    (.one 4197 Outputs.chunk04197))) (.fork 4200 (.fork 4199 (.fork 4198 (.one 4198 Outputs.chunk04198) (.one 4199
    Outputs.chunk04199)) (.one 4200 Outputs.chunk04200)) (.fork 4201 (.one 4201 Outputs.chunk04201) (.one 4202
    Outputs.chunk04202)))) (.fork 4208 (.fork 4205 (.fork 4204 (.fork 4203 (.one 4203 Outputs.chunk04203) (.one 4204
    Outputs.chunk04204)) (.one 4205 Outputs.chunk04205)) (.fork 4207 (.fork 4206 (.one 4206 Outputs.chunk04206)
    (.one 4207 Outputs.chunk04207)) (.one 4208 Outputs.chunk04208))) (.fork 4211 (.fork 4210 (.fork 4209 (.one 4209
    Outputs.chunk04209) (.one 4210 Outputs.chunk04210)) (.one 4211 Outputs.chunk04211)) (.fork 4212 (.one 4212
    Outputs.chunk04212) (.one 4213 Outputs.chunk04213))))) (.fork 4224 (.fork 4219 (.fork 4216 (.fork 4215
    (.fork 4214 (.one 4214 Outputs.chunk04214) (.one 4215 Outputs.chunk04215)) (.one 4216 Outputs.chunk04216))
    (.fork 4218 (.fork 4217 (.one 4217 Outputs.chunk04217) (.one 4218 Outputs.chunk04218)) (.one 4219
    Outputs.chunk04219))) (.fork 4222 (.fork 4221 (.fork 4220 (.one 4220 Outputs.chunk04220) (.one 4221
    Outputs.chunk04221)) (.one 4222 Outputs.chunk04222)) (.fork 4223 (.one 4223 Outputs.chunk04223) (.one 4224
    Outputs.chunk04224)))) (.fork 4230 (.fork 4227 (.fork 4226 (.fork 4225 (.one 4225 Outputs.chunk04225) (.one 4226
    Outputs.chunk04226)) (.one 4227 Outputs.chunk04227)) (.fork 4229 (.fork 4228 (.one 4228 Outputs.chunk04228)
    (.one 4229 Outputs.chunk04229)) (.one 4230 Outputs.chunk04230))) (.fork 4233 (.fork 4232 (.fork 4231 (.one 4231
    Outputs.chunk04231) (.one 4232 Outputs.chunk04232)) (.one 4233 Outputs.chunk04233)) (.fork 4234 (.one 4234
    Outputs.chunk04234) (.one 4235 Outputs.chunk04235)))))) (.fork 4257 (.fork 4246 (.fork 4241 (.fork 4238
    (.fork 4237 (.fork 4236 (.one 4236 Outputs.chunk04236) (.one 4237 Outputs.chunk04237)) (.one 4238
    Outputs.chunk04238)) (.fork 4240 (.fork 4239 (.one 4239 Outputs.chunk04239) (.one 4240 Outputs.chunk04240))
    (.one 4241 Outputs.chunk04241))) (.fork 4244 (.fork 4243 (.fork 4242 (.one 4242 Outputs.chunk04242) (.one 4243
    Outputs.chunk04243)) (.one 4244 Outputs.chunk04244)) (.fork 4245 (.one 4245 Outputs.chunk04245) (.one 4246
    Outputs.chunk04246)))) (.fork 4252 (.fork 4249 (.fork 4248 (.fork 4247 (.one 4247 Outputs.chunk04247) (.one 4248
    Outputs.chunk04248)) (.one 4249 Outputs.chunk04249)) (.fork 4251 (.fork 4250 (.one 4250 Outputs.chunk04250)
    (.one 4251 Outputs.chunk04251)) (.one 4252 Outputs.chunk04252))) (.fork 4255 (.fork 4254 (.fork 4253 (.one 4253
    Outputs.chunk04253) (.one 4254 Outputs.chunk04254)) (.one 4255 Outputs.chunk04255)) (.fork 4256 (.one 4256
    Outputs.chunk04256) (.one 4257 Outputs.chunk04257))))) (.fork 4268 (.fork 4263 (.fork 4260 (.fork 4259
    (.fork 4258 (.one 4258 Outputs.chunk04258) (.one 4259 Outputs.chunk04259)) (.one 4260 Outputs.chunk04260))
    (.fork 4262 (.fork 4261 (.one 4261 Outputs.chunk04261) (.one 4262 Outputs.chunk04262)) (.one 4263
    Outputs.chunk04263))) (.fork 4266 (.fork 4265 (.fork 4264 (.one 4264 Outputs.chunk04264) (.one 4265
    Outputs.chunk04265)) (.one 4266 Outputs.chunk04266)) (.fork 4267 (.one 4267 Outputs.chunk04267) (.one 4268
    Outputs.chunk04268)))) (.fork 4274 (.fork 4271 (.fork 4270 (.fork 4269 (.one 4269 Outputs.chunk04269) (.one 4270
    Outputs.chunk04270)) (.one 4271 Outputs.chunk04271)) (.fork 4273 (.fork 4272 (.one 4272 Outputs.chunk04272)
    (.one 4273 Outputs.chunk04273)) (.one 4274 Outputs.chunk04274))) (.fork 4277 (.fork 4276 (.fork 4275 (.one 4275
    Outputs.chunk04275) (.one 4276 Outputs.chunk04276)) (.one 4277 Outputs.chunk04277)) (.fork 4278 (.one 4278
    Outputs.chunk04278) (.one 4279 Outputs.chunk04279))))))))
  cstart := ChunkTree.get (.fork 39 (.fork 37 (.one 37 CopyStarts.chunk00037) (.one 39 CopyStarts.chunk00039))
    (.fork 41 (.one 41 CopyStarts.chunk00041) (.one 42 CopyStarts.chunk00042)))
  copy := ChunkTree.get (.fork 360 (.fork 300 (.fork 296 (.fork 295 (.fork 294 (.one 294 Copies.chunk00294) (.one 295
    Copies.chunk00295)) (.one 296 Copies.chunk00296)) (.fork 299 (.fork 297 (.one 297 Copies.chunk00297) (.one 299
    Copies.chunk00299)) (.one 300 Copies.chunk00300))) (.fork 303 (.fork 302 (.fork 301 (.one 301 Copies.chunk00301)
    (.one 302 Copies.chunk00302)) (.one 303 Copies.chunk00303)) (.fork 304 (.one 304 Copies.chunk00304) (.one 360
    Copies.chunk00360)))) (.fork 365 (.fork 363 (.fork 362 (.fork 361 (.one 361 Copies.chunk00361) (.one 362
    Copies.chunk00362)) (.one 363 Copies.chunk00363)) (.fork 364 (.one 364 Copies.chunk00364) (.one 365
    Copies.chunk00365))) (.fork 397 (.fork 396 (.fork 394 (.one 394 Copies.chunk00394) (.one 396 Copies.chunk00396))
    (.one 397 Copies.chunk00397)) (.fork 405 (.one 405 Copies.chunk00405) (.one 408 Copies.chunk00408)))))
  label := ChunkTree.get (.one 6 Labels.chunk00006)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 86016 to 86023. -/
theorem rows000 : run test 86016 8 = true := by decide +kernel
/-- Rows 86024 to 86031. -/
theorem rows001 : run test 86024 8 = true := by decide +kernel
/-- Rows 86032 to 86039. -/
theorem rows002 : run test 86032 8 = true := by decide +kernel
/-- Rows 86040 to 86047. -/
theorem rows003 : run test 86040 8 = true := by decide +kernel
/-- Rows 86048 to 86055. -/
theorem rows004 : run test 86048 8 = true := by decide +kernel
/-- Rows 86056 to 86063. -/
theorem rows005 : run test 86056 8 = true := by decide +kernel
/-- Rows 86064 to 86071. -/
theorem rows006 : run test 86064 8 = true := by decide +kernel
/-- Rows 86072 to 86079. -/
theorem rows007 : run test 86072 8 = true := by decide +kernel
/-- Rows 86080 to 86087. -/
theorem rows008 : run test 86080 8 = true := by decide +kernel
/-- Rows 86088 to 86095. -/
theorem rows009 : run test 86088 8 = true := by decide +kernel
/-- Rows 86096 to 86103. -/
theorem rows010 : run test 86096 8 = true := by decide +kernel
/-- Rows 86104 to 86111. -/
theorem rows011 : run test 86104 8 = true := by decide +kernel
/-- Rows 86112 to 86119. -/
theorem rows012 : run test 86112 8 = true := by decide +kernel
/-- Rows 86120 to 86127. -/
theorem rows013 : run test 86120 8 = true := by decide +kernel
/-- Rows 86128 to 86135. -/
theorem rows014 : run test 86128 8 = true := by decide +kernel
/-- Rows 86136 to 86143. -/
theorem rows015 : run test 86136 8 = true := by decide +kernel
/-- Rows 86144 to 86151. -/
theorem rows016 : run test 86144 8 = true := by decide +kernel
/-- Rows 86152 to 86159. -/
theorem rows017 : run test 86152 8 = true := by decide +kernel
/-- Rows 86160 to 86167. -/
theorem rows018 : run test 86160 8 = true := by decide +kernel
/-- Rows 86168 to 86175. -/
theorem rows019 : run test 86168 8 = true := by decide +kernel
/-- Rows 86176 to 86183. -/
theorem rows020 : run test 86176 8 = true := by decide +kernel
/-- Rows 86184 to 86191. -/
theorem rows021 : run test 86184 8 = true := by decide +kernel
/-- Rows 86192 to 86199. -/
theorem rows022 : run test 86192 8 = true := by decide +kernel
/-- Rows 86200 to 86207. -/
theorem rows023 : run test 86200 8 = true := by decide +kernel
/-- Rows 86208 to 86215. -/
theorem rows024 : run test 86208 8 = true := by decide +kernel
/-- Rows 86216 to 86223. -/
theorem rows025 : run test 86216 8 = true := by decide +kernel
/-- Rows 86224 to 86231. -/
theorem rows026 : run test 86224 8 = true := by decide +kernel
/-- Rows 86232 to 86239. -/
theorem rows027 : run test 86232 8 = true := by decide +kernel
/-- Rows 86240 to 86247. -/
theorem rows028 : run test 86240 8 = true := by decide +kernel
/-- Rows 86248 to 86255. -/
theorem rows029 : run test 86248 8 = true := by decide +kernel
/-- Rows 86256 to 86263. -/
theorem rows030 : run test 86256 8 = true := by decide +kernel
/-- Rows 86264 to 86271. -/
theorem rows031 : run test 86264 8 = true := by decide +kernel
/-- Rows 86272 to 86279. -/
theorem rows032 : run test 86272 8 = true := by decide +kernel
/-- Rows 86280 to 86287. -/
theorem rows033 : run test 86280 8 = true := by decide +kernel
/-- Rows 86288 to 86295. -/
theorem rows034 : run test 86288 8 = true := by decide +kernel
/-- Rows 86296 to 86303. -/
theorem rows035 : run test 86296 8 = true := by decide +kernel
/-- Rows 86304 to 86311. -/
theorem rows036 : run test 86304 8 = true := by decide +kernel
/-- Rows 86312 to 86319. -/
theorem rows037 : run test 86312 8 = true := by decide +kernel
/-- Rows 86320 to 86327. -/
theorem rows038 : run test 86320 8 = true := by decide +kernel
/-- Rows 86328 to 86335. -/
theorem rows039 : run test 86328 8 = true := by decide +kernel
/-- Rows 86336 to 86343. -/
theorem rows040 : run test 86336 8 = true := by decide +kernel
/-- Rows 86344 to 86351. -/
theorem rows041 : run test 86344 8 = true := by decide +kernel
/-- Rows 86352 to 86359. -/
theorem rows042 : run test 86352 8 = true := by decide +kernel
/-- Rows 86360 to 86367. -/
theorem rows043 : run test 86360 8 = true := by decide +kernel
/-- Rows 86368 to 86375. -/
theorem rows044 : run test 86368 8 = true := by decide +kernel
/-- Rows 86376 to 86383. -/
theorem rows045 : run test 86376 8 = true := by decide +kernel
/-- Rows 86384 to 86391. -/
theorem rows046 : run test 86384 8 = true := by decide +kernel
/-- Rows 86392 to 86399. -/
theorem rows047 : run test 86392 8 = true := by decide +kernel
/-- Rows 86400 to 86407. -/
theorem rows048 : run test 86400 8 = true := by decide +kernel
/-- Rows 86408 to 86415. -/
theorem rows049 : run test 86408 8 = true := by decide +kernel
/-- Rows 86416 to 86423. -/
theorem rows050 : run test 86416 8 = true := by decide +kernel
/-- Rows 86424 to 86431. -/
theorem rows051 : run test 86424 8 = true := by decide +kernel
/-- Rows 86432 to 86439. -/
theorem rows052 : run test 86432 8 = true := by decide +kernel
/-- Rows 86440 to 86447. -/
theorem rows053 : run test 86440 8 = true := by decide +kernel
/-- Rows 86448 to 86455. -/
theorem rows054 : run test 86448 8 = true := by decide +kernel
/-- Rows 86456 to 86463. -/
theorem rows055 : run test 86456 8 = true := by decide +kernel
/-- Rows 86464 to 86471. -/
theorem rows056 : run test 86464 8 = true := by decide +kernel
/-- Rows 86472 to 86479. -/
theorem rows057 : run test 86472 8 = true := by decide +kernel
/-- Rows 86480 to 86487. -/
theorem rows058 : run test 86480 8 = true := by decide +kernel
/-- Rows 86488 to 86495. -/
theorem rows059 : run test 86488 8 = true := by decide +kernel
/-- Rows 86496 to 86503. -/
theorem rows060 : run test 86496 8 = true := by decide +kernel
/-- Rows 86504 to 86511. -/
theorem rows061 : run test 86504 8 = true := by decide +kernel
/-- Rows 86512 to 86519. -/
theorem rows062 : run test 86512 8 = true := by decide +kernel
/-- Rows 86520 to 86527. -/
theorem rows063 : run test 86520 8 = true := by decide +kernel
/-- Rows 86528 to 86535. -/
theorem rows064 : run test 86528 8 = true := by decide +kernel
/-- Rows 86536 to 86543. -/
theorem rows065 : run test 86536 8 = true := by decide +kernel
/-- Rows 86544 to 86551. -/
theorem rows066 : run test 86544 8 = true := by decide +kernel
/-- Rows 86552 to 86559. -/
theorem rows067 : run test 86552 8 = true := by decide +kernel
/-- Rows 86560 to 86567. -/
theorem rows068 : run test 86560 8 = true := by decide +kernel
/-- Rows 86568 to 86575. -/
theorem rows069 : run test 86568 8 = true := by decide +kernel
/-- Rows 86576 to 86583. -/
theorem rows070 : run test 86576 8 = true := by decide +kernel
/-- Rows 86584 to 86591. -/
theorem rows071 : run test 86584 8 = true := by decide +kernel
/-- Rows 86592 to 86599. -/
theorem rows072 : run test 86592 8 = true := by decide +kernel
/-- Rows 86600 to 86607. -/
theorem rows073 : run test 86600 8 = true := by decide +kernel
/-- Rows 86608 to 86615. -/
theorem rows074 : run test 86608 8 = true := by decide +kernel
/-- Rows 86616 to 86623. -/
theorem rows075 : run test 86616 8 = true := by decide +kernel
/-- Rows 86624 to 86631. -/
theorem rows076 : run test 86624 8 = true := by decide +kernel
/-- Rows 86632 to 86639. -/
theorem rows077 : run test 86632 8 = true := by decide +kernel
/-- Rows 86640 to 86647. -/
theorem rows078 : run test 86640 8 = true := by decide +kernel
/-- Rows 86648 to 86655. -/
theorem rows079 : run test 86648 8 = true := by decide +kernel
/-- Rows 86656 to 86663. -/
theorem rows080 : run test 86656 8 = true := by decide +kernel
/-- Rows 86664 to 86671. -/
theorem rows081 : run test 86664 8 = true := by decide +kernel
/-- Rows 86672 to 86679. -/
theorem rows082 : run test 86672 8 = true := by decide +kernel
/-- Rows 86680 to 86687. -/
theorem rows083 : run test 86680 8 = true := by decide +kernel
/-- Rows 86688 to 86695. -/
theorem rows084 : run test 86688 8 = true := by decide +kernel
/-- Rows 86696 to 86703. -/
theorem rows085 : run test 86696 8 = true := by decide +kernel
/-- Rows 86704 to 86711. -/
theorem rows086 : run test 86704 8 = true := by decide +kernel
/-- Rows 86712 to 86719. -/
theorem rows087 : run test 86712 8 = true := by decide +kernel
/-- Rows 86720 to 86727. -/
theorem rows088 : run test 86720 8 = true := by decide +kernel
/-- Rows 86728 to 86735. -/
theorem rows089 : run test 86728 8 = true := by decide +kernel
/-- Rows 86736 to 86743. -/
theorem rows090 : run test 86736 8 = true := by decide +kernel
/-- Rows 86744 to 86751. -/
theorem rows091 : run test 86744 8 = true := by decide +kernel
/-- Rows 86752 to 86759. -/
theorem rows092 : run test 86752 8 = true := by decide +kernel
/-- Rows 86760 to 86767. -/
theorem rows093 : run test 86760 8 = true := by decide +kernel
/-- Rows 86768 to 86775. -/
theorem rows094 : run test 86768 8 = true := by decide +kernel
/-- Rows 86776 to 86783. -/
theorem rows095 : run test 86776 8 = true := by decide +kernel
/-- Rows 86784 to 86791. -/
theorem rows096 : run test 86784 8 = true := by decide +kernel
/-- Rows 86792 to 86799. -/
theorem rows097 : run test 86792 8 = true := by decide +kernel
/-- Rows 86800 to 86807. -/
theorem rows098 : run test 86800 8 = true := by decide +kernel
/-- Rows 86808 to 86815. -/
theorem rows099 : run test 86808 8 = true := by decide +kernel
/-- Rows 86816 to 86823. -/
theorem rows100 : run test 86816 8 = true := by decide +kernel
/-- Rows 86824 to 86831. -/
theorem rows101 : run test 86824 8 = true := by decide +kernel
/-- Rows 86832 to 86839. -/
theorem rows102 : run test 86832 8 = true := by decide +kernel
/-- Rows 86840 to 86847. -/
theorem rows103 : run test 86840 8 = true := by decide +kernel
/-- Rows 86848 to 86855. -/
theorem rows104 : run test 86848 8 = true := by decide +kernel
/-- Rows 86856 to 86863. -/
theorem rows105 : run test 86856 8 = true := by decide +kernel
/-- Rows 86864 to 86871. -/
theorem rows106 : run test 86864 8 = true := by decide +kernel
/-- Rows 86872 to 86879. -/
theorem rows107 : run test 86872 8 = true := by decide +kernel
/-- Rows 86880 to 86887. -/
theorem rows108 : run test 86880 8 = true := by decide +kernel
/-- Rows 86888 to 86895. -/
theorem rows109 : run test 86888 8 = true := by decide +kernel
/-- Rows 86896 to 86903. -/
theorem rows110 : run test 86896 8 = true := by decide +kernel
/-- Rows 86904 to 86911. -/
theorem rows111 : run test 86904 8 = true := by decide +kernel
/-- Rows 86912 to 86919. -/
theorem rows112 : run test 86912 8 = true := by decide +kernel
/-- Rows 86920 to 86927. -/
theorem rows113 : run test 86920 8 = true := by decide +kernel
/-- Rows 86928 to 86935. -/
theorem rows114 : run test 86928 8 = true := by decide +kernel
/-- Rows 86936 to 86943. -/
theorem rows115 : run test 86936 8 = true := by decide +kernel
/-- Rows 86944 to 86951. -/
theorem rows116 : run test 86944 8 = true := by decide +kernel
/-- Rows 86952 to 86959. -/
theorem rows117 : run test 86952 8 = true := by decide +kernel
/-- Rows 86960 to 86967. -/
theorem rows118 : run test 86960 8 = true := by decide +kernel
/-- Rows 86968 to 86975. -/
theorem rows119 : run test 86968 8 = true := by decide +kernel
/-- Rows 86976 to 86983. -/
theorem rows120 : run test 86976 8 = true := by decide +kernel
/-- Rows 86984 to 86991. -/
theorem rows121 : run test 86984 8 = true := by decide +kernel
/-- Rows 86992 to 86999. -/
theorem rows122 : run test 86992 8 = true := by decide +kernel
/-- Rows 87000 to 87007. -/
theorem rows123 : run test 87000 8 = true := by decide +kernel
/-- Rows 87008 to 87015. -/
theorem rows124 : run test 87008 8 = true := by decide +kernel
/-- Rows 87016 to 87023. -/
theorem rows125 : run test 87016 8 = true := by decide +kernel
/-- Rows 87024 to 87031. -/
theorem rows126 : run test 87024 8 = true := by decide +kernel
/-- Rows 87032 to 87039. -/
theorem rows127 : run test 87032 8 = true := by decide +kernel

/-- Rows 86016 to 86143 pass. -/
theorem upto0016 : Upto test 86016 128 :=
  Upto.nil (p := test) (a := 86016) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 86016 to 86271 pass. -/
theorem upto0032 : Upto test 86016 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 86016 to 86399 pass. -/
theorem upto0048 : Upto test 86016 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 86016 to 86527 pass. -/
theorem upto0064 : Upto test 86016 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 86016 to 86655 pass. -/
theorem upto0080 : Upto test 86016 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 86016 to 86783 pass. -/
theorem upto0096 : Upto test 86016 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 86016 to 86911 pass. -/
theorem upto0112 : Upto test 86016 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 86016 to 87039 pass. -/
theorem rows : Upto test 86016 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part084
