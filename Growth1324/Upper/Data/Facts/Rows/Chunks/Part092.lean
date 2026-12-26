import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part054
import Growth1324.Upper.Data.Rows.Outputs.Part055
import Growth1324.Upper.Data.Rows.Outputs.Part062
import Growth1324.Upper.Data.Rows.Outputs.Part063
import Growth1324.Upper.Data.Rows.Outputs.Part064
import Growth1324.Upper.Data.Rows.Outputs.Part065
import Growth1324.Upper.Data.Rows.Outputs.Part066

/-! Rows 94208 to 95231 of the row test, window 92 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part092` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part092
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[338,339,340,341,342,362,363,367,368,369,370,371],[92],[42,45,46],
    [4234,4235,4236,4237,4238,4239,4240,4241,4242,4243,4244,4245,4246,4247,4248,4249,4250,4251,4252,4253,4254,4255,
    4256,4257,4258,4259,4260,4261,4262,4263,4264,4265,4266,4267,4269,4270,4271,4272,4273,4274,4275,4276,4277,4278,
    4279,4280,4281,4282,4283,4284,4285,4286,4287,4288,4289,4290,4291,4292,4293,4294,4295,4296,4297,4298,4299,4300,
    4301,4302,4303,4304,4305,4306,4307,4308,4309,4310,4311,4312,4313,4314,4315,4316,4317,4318,4319,4320,4321,4322,
    4323,4324,4325,4326,4327,4328,4329,4330,4331,4332,4333,4334,4335,4336,4337,4338,4339,4340,4341,4342,4343,4344,
    4345,4346,4347,4348,4349,4350,4351,4352,4353,4354,4355,4356,4357,4358,4359,4360,4361,4362,4906,4907,4908,4909,
    4911,4914,4915,4916,4917,4919,4920,4921,4922,4923,4924,5043,5051,5058,5059,5060,5061,5062,5063,5064,5065,5066,
    5067,5068,5069,5070,5071,5072,5073,5074,5075,5076,5077,5078,5079,5080,5081,5082,5083,5084,5085,5086,5087,5088,
    5089,5090,5091,5092,5093,5094,5095,5096,5097,5098,5099,5100,5101,5102,5103,5104,5105,5106,5107,5108,5109,5110,
    5111,5112,5113,5114,5115,5116,5117,5118,5119,5120,5121,5122,5123,5124,5125,5126,5127,5128,5129,5130,5131,5132,
    5133,5134,5135,5136,5137,5138,5139,5140,5141,5142,5143,5144,5145,5146,5147,5148,5149],[42,45,46],[408,427,428],
    [7],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 362 (.fork 340 (.fork 339 (.fork 338 (.one 338 Edges.chunk00338) (.one 339
    Edges.chunk00339)) (.one 340 Edges.chunk00340)) (.fork 342 (.fork 341 (.one 341 Edges.chunk00341) (.one 342
    Edges.chunk00342)) (.one 362 Edges.chunk00362))) (.fork 368 (.fork 367 (.fork 363 (.one 363 Edges.chunk00363)
    (.one 367 Edges.chunk00367)) (.one 368 Edges.chunk00368)) (.fork 370 (.fork 369 (.one 369 Edges.chunk00369)
    (.one 370 Edges.chunk00370)) (.one 371 Edges.chunk00371))))
  gauge := ChunkTree.get (.one 92 Gauges.chunk00092)
  start := ChunkTree.get (.fork 45 (.fork 42 (.one 42 OutputStarts.chunk00042) (.one 45 OutputStarts.chunk00045))
    (.one 46 OutputStarts.chunk00046))
  out := ChunkTree.get (.fork 4353 (.fork 4294 (.fork 4263 (.fork 4248 (.fork 4241 (.fork 4237 (.fork 4235
    (.fork 4234 (.one 4234 Outputs.chunk04234) (.one 4235 Outputs.chunk04235)) (.fork 4236 (.one 4236
    Outputs.chunk04236) (.one 4237 Outputs.chunk04237))) (.fork 4239 (.fork 4238 (.one 4238 Outputs.chunk04238)
    (.one 4239 Outputs.chunk04239)) (.fork 4240 (.one 4240 Outputs.chunk04240) (.one 4241 Outputs.chunk04241))))
    (.fork 4245 (.fork 4243 (.fork 4242 (.one 4242 Outputs.chunk04242) (.one 4243 Outputs.chunk04243)) (.fork 4244
    (.one 4244 Outputs.chunk04244) (.one 4245 Outputs.chunk04245))) (.fork 4247 (.fork 4246 (.one 4246
    Outputs.chunk04246) (.one 4247 Outputs.chunk04247)) (.one 4248 Outputs.chunk04248)))) (.fork 4256 (.fork 4252
    (.fork 4250 (.fork 4249 (.one 4249 Outputs.chunk04249) (.one 4250 Outputs.chunk04250)) (.fork 4251 (.one 4251
    Outputs.chunk04251) (.one 4252 Outputs.chunk04252))) (.fork 4254 (.fork 4253 (.one 4253 Outputs.chunk04253)
    (.one 4254 Outputs.chunk04254)) (.fork 4255 (.one 4255 Outputs.chunk04255) (.one 4256 Outputs.chunk04256))))
    (.fork 4260 (.fork 4258 (.fork 4257 (.one 4257 Outputs.chunk04257) (.one 4258 Outputs.chunk04258)) (.fork 4259
    (.one 4259 Outputs.chunk04259) (.one 4260 Outputs.chunk04260))) (.fork 4262 (.fork 4261 (.one 4261
    Outputs.chunk04261) (.one 4262 Outputs.chunk04262)) (.one 4263 Outputs.chunk04263))))) (.fork 4279 (.fork 4272
    (.fork 4267 (.fork 4265 (.fork 4264 (.one 4264 Outputs.chunk04264) (.one 4265 Outputs.chunk04265)) (.fork 4266
    (.one 4266 Outputs.chunk04266) (.one 4267 Outputs.chunk04267))) (.fork 4270 (.fork 4269 (.one 4269
    Outputs.chunk04269) (.one 4270 Outputs.chunk04270)) (.fork 4271 (.one 4271 Outputs.chunk04271) (.one 4272
    Outputs.chunk04272)))) (.fork 4276 (.fork 4274 (.fork 4273 (.one 4273 Outputs.chunk04273) (.one 4274
    Outputs.chunk04274)) (.fork 4275 (.one 4275 Outputs.chunk04275) (.one 4276 Outputs.chunk04276))) (.fork 4278
    (.fork 4277 (.one 4277 Outputs.chunk04277) (.one 4278 Outputs.chunk04278)) (.one 4279 Outputs.chunk04279))))
    (.fork 4287 (.fork 4283 (.fork 4281 (.fork 4280 (.one 4280 Outputs.chunk04280) (.one 4281 Outputs.chunk04281))
    (.fork 4282 (.one 4282 Outputs.chunk04282) (.one 4283 Outputs.chunk04283))) (.fork 4285 (.fork 4284 (.one 4284
    Outputs.chunk04284) (.one 4285 Outputs.chunk04285)) (.fork 4286 (.one 4286 Outputs.chunk04286) (.one 4287
    Outputs.chunk04287)))) (.fork 4291 (.fork 4289 (.fork 4288 (.one 4288 Outputs.chunk04288) (.one 4289
    Outputs.chunk04289)) (.fork 4290 (.one 4290 Outputs.chunk04290) (.one 4291 Outputs.chunk04291))) (.fork 4293
    (.fork 4292 (.one 4292 Outputs.chunk04292) (.one 4293 Outputs.chunk04293)) (.one 4294 Outputs.chunk04294))))))
    (.fork 4324 (.fork 4309 (.fork 4302 (.fork 4298 (.fork 4296 (.fork 4295 (.one 4295 Outputs.chunk04295) (.one 4296
    Outputs.chunk04296)) (.fork 4297 (.one 4297 Outputs.chunk04297) (.one 4298 Outputs.chunk04298))) (.fork 4300
    (.fork 4299 (.one 4299 Outputs.chunk04299) (.one 4300 Outputs.chunk04300)) (.fork 4301 (.one 4301
    Outputs.chunk04301) (.one 4302 Outputs.chunk04302)))) (.fork 4306 (.fork 4304 (.fork 4303 (.one 4303
    Outputs.chunk04303) (.one 4304 Outputs.chunk04304)) (.fork 4305 (.one 4305 Outputs.chunk04305) (.one 4306
    Outputs.chunk04306))) (.fork 4308 (.fork 4307 (.one 4307 Outputs.chunk04307) (.one 4308 Outputs.chunk04308))
    (.one 4309 Outputs.chunk04309)))) (.fork 4317 (.fork 4313 (.fork 4311 (.fork 4310 (.one 4310 Outputs.chunk04310)
    (.one 4311 Outputs.chunk04311)) (.fork 4312 (.one 4312 Outputs.chunk04312) (.one 4313 Outputs.chunk04313)))
    (.fork 4315 (.fork 4314 (.one 4314 Outputs.chunk04314) (.one 4315 Outputs.chunk04315)) (.fork 4316 (.one 4316
    Outputs.chunk04316) (.one 4317 Outputs.chunk04317)))) (.fork 4321 (.fork 4319 (.fork 4318 (.one 4318
    Outputs.chunk04318) (.one 4319 Outputs.chunk04319)) (.fork 4320 (.one 4320 Outputs.chunk04320) (.one 4321
    Outputs.chunk04321))) (.fork 4323 (.fork 4322 (.one 4322 Outputs.chunk04322) (.one 4323 Outputs.chunk04323))
    (.one 4324 Outputs.chunk04324))))) (.fork 4339 (.fork 4332 (.fork 4328 (.fork 4326 (.fork 4325 (.one 4325
    Outputs.chunk04325) (.one 4326 Outputs.chunk04326)) (.fork 4327 (.one 4327 Outputs.chunk04327) (.one 4328
    Outputs.chunk04328))) (.fork 4330 (.fork 4329 (.one 4329 Outputs.chunk04329) (.one 4330 Outputs.chunk04330))
    (.fork 4331 (.one 4331 Outputs.chunk04331) (.one 4332 Outputs.chunk04332)))) (.fork 4336 (.fork 4334 (.fork 4333
    (.one 4333 Outputs.chunk04333) (.one 4334 Outputs.chunk04334)) (.fork 4335 (.one 4335 Outputs.chunk04335)
    (.one 4336 Outputs.chunk04336))) (.fork 4338 (.fork 4337 (.one 4337 Outputs.chunk04337) (.one 4338
    Outputs.chunk04338)) (.one 4339 Outputs.chunk04339)))) (.fork 4346 (.fork 4343 (.fork 4341 (.fork 4340 (.one 4340
    Outputs.chunk04340) (.one 4341 Outputs.chunk04341)) (.fork 4342 (.one 4342 Outputs.chunk04342) (.one 4343
    Outputs.chunk04343))) (.fork 4345 (.fork 4344 (.one 4344 Outputs.chunk04344) (.one 4345 Outputs.chunk04345))
    (.one 4346 Outputs.chunk04346))) (.fork 4350 (.fork 4348 (.fork 4347 (.one 4347 Outputs.chunk04347) (.one 4348
    Outputs.chunk04348)) (.fork 4349 (.one 4349 Outputs.chunk04349) (.one 4350 Outputs.chunk04350))) (.fork 4352
    (.fork 4351 (.one 4351 Outputs.chunk04351) (.one 4352 Outputs.chunk04352)) (.one 4353 Outputs.chunk04353)))))))
    (.fork 5090 (.fork 5061 (.fork 4914 (.fork 4361 (.fork 4357 (.fork 4355 (.fork 4354 (.one 4354
    Outputs.chunk04354) (.one 4355 Outputs.chunk04355)) (.fork 4356 (.one 4356 Outputs.chunk04356) (.one 4357
    Outputs.chunk04357))) (.fork 4359 (.fork 4358 (.one 4358 Outputs.chunk04358) (.one 4359 Outputs.chunk04359))
    (.fork 4360 (.one 4360 Outputs.chunk04360) (.one 4361 Outputs.chunk04361)))) (.fork 4908 (.fork 4906 (.fork 4362
    (.one 4362 Outputs.chunk04362) (.one 4906 Outputs.chunk04906)) (.fork 4907 (.one 4907 Outputs.chunk04907)
    (.one 4908 Outputs.chunk04908))) (.fork 4911 (.fork 4909 (.one 4909 Outputs.chunk04909) (.one 4911
    Outputs.chunk04911)) (.one 4914 Outputs.chunk04914)))) (.fork 4923 (.fork 4919 (.fork 4916 (.fork 4915 (.one 4915
    Outputs.chunk04915) (.one 4916 Outputs.chunk04916)) (.fork 4917 (.one 4917 Outputs.chunk04917) (.one 4919
    Outputs.chunk04919))) (.fork 4921 (.fork 4920 (.one 4920 Outputs.chunk04920) (.one 4921 Outputs.chunk04921))
    (.fork 4922 (.one 4922 Outputs.chunk04922) (.one 4923 Outputs.chunk04923)))) (.fork 5058 (.fork 5043 (.fork 4924
    (.one 4924 Outputs.chunk04924) (.one 5043 Outputs.chunk05043)) (.fork 5051 (.one 5051 Outputs.chunk05051)
    (.one 5058 Outputs.chunk05058))) (.fork 5060 (.fork 5059 (.one 5059 Outputs.chunk05059) (.one 5060
    Outputs.chunk05060)) (.one 5061 Outputs.chunk05061))))) (.fork 5076 (.fork 5069 (.fork 5065 (.fork 5063
    (.fork 5062 (.one 5062 Outputs.chunk05062) (.one 5063 Outputs.chunk05063)) (.fork 5064 (.one 5064
    Outputs.chunk05064) (.one 5065 Outputs.chunk05065))) (.fork 5067 (.fork 5066 (.one 5066 Outputs.chunk05066)
    (.one 5067 Outputs.chunk05067)) (.fork 5068 (.one 5068 Outputs.chunk05068) (.one 5069 Outputs.chunk05069))))
    (.fork 5073 (.fork 5071 (.fork 5070 (.one 5070 Outputs.chunk05070) (.one 5071 Outputs.chunk05071)) (.fork 5072
    (.one 5072 Outputs.chunk05072) (.one 5073 Outputs.chunk05073))) (.fork 5075 (.fork 5074 (.one 5074
    Outputs.chunk05074) (.one 5075 Outputs.chunk05075)) (.one 5076 Outputs.chunk05076)))) (.fork 5083 (.fork 5080
    (.fork 5078 (.fork 5077 (.one 5077 Outputs.chunk05077) (.one 5078 Outputs.chunk05078)) (.fork 5079 (.one 5079
    Outputs.chunk05079) (.one 5080 Outputs.chunk05080))) (.fork 5082 (.fork 5081 (.one 5081 Outputs.chunk05081)
    (.one 5082 Outputs.chunk05082)) (.one 5083 Outputs.chunk05083))) (.fork 5087 (.fork 5085 (.fork 5084 (.one 5084
    Outputs.chunk05084) (.one 5085 Outputs.chunk05085)) (.fork 5086 (.one 5086 Outputs.chunk05086) (.one 5087
    Outputs.chunk05087))) (.fork 5089 (.fork 5088 (.one 5088 Outputs.chunk05088) (.one 5089 Outputs.chunk05089))
    (.one 5090 Outputs.chunk05090)))))) (.fork 5120 (.fork 5105 (.fork 5098 (.fork 5094 (.fork 5092 (.fork 5091
    (.one 5091 Outputs.chunk05091) (.one 5092 Outputs.chunk05092)) (.fork 5093 (.one 5093 Outputs.chunk05093)
    (.one 5094 Outputs.chunk05094))) (.fork 5096 (.fork 5095 (.one 5095 Outputs.chunk05095) (.one 5096
    Outputs.chunk05096)) (.fork 5097 (.one 5097 Outputs.chunk05097) (.one 5098 Outputs.chunk05098)))) (.fork 5102
    (.fork 5100 (.fork 5099 (.one 5099 Outputs.chunk05099) (.one 5100 Outputs.chunk05100)) (.fork 5101 (.one 5101
    Outputs.chunk05101) (.one 5102 Outputs.chunk05102))) (.fork 5104 (.fork 5103 (.one 5103 Outputs.chunk05103)
    (.one 5104 Outputs.chunk05104)) (.one 5105 Outputs.chunk05105)))) (.fork 5113 (.fork 5109 (.fork 5107 (.fork 5106
    (.one 5106 Outputs.chunk05106) (.one 5107 Outputs.chunk05107)) (.fork 5108 (.one 5108 Outputs.chunk05108)
    (.one 5109 Outputs.chunk05109))) (.fork 5111 (.fork 5110 (.one 5110 Outputs.chunk05110) (.one 5111
    Outputs.chunk05111)) (.fork 5112 (.one 5112 Outputs.chunk05112) (.one 5113 Outputs.chunk05113)))) (.fork 5117
    (.fork 5115 (.fork 5114 (.one 5114 Outputs.chunk05114) (.one 5115 Outputs.chunk05115)) (.fork 5116 (.one 5116
    Outputs.chunk05116) (.one 5117 Outputs.chunk05117))) (.fork 5119 (.fork 5118 (.one 5118 Outputs.chunk05118)
    (.one 5119 Outputs.chunk05119)) (.one 5120 Outputs.chunk05120))))) (.fork 5135 (.fork 5128 (.fork 5124
    (.fork 5122 (.fork 5121 (.one 5121 Outputs.chunk05121) (.one 5122 Outputs.chunk05122)) (.fork 5123 (.one 5123
    Outputs.chunk05123) (.one 5124 Outputs.chunk05124))) (.fork 5126 (.fork 5125 (.one 5125 Outputs.chunk05125)
    (.one 5126 Outputs.chunk05126)) (.fork 5127 (.one 5127 Outputs.chunk05127) (.one 5128 Outputs.chunk05128))))
    (.fork 5132 (.fork 5130 (.fork 5129 (.one 5129 Outputs.chunk05129) (.one 5130 Outputs.chunk05130)) (.fork 5131
    (.one 5131 Outputs.chunk05131) (.one 5132 Outputs.chunk05132))) (.fork 5134 (.fork 5133 (.one 5133
    Outputs.chunk05133) (.one 5134 Outputs.chunk05134)) (.one 5135 Outputs.chunk05135)))) (.fork 5142 (.fork 5139
    (.fork 5137 (.fork 5136 (.one 5136 Outputs.chunk05136) (.one 5137 Outputs.chunk05137)) (.fork 5138 (.one 5138
    Outputs.chunk05138) (.one 5139 Outputs.chunk05139))) (.fork 5141 (.fork 5140 (.one 5140 Outputs.chunk05140)
    (.one 5141 Outputs.chunk05141)) (.one 5142 Outputs.chunk05142))) (.fork 5146 (.fork 5144 (.fork 5143 (.one 5143
    Outputs.chunk05143) (.one 5144 Outputs.chunk05144)) (.fork 5145 (.one 5145 Outputs.chunk05145) (.one 5146
    Outputs.chunk05146))) (.fork 5148 (.fork 5147 (.one 5147 Outputs.chunk05147) (.one 5148 Outputs.chunk05148))
    (.one 5149 Outputs.chunk05149))))))))
  cstart := ChunkTree.get (.fork 45 (.fork 42 (.one 42 CopyStarts.chunk00042) (.one 45 CopyStarts.chunk00045))
    (.one 46 CopyStarts.chunk00046))
  copy := ChunkTree.get (.fork 427 (.fork 408 (.one 408 Copies.chunk00408) (.one 427 Copies.chunk00427)) (.one 428
    Copies.chunk00428))
  label := ChunkTree.get (.one 7 Labels.chunk00007)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 94208 to 94215. -/
theorem rows000 : run test 94208 8 = true := by decide +kernel
/-- Rows 94216 to 94223. -/
theorem rows001 : run test 94216 8 = true := by decide +kernel
/-- Rows 94224 to 94231. -/
theorem rows002 : run test 94224 8 = true := by decide +kernel
/-- Rows 94232 to 94239. -/
theorem rows003 : run test 94232 8 = true := by decide +kernel
/-- Rows 94240 to 94247. -/
theorem rows004 : run test 94240 8 = true := by decide +kernel
/-- Rows 94248 to 94255. -/
theorem rows005 : run test 94248 8 = true := by decide +kernel
/-- Rows 94256 to 94263. -/
theorem rows006 : run test 94256 8 = true := by decide +kernel
/-- Rows 94264 to 94271. -/
theorem rows007 : run test 94264 8 = true := by decide +kernel
/-- Rows 94272 to 94279. -/
theorem rows008 : run test 94272 8 = true := by decide +kernel
/-- Rows 94280 to 94287. -/
theorem rows009 : run test 94280 8 = true := by decide +kernel
/-- Rows 94288 to 94295. -/
theorem rows010 : run test 94288 8 = true := by decide +kernel
/-- Rows 94296 to 94303. -/
theorem rows011 : run test 94296 8 = true := by decide +kernel
/-- Rows 94304 to 94311. -/
theorem rows012 : run test 94304 8 = true := by decide +kernel
/-- Rows 94312 to 94319. -/
theorem rows013 : run test 94312 8 = true := by decide +kernel
/-- Rows 94320 to 94327. -/
theorem rows014 : run test 94320 8 = true := by decide +kernel
/-- Rows 94328 to 94335. -/
theorem rows015 : run test 94328 8 = true := by decide +kernel
/-- Rows 94336 to 94343. -/
theorem rows016 : run test 94336 8 = true := by decide +kernel
/-- Rows 94344 to 94351. -/
theorem rows017 : run test 94344 8 = true := by decide +kernel
/-- Rows 94352 to 94359. -/
theorem rows018 : run test 94352 8 = true := by decide +kernel
/-- Rows 94360 to 94367. -/
theorem rows019 : run test 94360 8 = true := by decide +kernel
/-- Rows 94368 to 94375. -/
theorem rows020 : run test 94368 8 = true := by decide +kernel
/-- Rows 94376 to 94383. -/
theorem rows021 : run test 94376 8 = true := by decide +kernel
/-- Rows 94384 to 94391. -/
theorem rows022 : run test 94384 8 = true := by decide +kernel
/-- Rows 94392 to 94399. -/
theorem rows023 : run test 94392 8 = true := by decide +kernel
/-- Rows 94400 to 94407. -/
theorem rows024 : run test 94400 8 = true := by decide +kernel
/-- Rows 94408 to 94415. -/
theorem rows025 : run test 94408 8 = true := by decide +kernel
/-- Rows 94416 to 94423. -/
theorem rows026 : run test 94416 8 = true := by decide +kernel
/-- Rows 94424 to 94431. -/
theorem rows027 : run test 94424 8 = true := by decide +kernel
/-- Rows 94432 to 94439. -/
theorem rows028 : run test 94432 8 = true := by decide +kernel
/-- Rows 94440 to 94447. -/
theorem rows029 : run test 94440 8 = true := by decide +kernel
/-- Rows 94448 to 94455. -/
theorem rows030 : run test 94448 8 = true := by decide +kernel
/-- Rows 94456 to 94463. -/
theorem rows031 : run test 94456 8 = true := by decide +kernel
/-- Rows 94464 to 94471. -/
theorem rows032 : run test 94464 8 = true := by decide +kernel
/-- Rows 94472 to 94479. -/
theorem rows033 : run test 94472 8 = true := by decide +kernel
/-- Rows 94480 to 94487. -/
theorem rows034 : run test 94480 8 = true := by decide +kernel
/-- Rows 94488 to 94495. -/
theorem rows035 : run test 94488 8 = true := by decide +kernel
/-- Rows 94496 to 94503. -/
theorem rows036 : run test 94496 8 = true := by decide +kernel
/-- Rows 94504 to 94511. -/
theorem rows037 : run test 94504 8 = true := by decide +kernel
/-- Rows 94512 to 94519. -/
theorem rows038 : run test 94512 8 = true := by decide +kernel
/-- Rows 94520 to 94527. -/
theorem rows039 : run test 94520 8 = true := by decide +kernel
/-- Rows 94528 to 94535. -/
theorem rows040 : run test 94528 8 = true := by decide +kernel
/-- Rows 94536 to 94543. -/
theorem rows041 : run test 94536 8 = true := by decide +kernel
/-- Rows 94544 to 94551. -/
theorem rows042 : run test 94544 8 = true := by decide +kernel
/-- Rows 94552 to 94559. -/
theorem rows043 : run test 94552 8 = true := by decide +kernel
/-- Rows 94560 to 94567. -/
theorem rows044 : run test 94560 8 = true := by decide +kernel
/-- Rows 94568 to 94575. -/
theorem rows045 : run test 94568 8 = true := by decide +kernel
/-- Rows 94576 to 94583. -/
theorem rows046 : run test 94576 8 = true := by decide +kernel
/-- Rows 94584 to 94591. -/
theorem rows047 : run test 94584 8 = true := by decide +kernel
/-- Rows 94592 to 94599. -/
theorem rows048 : run test 94592 8 = true := by decide +kernel
/-- Rows 94600 to 94607. -/
theorem rows049 : run test 94600 8 = true := by decide +kernel
/-- Rows 94608 to 94615. -/
theorem rows050 : run test 94608 8 = true := by decide +kernel
/-- Rows 94616 to 94623. -/
theorem rows051 : run test 94616 8 = true := by decide +kernel
/-- Rows 94624 to 94631. -/
theorem rows052 : run test 94624 8 = true := by decide +kernel
/-- Rows 94632 to 94639. -/
theorem rows053 : run test 94632 8 = true := by decide +kernel
/-- Rows 94640 to 94647. -/
theorem rows054 : run test 94640 8 = true := by decide +kernel
/-- Rows 94648 to 94655. -/
theorem rows055 : run test 94648 8 = true := by decide +kernel
/-- Rows 94656 to 94663. -/
theorem rows056 : run test 94656 8 = true := by decide +kernel
/-- Rows 94664 to 94671. -/
theorem rows057 : run test 94664 8 = true := by decide +kernel
/-- Rows 94672 to 94679. -/
theorem rows058 : run test 94672 8 = true := by decide +kernel
/-- Rows 94680 to 94687. -/
theorem rows059 : run test 94680 8 = true := by decide +kernel
/-- Rows 94688 to 94695. -/
theorem rows060 : run test 94688 8 = true := by decide +kernel
/-- Rows 94696 to 94703. -/
theorem rows061 : run test 94696 8 = true := by decide +kernel
/-- Rows 94704 to 94711. -/
theorem rows062 : run test 94704 8 = true := by decide +kernel
/-- Rows 94712 to 94719. -/
theorem rows063 : run test 94712 8 = true := by decide +kernel
/-- Rows 94720 to 94727. -/
theorem rows064 : run test 94720 8 = true := by decide +kernel
/-- Rows 94728 to 94735. -/
theorem rows065 : run test 94728 8 = true := by decide +kernel
/-- Rows 94736 to 94743. -/
theorem rows066 : run test 94736 8 = true := by decide +kernel
/-- Rows 94744 to 94751. -/
theorem rows067 : run test 94744 8 = true := by decide +kernel
/-- Rows 94752 to 94759. -/
theorem rows068 : run test 94752 8 = true := by decide +kernel
/-- Rows 94760 to 94767. -/
theorem rows069 : run test 94760 8 = true := by decide +kernel
/-- Rows 94768 to 94775. -/
theorem rows070 : run test 94768 8 = true := by decide +kernel
/-- Rows 94776 to 94783. -/
theorem rows071 : run test 94776 8 = true := by decide +kernel
/-- Rows 94784 to 94791. -/
theorem rows072 : run test 94784 8 = true := by decide +kernel
/-- Rows 94792 to 94799. -/
theorem rows073 : run test 94792 8 = true := by decide +kernel
/-- Rows 94800 to 94807. -/
theorem rows074 : run test 94800 8 = true := by decide +kernel
/-- Rows 94808 to 94815. -/
theorem rows075 : run test 94808 8 = true := by decide +kernel
/-- Rows 94816 to 94823. -/
theorem rows076 : run test 94816 8 = true := by decide +kernel
/-- Rows 94824 to 94831. -/
theorem rows077 : run test 94824 8 = true := by decide +kernel
/-- Rows 94832 to 94839. -/
theorem rows078 : run test 94832 8 = true := by decide +kernel
/-- Rows 94840 to 94847. -/
theorem rows079 : run test 94840 8 = true := by decide +kernel
/-- Rows 94848 to 94855. -/
theorem rows080 : run test 94848 8 = true := by decide +kernel
/-- Rows 94856 to 94863. -/
theorem rows081 : run test 94856 8 = true := by decide +kernel
/-- Rows 94864 to 94871. -/
theorem rows082 : run test 94864 8 = true := by decide +kernel
/-- Rows 94872 to 94879. -/
theorem rows083 : run test 94872 8 = true := by decide +kernel
/-- Rows 94880 to 94887. -/
theorem rows084 : run test 94880 8 = true := by decide +kernel
/-- Rows 94888 to 94895. -/
theorem rows085 : run test 94888 8 = true := by decide +kernel
/-- Rows 94896 to 94903. -/
theorem rows086 : run test 94896 8 = true := by decide +kernel
/-- Rows 94904 to 94911. -/
theorem rows087 : run test 94904 8 = true := by decide +kernel
/-- Rows 94912 to 94919. -/
theorem rows088 : run test 94912 8 = true := by decide +kernel
/-- Rows 94920 to 94927. -/
theorem rows089 : run test 94920 8 = true := by decide +kernel
/-- Rows 94928 to 94935. -/
theorem rows090 : run test 94928 8 = true := by decide +kernel
/-- Rows 94936 to 94943. -/
theorem rows091 : run test 94936 8 = true := by decide +kernel
/-- Rows 94944 to 94951. -/
theorem rows092 : run test 94944 8 = true := by decide +kernel
/-- Rows 94952 to 94959. -/
theorem rows093 : run test 94952 8 = true := by decide +kernel
/-- Rows 94960 to 94967. -/
theorem rows094 : run test 94960 8 = true := by decide +kernel
/-- Rows 94968 to 94975. -/
theorem rows095 : run test 94968 8 = true := by decide +kernel
/-- Rows 94976 to 94983. -/
theorem rows096 : run test 94976 8 = true := by decide +kernel
/-- Rows 94984 to 94991. -/
theorem rows097 : run test 94984 8 = true := by decide +kernel
/-- Rows 94992 to 94999. -/
theorem rows098 : run test 94992 8 = true := by decide +kernel
/-- Rows 95000 to 95007. -/
theorem rows099 : run test 95000 8 = true := by decide +kernel
/-- Rows 95008 to 95015. -/
theorem rows100 : run test 95008 8 = true := by decide +kernel
/-- Rows 95016 to 95023. -/
theorem rows101 : run test 95016 8 = true := by decide +kernel
/-- Rows 95024 to 95031. -/
theorem rows102 : run test 95024 8 = true := by decide +kernel
/-- Rows 95032 to 95039. -/
theorem rows103 : run test 95032 8 = true := by decide +kernel
/-- Rows 95040 to 95047. -/
theorem rows104 : run test 95040 8 = true := by decide +kernel
/-- Rows 95048 to 95055. -/
theorem rows105 : run test 95048 8 = true := by decide +kernel
/-- Rows 95056 to 95063. -/
theorem rows106 : run test 95056 8 = true := by decide +kernel
/-- Rows 95064 to 95071. -/
theorem rows107 : run test 95064 8 = true := by decide +kernel
/-- Rows 95072 to 95079. -/
theorem rows108 : run test 95072 8 = true := by decide +kernel
/-- Rows 95080 to 95087. -/
theorem rows109 : run test 95080 8 = true := by decide +kernel
/-- Rows 95088 to 95095. -/
theorem rows110 : run test 95088 8 = true := by decide +kernel
/-- Rows 95096 to 95103. -/
theorem rows111 : run test 95096 8 = true := by decide +kernel
/-- Rows 95104 to 95111. -/
theorem rows112 : run test 95104 8 = true := by decide +kernel
/-- Rows 95112 to 95119. -/
theorem rows113 : run test 95112 8 = true := by decide +kernel
/-- Rows 95120 to 95127. -/
theorem rows114 : run test 95120 8 = true := by decide +kernel
/-- Rows 95128 to 95135. -/
theorem rows115 : run test 95128 8 = true := by decide +kernel
/-- Rows 95136 to 95143. -/
theorem rows116 : run test 95136 8 = true := by decide +kernel
/-- Rows 95144 to 95151. -/
theorem rows117 : run test 95144 8 = true := by decide +kernel
/-- Rows 95152 to 95159. -/
theorem rows118 : run test 95152 8 = true := by decide +kernel
/-- Rows 95160 to 95167. -/
theorem rows119 : run test 95160 8 = true := by decide +kernel
/-- Rows 95168 to 95175. -/
theorem rows120 : run test 95168 8 = true := by decide +kernel
/-- Rows 95176 to 95183. -/
theorem rows121 : run test 95176 8 = true := by decide +kernel
/-- Rows 95184 to 95191. -/
theorem rows122 : run test 95184 8 = true := by decide +kernel
/-- Rows 95192 to 95199. -/
theorem rows123 : run test 95192 8 = true := by decide +kernel
/-- Rows 95200 to 95207. -/
theorem rows124 : run test 95200 8 = true := by decide +kernel
/-- Rows 95208 to 95215. -/
theorem rows125 : run test 95208 8 = true := by decide +kernel
/-- Rows 95216 to 95223. -/
theorem rows126 : run test 95216 8 = true := by decide +kernel
/-- Rows 95224 to 95231. -/
theorem rows127 : run test 95224 8 = true := by decide +kernel

/-- Rows 94208 to 94335 pass. -/
theorem upto0016 : Upto test 94208 128 :=
  Upto.nil (p := test) (a := 94208) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 94208 to 94463 pass. -/
theorem upto0032 : Upto test 94208 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 94208 to 94591 pass. -/
theorem upto0048 : Upto test 94208 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 94208 to 94719 pass. -/
theorem upto0064 : Upto test 94208 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 94208 to 94847 pass. -/
theorem upto0080 : Upto test 94208 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 94208 to 94975 pass. -/
theorem upto0096 : Upto test 94208 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 94208 to 95103 pass. -/
theorem upto0112 : Upto test 94208 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 94208 to 95231 pass. -/
theorem rows : Upto test 94208 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part092
