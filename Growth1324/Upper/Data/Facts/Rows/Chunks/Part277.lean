import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part065
import Growth1324.Upper.Data.Rows.Outputs.Part066
import Growth1324.Upper.Data.Rows.Outputs.Part067
import Growth1324.Upper.Data.Rows.Outputs.Part068
import Growth1324.Upper.Data.Rows.Outputs.Part069
import Growth1324.Upper.Data.Rows.Outputs.Part171
import Growth1324.Upper.Data.Rows.Outputs.Part172

/-! Rows 283648 to 284671 of the row test, window 277 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part277` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part277
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[369,370,381,382,383,384,385,386,387,388,390,391,392,394,397,398,1106,
    1107,1108,1109,1110,1111],[277],[46,47,48,49,138,139],[5095,5096,5097,5098,5099,5100,5101,5102,5103,5104,5105,
    5106,5107,5108,5109,5110,5111,5112,5113,5114,5115,5116,5117,5118,5119,5120,5121,5122,5123,5124,5125,5126,5127,
    5128,5129,5130,5131,5132,5133,5134,5135,5136,5137,5138,5139,5140,5141,5142,5143,5192,5193,5194,5195,5196,5197,
    5198,5199,5200,5201,5202,5203,5204,5205,5206,5207,5208,5209,5210,5211,5212,5213,5214,5215,5216,5217,5218,5219,
    5220,5221,5222,5223,5224,5225,5226,5227,5228,5229,5230,5231,5232,5233,5234,5235,5236,5237,5238,5239,5240,5241,
    5242,5243,5244,5252,5253,5256,5257,5258,5259,5262,5263,5266,5267,5268,5269,5270,5271,5272,5273,5274,5275,5276,
    5277,5278,5279,5280,5281,5282,5283,5284,5285,5286,5287,5288,5289,5290,5291,5292,5293,5294,5295,5296,5297,5298,
    5299,5300,5301,5302,5309,5310,5311,5312,5313,5314,5315,5316,5317,5318,5319,5320,5321,5322,5323,5324,5325,5326,
    5327,5328,5329,5330,5331,5332,5333,5334,5335,5336,5337,5338,5339,5340,5341,5347,5348,5349,5350,5351,5352,5353,
    5354,5355,5356,5357,5358,5359,5360,5361,5362,5369,5370,5371,5372,5382,5383,5384,5385,5386,5387,5388,5389,5402,
    5403,5404,5405,5406,5407,5408,5409,5410,5411,5412,5413,5414,5415,5416,5417,5418,13383,13384,13385,13386,13387,
    13389,13390,13391,13392,13393,13395,13396,13397,13398,13399,13400,13401,13402,13403,13404,13405,13406,13407,13408,
    13409,13410,13411,13412,13413,13414,13415,13416,13417,13418,13419,13420,13421,13422,13423,13424,13425,13426,
    13427],[48,49,138,139],[433,434,435,436,437,438,439,440,441,442,910,911,912],[49],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 390 (.fork 384 (.fork 381 (.fork 370 (.fork 369 (.one 369 Edges.chunk00369) (.one 370
    Edges.chunk00370)) (.one 381 Edges.chunk00381)) (.fork 383 (.fork 382 (.one 382 Edges.chunk00382) (.one 383
    Edges.chunk00383)) (.one 384 Edges.chunk00384))) (.fork 387 (.fork 386 (.fork 385 (.one 385 Edges.chunk00385)
    (.one 386 Edges.chunk00386)) (.one 387 Edges.chunk00387)) (.fork 388 (.one 388 Edges.chunk00388) (.one 390
    Edges.chunk00390)))) (.fork 1106 (.fork 394 (.fork 392 (.fork 391 (.one 391 Edges.chunk00391) (.one 392
    Edges.chunk00392)) (.one 394 Edges.chunk00394)) (.fork 398 (.fork 397 (.one 397 Edges.chunk00397) (.one 398
    Edges.chunk00398)) (.one 1106 Edges.chunk01106))) (.fork 1109 (.fork 1108 (.fork 1107 (.one 1107
    Edges.chunk01107) (.one 1108 Edges.chunk01108)) (.one 1109 Edges.chunk01109)) (.fork 1110 (.one 1110
    Edges.chunk01110) (.one 1111 Edges.chunk01111)))))
  gauge := ChunkTree.get (.one 277 Gauges.chunk00277)
  start := ChunkTree.get (.fork 48 (.fork 47 (.fork 46 (.one 46 OutputStarts.chunk00046) (.one 47
    OutputStarts.chunk00047)) (.one 48 OutputStarts.chunk00048)) (.fork 138 (.fork 49 (.one 49
    OutputStarts.chunk00049) (.one 138 OutputStarts.chunk00138)) (.one 139 OutputStarts.chunk00139)))
  out := ChunkTree.get (.fork 5289 (.fork 5209 (.fork 5128 (.fork 5111 (.fork 5103 (.fork 5099 (.fork 5097
    (.fork 5096 (.fork 5095 (.one 5095 Outputs.chunk05095) (.one 5096 Outputs.chunk05096)) (.one 5097
    Outputs.chunk05097)) (.fork 5098 (.one 5098 Outputs.chunk05098) (.one 5099 Outputs.chunk05099))) (.fork 5101
    (.fork 5100 (.one 5100 Outputs.chunk05100) (.one 5101 Outputs.chunk05101)) (.fork 5102 (.one 5102
    Outputs.chunk05102) (.one 5103 Outputs.chunk05103)))) (.fork 5107 (.fork 5105 (.fork 5104 (.one 5104
    Outputs.chunk05104) (.one 5105 Outputs.chunk05105)) (.fork 5106 (.one 5106 Outputs.chunk05106) (.one 5107
    Outputs.chunk05107))) (.fork 5109 (.fork 5108 (.one 5108 Outputs.chunk05108) (.one 5109 Outputs.chunk05109))
    (.fork 5110 (.one 5110 Outputs.chunk05110) (.one 5111 Outputs.chunk05111))))) (.fork 5120 (.fork 5116 (.fork 5114
    (.fork 5113 (.fork 5112 (.one 5112 Outputs.chunk05112) (.one 5113 Outputs.chunk05113)) (.one 5114
    Outputs.chunk05114)) (.fork 5115 (.one 5115 Outputs.chunk05115) (.one 5116 Outputs.chunk05116))) (.fork 5118
    (.fork 5117 (.one 5117 Outputs.chunk05117) (.one 5118 Outputs.chunk05118)) (.fork 5119 (.one 5119
    Outputs.chunk05119) (.one 5120 Outputs.chunk05120)))) (.fork 5124 (.fork 5122 (.fork 5121 (.one 5121
    Outputs.chunk05121) (.one 5122 Outputs.chunk05122)) (.fork 5123 (.one 5123 Outputs.chunk05123) (.one 5124
    Outputs.chunk05124))) (.fork 5126 (.fork 5125 (.one 5125 Outputs.chunk05125) (.one 5126 Outputs.chunk05126))
    (.fork 5127 (.one 5127 Outputs.chunk05127) (.one 5128 Outputs.chunk05128)))))) (.fork 5193 (.fork 5137
    (.fork 5133 (.fork 5131 (.fork 5130 (.fork 5129 (.one 5129 Outputs.chunk05129) (.one 5130 Outputs.chunk05130))
    (.one 5131 Outputs.chunk05131)) (.fork 5132 (.one 5132 Outputs.chunk05132) (.one 5133 Outputs.chunk05133)))
    (.fork 5135 (.fork 5134 (.one 5134 Outputs.chunk05134) (.one 5135 Outputs.chunk05135)) (.fork 5136 (.one 5136
    Outputs.chunk05136) (.one 5137 Outputs.chunk05137)))) (.fork 5141 (.fork 5139 (.fork 5138 (.one 5138
    Outputs.chunk05138) (.one 5139 Outputs.chunk05139)) (.fork 5140 (.one 5140 Outputs.chunk05140) (.one 5141
    Outputs.chunk05141))) (.fork 5143 (.fork 5142 (.one 5142 Outputs.chunk05142) (.one 5143 Outputs.chunk05143))
    (.fork 5192 (.one 5192 Outputs.chunk05192) (.one 5193 Outputs.chunk05193))))) (.fork 5201 (.fork 5197 (.fork 5195
    (.fork 5194 (.one 5194 Outputs.chunk05194) (.one 5195 Outputs.chunk05195)) (.fork 5196 (.one 5196
    Outputs.chunk05196) (.one 5197 Outputs.chunk05197))) (.fork 5199 (.fork 5198 (.one 5198 Outputs.chunk05198)
    (.one 5199 Outputs.chunk05199)) (.fork 5200 (.one 5200 Outputs.chunk05200) (.one 5201 Outputs.chunk05201))))
    (.fork 5205 (.fork 5203 (.fork 5202 (.one 5202 Outputs.chunk05202) (.one 5203 Outputs.chunk05203)) (.fork 5204
    (.one 5204 Outputs.chunk05204) (.one 5205 Outputs.chunk05205))) (.fork 5207 (.fork 5206 (.one 5206
    Outputs.chunk05206) (.one 5207 Outputs.chunk05207)) (.fork 5208 (.one 5208 Outputs.chunk05208) (.one 5209
    Outputs.chunk05209))))))) (.fork 5243 (.fork 5226 (.fork 5218 (.fork 5214 (.fork 5212 (.fork 5211 (.fork 5210
    (.one 5210 Outputs.chunk05210) (.one 5211 Outputs.chunk05211)) (.one 5212 Outputs.chunk05212)) (.fork 5213
    (.one 5213 Outputs.chunk05213) (.one 5214 Outputs.chunk05214))) (.fork 5216 (.fork 5215 (.one 5215
    Outputs.chunk05215) (.one 5216 Outputs.chunk05216)) (.fork 5217 (.one 5217 Outputs.chunk05217) (.one 5218
    Outputs.chunk05218)))) (.fork 5222 (.fork 5220 (.fork 5219 (.one 5219 Outputs.chunk05219) (.one 5220
    Outputs.chunk05220)) (.fork 5221 (.one 5221 Outputs.chunk05221) (.one 5222 Outputs.chunk05222))) (.fork 5224
    (.fork 5223 (.one 5223 Outputs.chunk05223) (.one 5224 Outputs.chunk05224)) (.fork 5225 (.one 5225
    Outputs.chunk05225) (.one 5226 Outputs.chunk05226))))) (.fork 5235 (.fork 5231 (.fork 5229 (.fork 5228
    (.fork 5227 (.one 5227 Outputs.chunk05227) (.one 5228 Outputs.chunk05228)) (.one 5229 Outputs.chunk05229))
    (.fork 5230 (.one 5230 Outputs.chunk05230) (.one 5231 Outputs.chunk05231))) (.fork 5233 (.fork 5232 (.one 5232
    Outputs.chunk05232) (.one 5233 Outputs.chunk05233)) (.fork 5234 (.one 5234 Outputs.chunk05234) (.one 5235
    Outputs.chunk05235)))) (.fork 5239 (.fork 5237 (.fork 5236 (.one 5236 Outputs.chunk05236) (.one 5237
    Outputs.chunk05237)) (.fork 5238 (.one 5238 Outputs.chunk05238) (.one 5239 Outputs.chunk05239))) (.fork 5241
    (.fork 5240 (.one 5240 Outputs.chunk05240) (.one 5241 Outputs.chunk05241)) (.fork 5242 (.one 5242
    Outputs.chunk05242) (.one 5243 Outputs.chunk05243)))))) (.fork 5273 (.fork 5263 (.fork 5257 (.fork 5253
    (.fork 5252 (.fork 5244 (.one 5244 Outputs.chunk05244) (.one 5252 Outputs.chunk05252)) (.one 5253
    Outputs.chunk05253)) (.fork 5256 (.one 5256 Outputs.chunk05256) (.one 5257 Outputs.chunk05257))) (.fork 5259
    (.fork 5258 (.one 5258 Outputs.chunk05258) (.one 5259 Outputs.chunk05259)) (.fork 5262 (.one 5262
    Outputs.chunk05262) (.one 5263 Outputs.chunk05263)))) (.fork 5269 (.fork 5267 (.fork 5266 (.one 5266
    Outputs.chunk05266) (.one 5267 Outputs.chunk05267)) (.fork 5268 (.one 5268 Outputs.chunk05268) (.one 5269
    Outputs.chunk05269))) (.fork 5271 (.fork 5270 (.one 5270 Outputs.chunk05270) (.one 5271 Outputs.chunk05271))
    (.fork 5272 (.one 5272 Outputs.chunk05272) (.one 5273 Outputs.chunk05273))))) (.fork 5281 (.fork 5277 (.fork 5275
    (.fork 5274 (.one 5274 Outputs.chunk05274) (.one 5275 Outputs.chunk05275)) (.fork 5276 (.one 5276
    Outputs.chunk05276) (.one 5277 Outputs.chunk05277))) (.fork 5279 (.fork 5278 (.one 5278 Outputs.chunk05278)
    (.one 5279 Outputs.chunk05279)) (.fork 5280 (.one 5280 Outputs.chunk05280) (.one 5281 Outputs.chunk05281))))
    (.fork 5285 (.fork 5283 (.fork 5282 (.one 5282 Outputs.chunk05282) (.one 5283 Outputs.chunk05283)) (.fork 5284
    (.one 5284 Outputs.chunk05284) (.one 5285 Outputs.chunk05285))) (.fork 5287 (.fork 5286 (.one 5286
    Outputs.chunk05286) (.one 5287 Outputs.chunk05287)) (.fork 5288 (.one 5288 Outputs.chunk05288) (.one 5289
    Outputs.chunk05289)))))))) (.fork 5382 (.fork 5329 (.fork 5312 (.fork 5298 (.fork 5294 (.fork 5292 (.fork 5291
    (.fork 5290 (.one 5290 Outputs.chunk05290) (.one 5291 Outputs.chunk05291)) (.one 5292 Outputs.chunk05292))
    (.fork 5293 (.one 5293 Outputs.chunk05293) (.one 5294 Outputs.chunk05294))) (.fork 5296 (.fork 5295 (.one 5295
    Outputs.chunk05295) (.one 5296 Outputs.chunk05296)) (.fork 5297 (.one 5297 Outputs.chunk05297) (.one 5298
    Outputs.chunk05298)))) (.fork 5302 (.fork 5300 (.fork 5299 (.one 5299 Outputs.chunk05299) (.one 5300
    Outputs.chunk05300)) (.fork 5301 (.one 5301 Outputs.chunk05301) (.one 5302 Outputs.chunk05302))) (.fork 5310
    (.fork 5309 (.one 5309 Outputs.chunk05309) (.one 5310 Outputs.chunk05310)) (.fork 5311 (.one 5311
    Outputs.chunk05311) (.one 5312 Outputs.chunk05312))))) (.fork 5321 (.fork 5317 (.fork 5315 (.fork 5314
    (.fork 5313 (.one 5313 Outputs.chunk05313) (.one 5314 Outputs.chunk05314)) (.one 5315 Outputs.chunk05315))
    (.fork 5316 (.one 5316 Outputs.chunk05316) (.one 5317 Outputs.chunk05317))) (.fork 5319 (.fork 5318 (.one 5318
    Outputs.chunk05318) (.one 5319 Outputs.chunk05319)) (.fork 5320 (.one 5320 Outputs.chunk05320) (.one 5321
    Outputs.chunk05321)))) (.fork 5325 (.fork 5323 (.fork 5322 (.one 5322 Outputs.chunk05322) (.one 5323
    Outputs.chunk05323)) (.fork 5324 (.one 5324 Outputs.chunk05324) (.one 5325 Outputs.chunk05325))) (.fork 5327
    (.fork 5326 (.one 5326 Outputs.chunk05326) (.one 5327 Outputs.chunk05327)) (.fork 5328 (.one 5328
    Outputs.chunk05328) (.one 5329 Outputs.chunk05329)))))) (.fork 5351 (.fork 5338 (.fork 5334 (.fork 5332
    (.fork 5331 (.fork 5330 (.one 5330 Outputs.chunk05330) (.one 5331 Outputs.chunk05331)) (.one 5332
    Outputs.chunk05332)) (.fork 5333 (.one 5333 Outputs.chunk05333) (.one 5334 Outputs.chunk05334))) (.fork 5336
    (.fork 5335 (.one 5335 Outputs.chunk05335) (.one 5336 Outputs.chunk05336)) (.fork 5337 (.one 5337
    Outputs.chunk05337) (.one 5338 Outputs.chunk05338)))) (.fork 5347 (.fork 5340 (.fork 5339 (.one 5339
    Outputs.chunk05339) (.one 5340 Outputs.chunk05340)) (.fork 5341 (.one 5341 Outputs.chunk05341) (.one 5347
    Outputs.chunk05347))) (.fork 5349 (.fork 5348 (.one 5348 Outputs.chunk05348) (.one 5349 Outputs.chunk05349))
    (.fork 5350 (.one 5350 Outputs.chunk05350) (.one 5351 Outputs.chunk05351))))) (.fork 5359 (.fork 5355 (.fork 5353
    (.fork 5352 (.one 5352 Outputs.chunk05352) (.one 5353 Outputs.chunk05353)) (.fork 5354 (.one 5354
    Outputs.chunk05354) (.one 5355 Outputs.chunk05355))) (.fork 5357 (.fork 5356 (.one 5356 Outputs.chunk05356)
    (.one 5357 Outputs.chunk05357)) (.fork 5358 (.one 5358 Outputs.chunk05358) (.one 5359 Outputs.chunk05359))))
    (.fork 5369 (.fork 5361 (.fork 5360 (.one 5360 Outputs.chunk05360) (.one 5361 Outputs.chunk05361)) (.fork 5362
    (.one 5362 Outputs.chunk05362) (.one 5369 Outputs.chunk05369))) (.fork 5371 (.fork 5370 (.one 5370
    Outputs.chunk05370) (.one 5371 Outputs.chunk05371)) (.fork 5372 (.one 5372 Outputs.chunk05372) (.one 5382
    Outputs.chunk05382))))))) (.fork 13393 (.fork 5411 (.fork 5403 (.fork 5387 (.fork 5385 (.fork 5384 (.fork 5383
    (.one 5383 Outputs.chunk05383) (.one 5384 Outputs.chunk05384)) (.one 5385 Outputs.chunk05385)) (.fork 5386
    (.one 5386 Outputs.chunk05386) (.one 5387 Outputs.chunk05387))) (.fork 5389 (.fork 5388 (.one 5388
    Outputs.chunk05388) (.one 5389 Outputs.chunk05389)) (.fork 5402 (.one 5402 Outputs.chunk05402) (.one 5403
    Outputs.chunk05403)))) (.fork 5407 (.fork 5405 (.fork 5404 (.one 5404 Outputs.chunk05404) (.one 5405
    Outputs.chunk05405)) (.fork 5406 (.one 5406 Outputs.chunk05406) (.one 5407 Outputs.chunk05407))) (.fork 5409
    (.fork 5408 (.one 5408 Outputs.chunk05408) (.one 5409 Outputs.chunk05409)) (.fork 5410 (.one 5410
    Outputs.chunk05410) (.one 5411 Outputs.chunk05411))))) (.fork 13384 (.fork 5416 (.fork 5414 (.fork 5413
    (.fork 5412 (.one 5412 Outputs.chunk05412) (.one 5413 Outputs.chunk05413)) (.one 5414 Outputs.chunk05414))
    (.fork 5415 (.one 5415 Outputs.chunk05415) (.one 5416 Outputs.chunk05416))) (.fork 5418 (.fork 5417 (.one 5417
    Outputs.chunk05417) (.one 5418 Outputs.chunk05418)) (.fork 13383 (.one 13383 Outputs.chunk13383) (.one 13384
    Outputs.chunk13384)))) (.fork 13389 (.fork 13386 (.fork 13385 (.one 13385 Outputs.chunk13385) (.one 13386
    Outputs.chunk13386)) (.fork 13387 (.one 13387 Outputs.chunk13387) (.one 13389 Outputs.chunk13389))) (.fork 13391
    (.fork 13390 (.one 13390 Outputs.chunk13390) (.one 13391 Outputs.chunk13391)) (.fork 13392 (.one 13392
    Outputs.chunk13392) (.one 13393 Outputs.chunk13393)))))) (.fork 13411 (.fork 13403 (.fork 13399 (.fork 13397
    (.fork 13396 (.fork 13395 (.one 13395 Outputs.chunk13395) (.one 13396 Outputs.chunk13396)) (.one 13397
    Outputs.chunk13397)) (.fork 13398 (.one 13398 Outputs.chunk13398) (.one 13399 Outputs.chunk13399))) (.fork 13401
    (.fork 13400 (.one 13400 Outputs.chunk13400) (.one 13401 Outputs.chunk13401)) (.fork 13402 (.one 13402
    Outputs.chunk13402) (.one 13403 Outputs.chunk13403)))) (.fork 13407 (.fork 13405 (.fork 13404 (.one 13404
    Outputs.chunk13404) (.one 13405 Outputs.chunk13405)) (.fork 13406 (.one 13406 Outputs.chunk13406) (.one 13407
    Outputs.chunk13407))) (.fork 13409 (.fork 13408 (.one 13408 Outputs.chunk13408) (.one 13409 Outputs.chunk13409))
    (.fork 13410 (.one 13410 Outputs.chunk13410) (.one 13411 Outputs.chunk13411))))) (.fork 13419 (.fork 13415
    (.fork 13413 (.fork 13412 (.one 13412 Outputs.chunk13412) (.one 13413 Outputs.chunk13413)) (.fork 13414
    (.one 13414 Outputs.chunk13414) (.one 13415 Outputs.chunk13415))) (.fork 13417 (.fork 13416 (.one 13416
    Outputs.chunk13416) (.one 13417 Outputs.chunk13417)) (.fork 13418 (.one 13418 Outputs.chunk13418) (.one 13419
    Outputs.chunk13419)))) (.fork 13423 (.fork 13421 (.fork 13420 (.one 13420 Outputs.chunk13420) (.one 13421
    Outputs.chunk13421)) (.fork 13422 (.one 13422 Outputs.chunk13422) (.one 13423 Outputs.chunk13423))) (.fork 13425
    (.fork 13424 (.one 13424 Outputs.chunk13424) (.one 13425 Outputs.chunk13425)) (.fork 13426 (.one 13426
    Outputs.chunk13426) (.one 13427 Outputs.chunk13427)))))))))
  cstart := ChunkTree.get (.fork 49 (.fork 48 (.one 48 CopyStarts.chunk00048) (.one 49 CopyStarts.chunk00049))
    (.fork 138 (.one 138 CopyStarts.chunk00138) (.one 139 CopyStarts.chunk00139)))
  copy := ChunkTree.get (.fork 439 (.fork 436 (.fork 434 (.fork 433 (.one 433 Copies.chunk00433) (.one 434
    Copies.chunk00434)) (.fork 435 (.one 435 Copies.chunk00435) (.one 436 Copies.chunk00436))) (.fork 438 (.fork 437
    (.one 437 Copies.chunk00437) (.one 438 Copies.chunk00438)) (.one 439 Copies.chunk00439))) (.fork 442 (.fork 441
    (.fork 440 (.one 440 Copies.chunk00440) (.one 441 Copies.chunk00441)) (.one 442 Copies.chunk00442)) (.fork 911
    (.fork 910 (.one 910 Copies.chunk00910) (.one 911 Copies.chunk00911)) (.one 912 Copies.chunk00912))))
  label := ChunkTree.get (.one 49 Labels.chunk00049)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 283648 to 283655. -/
theorem rows000 : run test 283648 8 = true := by decide +kernel
/-- Rows 283656 to 283663. -/
theorem rows001 : run test 283656 8 = true := by decide +kernel
/-- Rows 283664 to 283671. -/
theorem rows002 : run test 283664 8 = true := by decide +kernel
/-- Rows 283672 to 283679. -/
theorem rows003 : run test 283672 8 = true := by decide +kernel
/-- Rows 283680 to 283687. -/
theorem rows004 : run test 283680 8 = true := by decide +kernel
/-- Rows 283688 to 283695. -/
theorem rows005 : run test 283688 8 = true := by decide +kernel
/-- Rows 283696 to 283703. -/
theorem rows006 : run test 283696 8 = true := by decide +kernel
/-- Rows 283704 to 283711. -/
theorem rows007 : run test 283704 8 = true := by decide +kernel
/-- Rows 283712 to 283719. -/
theorem rows008 : run test 283712 8 = true := by decide +kernel
/-- Rows 283720 to 283727. -/
theorem rows009 : run test 283720 8 = true := by decide +kernel
/-- Rows 283728 to 283735. -/
theorem rows010 : run test 283728 8 = true := by decide +kernel
/-- Rows 283736 to 283743. -/
theorem rows011 : run test 283736 8 = true := by decide +kernel
/-- Rows 283744 to 283751. -/
theorem rows012 : run test 283744 8 = true := by decide +kernel
/-- Rows 283752 to 283759. -/
theorem rows013 : run test 283752 8 = true := by decide +kernel
/-- Rows 283760 to 283767. -/
theorem rows014 : run test 283760 8 = true := by decide +kernel
/-- Rows 283768 to 283775. -/
theorem rows015 : run test 283768 8 = true := by decide +kernel
/-- Rows 283776 to 283783. -/
theorem rows016 : run test 283776 8 = true := by decide +kernel
/-- Rows 283784 to 283791. -/
theorem rows017 : run test 283784 8 = true := by decide +kernel
/-- Rows 283792 to 283799. -/
theorem rows018 : run test 283792 8 = true := by decide +kernel
/-- Rows 283800 to 283807. -/
theorem rows019 : run test 283800 8 = true := by decide +kernel
/-- Rows 283808 to 283815. -/
theorem rows020 : run test 283808 8 = true := by decide +kernel
/-- Rows 283816 to 283823. -/
theorem rows021 : run test 283816 8 = true := by decide +kernel
/-- Rows 283824 to 283831. -/
theorem rows022 : run test 283824 8 = true := by decide +kernel
/-- Rows 283832 to 283839. -/
theorem rows023 : run test 283832 8 = true := by decide +kernel
/-- Rows 283840 to 283847. -/
theorem rows024 : run test 283840 8 = true := by decide +kernel
/-- Rows 283848 to 283855. -/
theorem rows025 : run test 283848 8 = true := by decide +kernel
/-- Rows 283856 to 283863. -/
theorem rows026 : run test 283856 8 = true := by decide +kernel
/-- Rows 283864 to 283871. -/
theorem rows027 : run test 283864 8 = true := by decide +kernel
/-- Rows 283872 to 283879. -/
theorem rows028 : run test 283872 8 = true := by decide +kernel
/-- Rows 283880 to 283887. -/
theorem rows029 : run test 283880 8 = true := by decide +kernel
/-- Rows 283888 to 283895. -/
theorem rows030 : run test 283888 8 = true := by decide +kernel
/-- Rows 283896 to 283903. -/
theorem rows031 : run test 283896 8 = true := by decide +kernel
/-- Rows 283904 to 283911. -/
theorem rows032 : run test 283904 8 = true := by decide +kernel
/-- Rows 283912 to 283919. -/
theorem rows033 : run test 283912 8 = true := by decide +kernel
/-- Rows 283920 to 283927. -/
theorem rows034 : run test 283920 8 = true := by decide +kernel
/-- Rows 283928 to 283935. -/
theorem rows035 : run test 283928 8 = true := by decide +kernel
/-- Rows 283936 to 283943. -/
theorem rows036 : run test 283936 8 = true := by decide +kernel
/-- Rows 283944 to 283951. -/
theorem rows037 : run test 283944 8 = true := by decide +kernel
/-- Rows 283952 to 283959. -/
theorem rows038 : run test 283952 8 = true := by decide +kernel
/-- Rows 283960 to 283967. -/
theorem rows039 : run test 283960 8 = true := by decide +kernel
/-- Rows 283968 to 283975. -/
theorem rows040 : run test 283968 8 = true := by decide +kernel
/-- Rows 283976 to 283983. -/
theorem rows041 : run test 283976 8 = true := by decide +kernel
/-- Rows 283984 to 283991. -/
theorem rows042 : run test 283984 8 = true := by decide +kernel
/-- Rows 283992 to 283999. -/
theorem rows043 : run test 283992 8 = true := by decide +kernel
/-- Rows 284000 to 284007. -/
theorem rows044 : run test 284000 8 = true := by decide +kernel
/-- Rows 284008 to 284015. -/
theorem rows045 : run test 284008 8 = true := by decide +kernel
/-- Rows 284016 to 284023. -/
theorem rows046 : run test 284016 8 = true := by decide +kernel
/-- Rows 284024 to 284031. -/
theorem rows047 : run test 284024 8 = true := by decide +kernel
/-- Rows 284032 to 284039. -/
theorem rows048 : run test 284032 8 = true := by decide +kernel
/-- Rows 284040 to 284047. -/
theorem rows049 : run test 284040 8 = true := by decide +kernel
/-- Rows 284048 to 284055. -/
theorem rows050 : run test 284048 8 = true := by decide +kernel
/-- Rows 284056 to 284063. -/
theorem rows051 : run test 284056 8 = true := by decide +kernel
/-- Rows 284064 to 284071. -/
theorem rows052 : run test 284064 8 = true := by decide +kernel
/-- Rows 284072 to 284079. -/
theorem rows053 : run test 284072 8 = true := by decide +kernel
/-- Rows 284080 to 284087. -/
theorem rows054 : run test 284080 8 = true := by decide +kernel
/-- Rows 284088 to 284095. -/
theorem rows055 : run test 284088 8 = true := by decide +kernel
/-- Rows 284096 to 284103. -/
theorem rows056 : run test 284096 8 = true := by decide +kernel
/-- Rows 284104 to 284111. -/
theorem rows057 : run test 284104 8 = true := by decide +kernel
/-- Rows 284112 to 284119. -/
theorem rows058 : run test 284112 8 = true := by decide +kernel
/-- Rows 284120 to 284127. -/
theorem rows059 : run test 284120 8 = true := by decide +kernel
/-- Rows 284128 to 284135. -/
theorem rows060 : run test 284128 8 = true := by decide +kernel
/-- Rows 284136 to 284143. -/
theorem rows061 : run test 284136 8 = true := by decide +kernel
/-- Rows 284144 to 284151. -/
theorem rows062 : run test 284144 8 = true := by decide +kernel
/-- Rows 284152 to 284159. -/
theorem rows063 : run test 284152 8 = true := by decide +kernel
/-- Rows 284160 to 284167. -/
theorem rows064 : run test 284160 8 = true := by decide +kernel
/-- Rows 284168 to 284175. -/
theorem rows065 : run test 284168 8 = true := by decide +kernel
/-- Rows 284176 to 284183. -/
theorem rows066 : run test 284176 8 = true := by decide +kernel
/-- Rows 284184 to 284191. -/
theorem rows067 : run test 284184 8 = true := by decide +kernel
/-- Rows 284192 to 284199. -/
theorem rows068 : run test 284192 8 = true := by decide +kernel
/-- Rows 284200 to 284207. -/
theorem rows069 : run test 284200 8 = true := by decide +kernel
/-- Rows 284208 to 284215. -/
theorem rows070 : run test 284208 8 = true := by decide +kernel
/-- Rows 284216 to 284223. -/
theorem rows071 : run test 284216 8 = true := by decide +kernel
/-- Rows 284224 to 284231. -/
theorem rows072 : run test 284224 8 = true := by decide +kernel
/-- Rows 284232 to 284239. -/
theorem rows073 : run test 284232 8 = true := by decide +kernel
/-- Rows 284240 to 284247. -/
theorem rows074 : run test 284240 8 = true := by decide +kernel
/-- Rows 284248 to 284255. -/
theorem rows075 : run test 284248 8 = true := by decide +kernel
/-- Rows 284256 to 284263. -/
theorem rows076 : run test 284256 8 = true := by decide +kernel
/-- Rows 284264 to 284271. -/
theorem rows077 : run test 284264 8 = true := by decide +kernel
/-- Rows 284272 to 284279. -/
theorem rows078 : run test 284272 8 = true := by decide +kernel
/-- Rows 284280 to 284287. -/
theorem rows079 : run test 284280 8 = true := by decide +kernel
/-- Rows 284288 to 284295. -/
theorem rows080 : run test 284288 8 = true := by decide +kernel
/-- Rows 284296 to 284303. -/
theorem rows081 : run test 284296 8 = true := by decide +kernel
/-- Rows 284304 to 284311. -/
theorem rows082 : run test 284304 8 = true := by decide +kernel
/-- Rows 284312 to 284319. -/
theorem rows083 : run test 284312 8 = true := by decide +kernel
/-- Rows 284320 to 284327. -/
theorem rows084 : run test 284320 8 = true := by decide +kernel
/-- Rows 284328 to 284335. -/
theorem rows085 : run test 284328 8 = true := by decide +kernel
/-- Rows 284336 to 284343. -/
theorem rows086 : run test 284336 8 = true := by decide +kernel
/-- Rows 284344 to 284351. -/
theorem rows087 : run test 284344 8 = true := by decide +kernel
/-- Rows 284352 to 284359. -/
theorem rows088 : run test 284352 8 = true := by decide +kernel
/-- Rows 284360 to 284367. -/
theorem rows089 : run test 284360 8 = true := by decide +kernel
/-- Rows 284368 to 284375. -/
theorem rows090 : run test 284368 8 = true := by decide +kernel
/-- Rows 284376 to 284383. -/
theorem rows091 : run test 284376 8 = true := by decide +kernel
/-- Rows 284384 to 284391. -/
theorem rows092 : run test 284384 8 = true := by decide +kernel
/-- Rows 284392 to 284399. -/
theorem rows093 : run test 284392 8 = true := by decide +kernel
/-- Rows 284400 to 284407. -/
theorem rows094 : run test 284400 8 = true := by decide +kernel
/-- Rows 284408 to 284415. -/
theorem rows095 : run test 284408 8 = true := by decide +kernel
/-- Rows 284416 to 284423. -/
theorem rows096 : run test 284416 8 = true := by decide +kernel
/-- Rows 284424 to 284431. -/
theorem rows097 : run test 284424 8 = true := by decide +kernel
/-- Rows 284432 to 284439. -/
theorem rows098 : run test 284432 8 = true := by decide +kernel
/-- Rows 284440 to 284447. -/
theorem rows099 : run test 284440 8 = true := by decide +kernel
/-- Rows 284448 to 284455. -/
theorem rows100 : run test 284448 8 = true := by decide +kernel
/-- Rows 284456 to 284463. -/
theorem rows101 : run test 284456 8 = true := by decide +kernel
/-- Rows 284464 to 284471. -/
theorem rows102 : run test 284464 8 = true := by decide +kernel
/-- Rows 284472 to 284479. -/
theorem rows103 : run test 284472 8 = true := by decide +kernel
/-- Rows 284480 to 284487. -/
theorem rows104 : run test 284480 8 = true := by decide +kernel
/-- Rows 284488 to 284495. -/
theorem rows105 : run test 284488 8 = true := by decide +kernel
/-- Rows 284496 to 284503. -/
theorem rows106 : run test 284496 8 = true := by decide +kernel
/-- Rows 284504 to 284511. -/
theorem rows107 : run test 284504 8 = true := by decide +kernel
/-- Rows 284512 to 284519. -/
theorem rows108 : run test 284512 8 = true := by decide +kernel
/-- Rows 284520 to 284527. -/
theorem rows109 : run test 284520 8 = true := by decide +kernel
/-- Rows 284528 to 284535. -/
theorem rows110 : run test 284528 8 = true := by decide +kernel
/-- Rows 284536 to 284543. -/
theorem rows111 : run test 284536 8 = true := by decide +kernel
/-- Rows 284544 to 284551. -/
theorem rows112 : run test 284544 8 = true := by decide +kernel
/-- Rows 284552 to 284559. -/
theorem rows113 : run test 284552 8 = true := by decide +kernel
/-- Rows 284560 to 284567. -/
theorem rows114 : run test 284560 8 = true := by decide +kernel
/-- Rows 284568 to 284575. -/
theorem rows115 : run test 284568 8 = true := by decide +kernel
/-- Rows 284576 to 284583. -/
theorem rows116 : run test 284576 8 = true := by decide +kernel
/-- Rows 284584 to 284591. -/
theorem rows117 : run test 284584 8 = true := by decide +kernel
/-- Rows 284592 to 284599. -/
theorem rows118 : run test 284592 8 = true := by decide +kernel
/-- Rows 284600 to 284607. -/
theorem rows119 : run test 284600 8 = true := by decide +kernel
/-- Rows 284608 to 284615. -/
theorem rows120 : run test 284608 8 = true := by decide +kernel
/-- Rows 284616 to 284623. -/
theorem rows121 : run test 284616 8 = true := by decide +kernel
/-- Rows 284624 to 284631. -/
theorem rows122 : run test 284624 8 = true := by decide +kernel
/-- Rows 284632 to 284639. -/
theorem rows123 : run test 284632 8 = true := by decide +kernel
/-- Rows 284640 to 284647. -/
theorem rows124 : run test 284640 8 = true := by decide +kernel
/-- Rows 284648 to 284655. -/
theorem rows125 : run test 284648 8 = true := by decide +kernel
/-- Rows 284656 to 284663. -/
theorem rows126 : run test 284656 8 = true := by decide +kernel
/-- Rows 284664 to 284671. -/
theorem rows127 : run test 284664 8 = true := by decide +kernel

/-- Rows 283648 to 283775 pass. -/
theorem upto0016 : Upto test 283648 128 :=
  Upto.nil (p := test) (a := 283648) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 283648 to 283903 pass. -/
theorem upto0032 : Upto test 283648 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 283648 to 284031 pass. -/
theorem upto0048 : Upto test 283648 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 283648 to 284159 pass. -/
theorem upto0064 : Upto test 283648 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 283648 to 284287 pass. -/
theorem upto0080 : Upto test 283648 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 283648 to 284415 pass. -/
theorem upto0096 : Upto test 283648 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 283648 to 284543 pass. -/
theorem upto0112 : Upto test 283648 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 283648 to 284671 pass. -/
theorem rows : Upto test 283648 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part277
