import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part065
import Growth1324.Upper.Data.Rows.Outputs.Part067
import Growth1324.Upper.Data.Rows.Outputs.Part068
import Growth1324.Upper.Data.Rows.Outputs.Part069

/-! Rows 101376 to 102399 of the row test, window 99 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part099` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part099
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[369,370,383,384,385,386,387,388,390,391,392,394,395,396,397,398,399],
    [99],[46,47,48,49,50],[5094,5095,5096,5097,5098,5099,5100,5101,5102,5103,5104,5105,5106,5107,5108,5109,5110,5111,
    5112,5113,5114,5115,5116,5117,5118,5119,5120,5121,5122,5123,5124,5125,5126,5127,5128,5129,5130,5131,5132,5133,
    5134,5135,5136,5137,5138,5139,5140,5141,5142,5143,5236,5237,5238,5239,5240,5241,5242,5243,5244,5252,5253,5254,
    5255,5256,5257,5258,5259,5261,5262,5263,5264,5265,5266,5267,5268,5269,5270,5271,5272,5273,5274,5275,5276,5277,
    5278,5279,5280,5281,5282,5283,5284,5285,5286,5287,5288,5289,5290,5291,5292,5293,5294,5295,5296,5297,5298,5299,
    5300,5301,5302,5309,5310,5311,5312,5313,5314,5315,5316,5317,5318,5319,5320,5321,5322,5323,5324,5325,5336,5337,
    5338,5339,5340,5341,5354,5355,5357,5358,5359,5360,5361,5362,5363,5372,5373,5374,5375,5376,5384,5385,5386,5387,
    5388,5389,5390,5391,5392,5393,5394,5395,5396,5397,5398,5399,5400,5401,5402,5403,5404,5405,5406,5407,5408,5409,
    5410,5411,5412,5413,5414,5415,5416,5417,5418,5419,5420,5421,5422,5423,5424,5425,5426,5427,5428,5429],[48,49,50],
    [433,434,435,436,437,438,439,440,441,442],[8],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 390 (.fork 385 (.fork 383 (.fork 370 (.fork 369 (.one 369 Edges.chunk00369) (.one 370
    Edges.chunk00370)) (.one 383 Edges.chunk00383)) (.fork 384 (.one 384 Edges.chunk00384) (.one 385
    Edges.chunk00385))) (.fork 387 (.fork 386 (.one 386 Edges.chunk00386) (.one 387 Edges.chunk00387)) (.fork 388
    (.one 388 Edges.chunk00388) (.one 390 Edges.chunk00390)))) (.fork 395 (.fork 392 (.fork 391 (.one 391
    Edges.chunk00391) (.one 392 Edges.chunk00392)) (.fork 394 (.one 394 Edges.chunk00394) (.one 395
    Edges.chunk00395))) (.fork 397 (.fork 396 (.one 396 Edges.chunk00396) (.one 397 Edges.chunk00397)) (.fork 398
    (.one 398 Edges.chunk00398) (.one 399 Edges.chunk00399)))))
  gauge := ChunkTree.get (.one 99 Gauges.chunk00099)
  start := ChunkTree.get (.fork 48 (.fork 47 (.fork 46 (.one 46 OutputStarts.chunk00046) (.one 47
    OutputStarts.chunk00047)) (.one 48 OutputStarts.chunk00048)) (.fork 49 (.one 49 OutputStarts.chunk00049) (.one 50
    OutputStarts.chunk00050)))
  out := ChunkTree.get (.fork 5289 (.fork 5141 (.fork 5117 (.fork 5105 (.fork 5099 (.fork 5096 (.fork 5095
    (.fork 5094 (.one 5094 Outputs.chunk05094) (.one 5095 Outputs.chunk05095)) (.one 5096 Outputs.chunk05096))
    (.fork 5098 (.fork 5097 (.one 5097 Outputs.chunk05097) (.one 5098 Outputs.chunk05098)) (.one 5099
    Outputs.chunk05099))) (.fork 5102 (.fork 5101 (.fork 5100 (.one 5100 Outputs.chunk05100) (.one 5101
    Outputs.chunk05101)) (.one 5102 Outputs.chunk05102)) (.fork 5104 (.fork 5103 (.one 5103 Outputs.chunk05103)
    (.one 5104 Outputs.chunk05104)) (.one 5105 Outputs.chunk05105)))) (.fork 5111 (.fork 5108 (.fork 5107 (.fork 5106
    (.one 5106 Outputs.chunk05106) (.one 5107 Outputs.chunk05107)) (.one 5108 Outputs.chunk05108)) (.fork 5110
    (.fork 5109 (.one 5109 Outputs.chunk05109) (.one 5110 Outputs.chunk05110)) (.one 5111 Outputs.chunk05111)))
    (.fork 5114 (.fork 5113 (.fork 5112 (.one 5112 Outputs.chunk05112) (.one 5113 Outputs.chunk05113)) (.one 5114
    Outputs.chunk05114)) (.fork 5116 (.fork 5115 (.one 5115 Outputs.chunk05115) (.one 5116 Outputs.chunk05116))
    (.one 5117 Outputs.chunk05117))))) (.fork 5129 (.fork 5123 (.fork 5120 (.fork 5119 (.fork 5118 (.one 5118
    Outputs.chunk05118) (.one 5119 Outputs.chunk05119)) (.one 5120 Outputs.chunk05120)) (.fork 5122 (.fork 5121
    (.one 5121 Outputs.chunk05121) (.one 5122 Outputs.chunk05122)) (.one 5123 Outputs.chunk05123))) (.fork 5126
    (.fork 5125 (.fork 5124 (.one 5124 Outputs.chunk05124) (.one 5125 Outputs.chunk05125)) (.one 5126
    Outputs.chunk05126)) (.fork 5128 (.fork 5127 (.one 5127 Outputs.chunk05127) (.one 5128 Outputs.chunk05128))
    (.one 5129 Outputs.chunk05129)))) (.fork 5135 (.fork 5132 (.fork 5131 (.fork 5130 (.one 5130 Outputs.chunk05130)
    (.one 5131 Outputs.chunk05131)) (.one 5132 Outputs.chunk05132)) (.fork 5134 (.fork 5133 (.one 5133
    Outputs.chunk05133) (.one 5134 Outputs.chunk05134)) (.one 5135 Outputs.chunk05135))) (.fork 5138 (.fork 5137
    (.fork 5136 (.one 5136 Outputs.chunk05136) (.one 5137 Outputs.chunk05137)) (.one 5138 Outputs.chunk05138))
    (.fork 5140 (.fork 5139 (.one 5139 Outputs.chunk05139) (.one 5140 Outputs.chunk05140)) (.one 5141
    Outputs.chunk05141)))))) (.fork 5265 (.fork 5252 (.fork 5239 (.fork 5236 (.fork 5143 (.fork 5142 (.one 5142
    Outputs.chunk05142) (.one 5143 Outputs.chunk05143)) (.one 5236 Outputs.chunk05236)) (.fork 5238 (.fork 5237
    (.one 5237 Outputs.chunk05237) (.one 5238 Outputs.chunk05238)) (.one 5239 Outputs.chunk05239))) (.fork 5242
    (.fork 5241 (.fork 5240 (.one 5240 Outputs.chunk05240) (.one 5241 Outputs.chunk05241)) (.one 5242
    Outputs.chunk05242)) (.fork 5244 (.fork 5243 (.one 5243 Outputs.chunk05243) (.one 5244 Outputs.chunk05244))
    (.one 5252 Outputs.chunk05252)))) (.fork 5258 (.fork 5255 (.fork 5254 (.fork 5253 (.one 5253 Outputs.chunk05253)
    (.one 5254 Outputs.chunk05254)) (.one 5255 Outputs.chunk05255)) (.fork 5257 (.fork 5256 (.one 5256
    Outputs.chunk05256) (.one 5257 Outputs.chunk05257)) (.one 5258 Outputs.chunk05258))) (.fork 5262 (.fork 5261
    (.fork 5259 (.one 5259 Outputs.chunk05259) (.one 5261 Outputs.chunk05261)) (.one 5262 Outputs.chunk05262))
    (.fork 5264 (.fork 5263 (.one 5263 Outputs.chunk05263) (.one 5264 Outputs.chunk05264)) (.one 5265
    Outputs.chunk05265))))) (.fork 5277 (.fork 5271 (.fork 5268 (.fork 5267 (.fork 5266 (.one 5266
    Outputs.chunk05266) (.one 5267 Outputs.chunk05267)) (.one 5268 Outputs.chunk05268)) (.fork 5270 (.fork 5269
    (.one 5269 Outputs.chunk05269) (.one 5270 Outputs.chunk05270)) (.one 5271 Outputs.chunk05271))) (.fork 5274
    (.fork 5273 (.fork 5272 (.one 5272 Outputs.chunk05272) (.one 5273 Outputs.chunk05273)) (.one 5274
    Outputs.chunk05274)) (.fork 5276 (.fork 5275 (.one 5275 Outputs.chunk05275) (.one 5276 Outputs.chunk05276))
    (.one 5277 Outputs.chunk05277)))) (.fork 5283 (.fork 5280 (.fork 5279 (.fork 5278 (.one 5278 Outputs.chunk05278)
    (.one 5279 Outputs.chunk05279)) (.one 5280 Outputs.chunk05280)) (.fork 5282 (.fork 5281 (.one 5281
    Outputs.chunk05281) (.one 5282 Outputs.chunk05282)) (.one 5283 Outputs.chunk05283))) (.fork 5286 (.fork 5285
    (.fork 5284 (.one 5284 Outputs.chunk05284) (.one 5285 Outputs.chunk05285)) (.one 5286 Outputs.chunk05286))
    (.fork 5288 (.fork 5287 (.one 5287 Outputs.chunk05287) (.one 5288 Outputs.chunk05288)) (.one 5289
    Outputs.chunk05289))))))) (.fork 5374 (.fork 5319 (.fork 5301 (.fork 5295 (.fork 5292 (.fork 5291 (.fork 5290
    (.one 5290 Outputs.chunk05290) (.one 5291 Outputs.chunk05291)) (.one 5292 Outputs.chunk05292)) (.fork 5294
    (.fork 5293 (.one 5293 Outputs.chunk05293) (.one 5294 Outputs.chunk05294)) (.one 5295 Outputs.chunk05295)))
    (.fork 5298 (.fork 5297 (.fork 5296 (.one 5296 Outputs.chunk05296) (.one 5297 Outputs.chunk05297)) (.one 5298
    Outputs.chunk05298)) (.fork 5300 (.fork 5299 (.one 5299 Outputs.chunk05299) (.one 5300 Outputs.chunk05300))
    (.one 5301 Outputs.chunk05301)))) (.fork 5313 (.fork 5310 (.fork 5309 (.fork 5302 (.one 5302 Outputs.chunk05302)
    (.one 5309 Outputs.chunk05309)) (.one 5310 Outputs.chunk05310)) (.fork 5312 (.fork 5311 (.one 5311
    Outputs.chunk05311) (.one 5312 Outputs.chunk05312)) (.one 5313 Outputs.chunk05313))) (.fork 5316 (.fork 5315
    (.fork 5314 (.one 5314 Outputs.chunk05314) (.one 5315 Outputs.chunk05315)) (.one 5316 Outputs.chunk05316))
    (.fork 5318 (.fork 5317 (.one 5317 Outputs.chunk05317) (.one 5318 Outputs.chunk05318)) (.one 5319
    Outputs.chunk05319))))) (.fork 5341 (.fork 5325 (.fork 5322 (.fork 5321 (.fork 5320 (.one 5320
    Outputs.chunk05320) (.one 5321 Outputs.chunk05321)) (.one 5322 Outputs.chunk05322)) (.fork 5324 (.fork 5323
    (.one 5323 Outputs.chunk05323) (.one 5324 Outputs.chunk05324)) (.one 5325 Outputs.chunk05325))) (.fork 5338
    (.fork 5337 (.fork 5336 (.one 5336 Outputs.chunk05336) (.one 5337 Outputs.chunk05337)) (.one 5338
    Outputs.chunk05338)) (.fork 5340 (.fork 5339 (.one 5339 Outputs.chunk05339) (.one 5340 Outputs.chunk05340))
    (.one 5341 Outputs.chunk05341)))) (.fork 5360 (.fork 5357 (.fork 5355 (.fork 5354 (.one 5354 Outputs.chunk05354)
    (.one 5355 Outputs.chunk05355)) (.one 5357 Outputs.chunk05357)) (.fork 5359 (.fork 5358 (.one 5358
    Outputs.chunk05358) (.one 5359 Outputs.chunk05359)) (.one 5360 Outputs.chunk05360))) (.fork 5363 (.fork 5362
    (.fork 5361 (.one 5361 Outputs.chunk05361) (.one 5362 Outputs.chunk05362)) (.one 5363 Outputs.chunk05363))
    (.fork 5373 (.fork 5372 (.one 5372 Outputs.chunk05372) (.one 5373 Outputs.chunk05373)) (.one 5374
    Outputs.chunk05374)))))) (.fork 5405 (.fork 5393 (.fork 5387 (.fork 5384 (.fork 5376 (.fork 5375 (.one 5375
    Outputs.chunk05375) (.one 5376 Outputs.chunk05376)) (.one 5384 Outputs.chunk05384)) (.fork 5386 (.fork 5385
    (.one 5385 Outputs.chunk05385) (.one 5386 Outputs.chunk05386)) (.one 5387 Outputs.chunk05387))) (.fork 5390
    (.fork 5389 (.fork 5388 (.one 5388 Outputs.chunk05388) (.one 5389 Outputs.chunk05389)) (.one 5390
    Outputs.chunk05390)) (.fork 5392 (.fork 5391 (.one 5391 Outputs.chunk05391) (.one 5392 Outputs.chunk05392))
    (.one 5393 Outputs.chunk05393)))) (.fork 5399 (.fork 5396 (.fork 5395 (.fork 5394 (.one 5394 Outputs.chunk05394)
    (.one 5395 Outputs.chunk05395)) (.one 5396 Outputs.chunk05396)) (.fork 5398 (.fork 5397 (.one 5397
    Outputs.chunk05397) (.one 5398 Outputs.chunk05398)) (.one 5399 Outputs.chunk05399))) (.fork 5402 (.fork 5401
    (.fork 5400 (.one 5400 Outputs.chunk05400) (.one 5401 Outputs.chunk05401)) (.one 5402 Outputs.chunk05402))
    (.fork 5404 (.fork 5403 (.one 5403 Outputs.chunk05403) (.one 5404 Outputs.chunk05404)) (.one 5405
    Outputs.chunk05405))))) (.fork 5417 (.fork 5411 (.fork 5408 (.fork 5407 (.fork 5406 (.one 5406
    Outputs.chunk05406) (.one 5407 Outputs.chunk05407)) (.one 5408 Outputs.chunk05408)) (.fork 5410 (.fork 5409
    (.one 5409 Outputs.chunk05409) (.one 5410 Outputs.chunk05410)) (.one 5411 Outputs.chunk05411))) (.fork 5414
    (.fork 5413 (.fork 5412 (.one 5412 Outputs.chunk05412) (.one 5413 Outputs.chunk05413)) (.one 5414
    Outputs.chunk05414)) (.fork 5416 (.fork 5415 (.one 5415 Outputs.chunk05415) (.one 5416 Outputs.chunk05416))
    (.one 5417 Outputs.chunk05417)))) (.fork 5423 (.fork 5420 (.fork 5419 (.fork 5418 (.one 5418 Outputs.chunk05418)
    (.one 5419 Outputs.chunk05419)) (.one 5420 Outputs.chunk05420)) (.fork 5422 (.fork 5421 (.one 5421
    Outputs.chunk05421) (.one 5422 Outputs.chunk05422)) (.one 5423 Outputs.chunk05423))) (.fork 5426 (.fork 5425
    (.fork 5424 (.one 5424 Outputs.chunk05424) (.one 5425 Outputs.chunk05425)) (.one 5426 Outputs.chunk05426))
    (.fork 5428 (.fork 5427 (.one 5427 Outputs.chunk05427) (.one 5428 Outputs.chunk05428)) (.one 5429
    Outputs.chunk05429))))))))
  cstart := ChunkTree.get (.fork 49 (.fork 48 (.one 48 CopyStarts.chunk00048) (.one 49 CopyStarts.chunk00049))
    (.one 50 CopyStarts.chunk00050))
  copy := ChunkTree.get (.fork 437 (.fork 435 (.fork 434 (.fork 433 (.one 433 Copies.chunk00433) (.one 434
    Copies.chunk00434)) (.one 435 Copies.chunk00435)) (.fork 436 (.one 436 Copies.chunk00436) (.one 437
    Copies.chunk00437))) (.fork 440 (.fork 439 (.fork 438 (.one 438 Copies.chunk00438) (.one 439 Copies.chunk00439))
    (.one 440 Copies.chunk00440)) (.fork 441 (.one 441 Copies.chunk00441) (.one 442 Copies.chunk00442))))
  label := ChunkTree.get (.one 8 Labels.chunk00008)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 101376 to 101383. -/
theorem rows000 : run test 101376 8 = true := by decide +kernel
/-- Rows 101384 to 101391. -/
theorem rows001 : run test 101384 8 = true := by decide +kernel
/-- Rows 101392 to 101399. -/
theorem rows002 : run test 101392 8 = true := by decide +kernel
/-- Rows 101400 to 101407. -/
theorem rows003 : run test 101400 8 = true := by decide +kernel
/-- Rows 101408 to 101415. -/
theorem rows004 : run test 101408 8 = true := by decide +kernel
/-- Rows 101416 to 101423. -/
theorem rows005 : run test 101416 8 = true := by decide +kernel
/-- Rows 101424 to 101431. -/
theorem rows006 : run test 101424 8 = true := by decide +kernel
/-- Rows 101432 to 101439. -/
theorem rows007 : run test 101432 8 = true := by decide +kernel
/-- Rows 101440 to 101447. -/
theorem rows008 : run test 101440 8 = true := by decide +kernel
/-- Rows 101448 to 101455. -/
theorem rows009 : run test 101448 8 = true := by decide +kernel
/-- Rows 101456 to 101463. -/
theorem rows010 : run test 101456 8 = true := by decide +kernel
/-- Rows 101464 to 101471. -/
theorem rows011 : run test 101464 8 = true := by decide +kernel
/-- Rows 101472 to 101479. -/
theorem rows012 : run test 101472 8 = true := by decide +kernel
/-- Rows 101480 to 101487. -/
theorem rows013 : run test 101480 8 = true := by decide +kernel
/-- Rows 101488 to 101495. -/
theorem rows014 : run test 101488 8 = true := by decide +kernel
/-- Rows 101496 to 101503. -/
theorem rows015 : run test 101496 8 = true := by decide +kernel
/-- Rows 101504 to 101511. -/
theorem rows016 : run test 101504 8 = true := by decide +kernel
/-- Rows 101512 to 101519. -/
theorem rows017 : run test 101512 8 = true := by decide +kernel
/-- Rows 101520 to 101527. -/
theorem rows018 : run test 101520 8 = true := by decide +kernel
/-- Rows 101528 to 101535. -/
theorem rows019 : run test 101528 8 = true := by decide +kernel
/-- Rows 101536 to 101543. -/
theorem rows020 : run test 101536 8 = true := by decide +kernel
/-- Rows 101544 to 101551. -/
theorem rows021 : run test 101544 8 = true := by decide +kernel
/-- Rows 101552 to 101559. -/
theorem rows022 : run test 101552 8 = true := by decide +kernel
/-- Rows 101560 to 101567. -/
theorem rows023 : run test 101560 8 = true := by decide +kernel
/-- Rows 101568 to 101575. -/
theorem rows024 : run test 101568 8 = true := by decide +kernel
/-- Rows 101576 to 101583. -/
theorem rows025 : run test 101576 8 = true := by decide +kernel
/-- Rows 101584 to 101591. -/
theorem rows026 : run test 101584 8 = true := by decide +kernel
/-- Rows 101592 to 101599. -/
theorem rows027 : run test 101592 8 = true := by decide +kernel
/-- Rows 101600 to 101607. -/
theorem rows028 : run test 101600 8 = true := by decide +kernel
/-- Rows 101608 to 101615. -/
theorem rows029 : run test 101608 8 = true := by decide +kernel
/-- Rows 101616 to 101623. -/
theorem rows030 : run test 101616 8 = true := by decide +kernel
/-- Rows 101624 to 101631. -/
theorem rows031 : run test 101624 8 = true := by decide +kernel
/-- Rows 101632 to 101639. -/
theorem rows032 : run test 101632 8 = true := by decide +kernel
/-- Rows 101640 to 101647. -/
theorem rows033 : run test 101640 8 = true := by decide +kernel
/-- Rows 101648 to 101655. -/
theorem rows034 : run test 101648 8 = true := by decide +kernel
/-- Rows 101656 to 101663. -/
theorem rows035 : run test 101656 8 = true := by decide +kernel
/-- Rows 101664 to 101671. -/
theorem rows036 : run test 101664 8 = true := by decide +kernel
/-- Rows 101672 to 101679. -/
theorem rows037 : run test 101672 8 = true := by decide +kernel
/-- Rows 101680 to 101687. -/
theorem rows038 : run test 101680 8 = true := by decide +kernel
/-- Rows 101688 to 101695. -/
theorem rows039 : run test 101688 8 = true := by decide +kernel
/-- Rows 101696 to 101703. -/
theorem rows040 : run test 101696 8 = true := by decide +kernel
/-- Rows 101704 to 101711. -/
theorem rows041 : run test 101704 8 = true := by decide +kernel
/-- Rows 101712 to 101719. -/
theorem rows042 : run test 101712 8 = true := by decide +kernel
/-- Rows 101720 to 101727. -/
theorem rows043 : run test 101720 8 = true := by decide +kernel
/-- Rows 101728 to 101735. -/
theorem rows044 : run test 101728 8 = true := by decide +kernel
/-- Rows 101736 to 101743. -/
theorem rows045 : run test 101736 8 = true := by decide +kernel
/-- Rows 101744 to 101751. -/
theorem rows046 : run test 101744 8 = true := by decide +kernel
/-- Rows 101752 to 101759. -/
theorem rows047 : run test 101752 8 = true := by decide +kernel
/-- Rows 101760 to 101767. -/
theorem rows048 : run test 101760 8 = true := by decide +kernel
/-- Rows 101768 to 101775. -/
theorem rows049 : run test 101768 8 = true := by decide +kernel
/-- Rows 101776 to 101783. -/
theorem rows050 : run test 101776 8 = true := by decide +kernel
/-- Rows 101784 to 101791. -/
theorem rows051 : run test 101784 8 = true := by decide +kernel
/-- Rows 101792 to 101799. -/
theorem rows052 : run test 101792 8 = true := by decide +kernel
/-- Rows 101800 to 101807. -/
theorem rows053 : run test 101800 8 = true := by decide +kernel
/-- Rows 101808 to 101815. -/
theorem rows054 : run test 101808 8 = true := by decide +kernel
/-- Rows 101816 to 101823. -/
theorem rows055 : run test 101816 8 = true := by decide +kernel
/-- Rows 101824 to 101831. -/
theorem rows056 : run test 101824 8 = true := by decide +kernel
/-- Rows 101832 to 101839. -/
theorem rows057 : run test 101832 8 = true := by decide +kernel
/-- Rows 101840 to 101847. -/
theorem rows058 : run test 101840 8 = true := by decide +kernel
/-- Rows 101848 to 101855. -/
theorem rows059 : run test 101848 8 = true := by decide +kernel
/-- Rows 101856 to 101863. -/
theorem rows060 : run test 101856 8 = true := by decide +kernel
/-- Rows 101864 to 101871. -/
theorem rows061 : run test 101864 8 = true := by decide +kernel
/-- Rows 101872 to 101879. -/
theorem rows062 : run test 101872 8 = true := by decide +kernel
/-- Rows 101880 to 101887. -/
theorem rows063 : run test 101880 8 = true := by decide +kernel
/-- Rows 101888 to 101895. -/
theorem rows064 : run test 101888 8 = true := by decide +kernel
/-- Rows 101896 to 101903. -/
theorem rows065 : run test 101896 8 = true := by decide +kernel
/-- Rows 101904 to 101911. -/
theorem rows066 : run test 101904 8 = true := by decide +kernel
/-- Rows 101912 to 101919. -/
theorem rows067 : run test 101912 8 = true := by decide +kernel
/-- Rows 101920 to 101927. -/
theorem rows068 : run test 101920 8 = true := by decide +kernel
/-- Rows 101928 to 101935. -/
theorem rows069 : run test 101928 8 = true := by decide +kernel
/-- Rows 101936 to 101943. -/
theorem rows070 : run test 101936 8 = true := by decide +kernel
/-- Rows 101944 to 101951. -/
theorem rows071 : run test 101944 8 = true := by decide +kernel
/-- Rows 101952 to 101959. -/
theorem rows072 : run test 101952 8 = true := by decide +kernel
/-- Rows 101960 to 101967. -/
theorem rows073 : run test 101960 8 = true := by decide +kernel
/-- Rows 101968 to 101975. -/
theorem rows074 : run test 101968 8 = true := by decide +kernel
/-- Rows 101976 to 101983. -/
theorem rows075 : run test 101976 8 = true := by decide +kernel
/-- Rows 101984 to 101991. -/
theorem rows076 : run test 101984 8 = true := by decide +kernel
/-- Rows 101992 to 101999. -/
theorem rows077 : run test 101992 8 = true := by decide +kernel
/-- Rows 102000 to 102007. -/
theorem rows078 : run test 102000 8 = true := by decide +kernel
/-- Rows 102008 to 102015. -/
theorem rows079 : run test 102008 8 = true := by decide +kernel
/-- Rows 102016 to 102023. -/
theorem rows080 : run test 102016 8 = true := by decide +kernel
/-- Rows 102024 to 102031. -/
theorem rows081 : run test 102024 8 = true := by decide +kernel
/-- Rows 102032 to 102039. -/
theorem rows082 : run test 102032 8 = true := by decide +kernel
/-- Rows 102040 to 102047. -/
theorem rows083 : run test 102040 8 = true := by decide +kernel
/-- Rows 102048 to 102055. -/
theorem rows084 : run test 102048 8 = true := by decide +kernel
/-- Rows 102056 to 102063. -/
theorem rows085 : run test 102056 8 = true := by decide +kernel
/-- Rows 102064 to 102071. -/
theorem rows086 : run test 102064 8 = true := by decide +kernel
/-- Rows 102072 to 102079. -/
theorem rows087 : run test 102072 8 = true := by decide +kernel
/-- Rows 102080 to 102087. -/
theorem rows088 : run test 102080 8 = true := by decide +kernel
/-- Rows 102088 to 102095. -/
theorem rows089 : run test 102088 8 = true := by decide +kernel
/-- Rows 102096 to 102103. -/
theorem rows090 : run test 102096 8 = true := by decide +kernel
/-- Rows 102104 to 102111. -/
theorem rows091 : run test 102104 8 = true := by decide +kernel
/-- Rows 102112 to 102119. -/
theorem rows092 : run test 102112 8 = true := by decide +kernel
/-- Rows 102120 to 102127. -/
theorem rows093 : run test 102120 8 = true := by decide +kernel
/-- Rows 102128 to 102135. -/
theorem rows094 : run test 102128 8 = true := by decide +kernel
/-- Rows 102136 to 102143. -/
theorem rows095 : run test 102136 8 = true := by decide +kernel
/-- Rows 102144 to 102151. -/
theorem rows096 : run test 102144 8 = true := by decide +kernel
/-- Rows 102152 to 102159. -/
theorem rows097 : run test 102152 8 = true := by decide +kernel
/-- Rows 102160 to 102167. -/
theorem rows098 : run test 102160 8 = true := by decide +kernel
/-- Rows 102168 to 102175. -/
theorem rows099 : run test 102168 8 = true := by decide +kernel
/-- Rows 102176 to 102183. -/
theorem rows100 : run test 102176 8 = true := by decide +kernel
/-- Rows 102184 to 102191. -/
theorem rows101 : run test 102184 8 = true := by decide +kernel
/-- Rows 102192 to 102199. -/
theorem rows102 : run test 102192 8 = true := by decide +kernel
/-- Rows 102200 to 102207. -/
theorem rows103 : run test 102200 8 = true := by decide +kernel
/-- Rows 102208 to 102215. -/
theorem rows104 : run test 102208 8 = true := by decide +kernel
/-- Rows 102216 to 102223. -/
theorem rows105 : run test 102216 8 = true := by decide +kernel
/-- Rows 102224 to 102231. -/
theorem rows106 : run test 102224 8 = true := by decide +kernel
/-- Rows 102232 to 102239. -/
theorem rows107 : run test 102232 8 = true := by decide +kernel
/-- Rows 102240 to 102247. -/
theorem rows108 : run test 102240 8 = true := by decide +kernel
/-- Rows 102248 to 102255. -/
theorem rows109 : run test 102248 8 = true := by decide +kernel
/-- Rows 102256 to 102263. -/
theorem rows110 : run test 102256 8 = true := by decide +kernel
/-- Rows 102264 to 102271. -/
theorem rows111 : run test 102264 8 = true := by decide +kernel
/-- Rows 102272 to 102279. -/
theorem rows112 : run test 102272 8 = true := by decide +kernel
/-- Rows 102280 to 102287. -/
theorem rows113 : run test 102280 8 = true := by decide +kernel
/-- Rows 102288 to 102295. -/
theorem rows114 : run test 102288 8 = true := by decide +kernel
/-- Rows 102296 to 102303. -/
theorem rows115 : run test 102296 8 = true := by decide +kernel
/-- Rows 102304 to 102311. -/
theorem rows116 : run test 102304 8 = true := by decide +kernel
/-- Rows 102312 to 102319. -/
theorem rows117 : run test 102312 8 = true := by decide +kernel
/-- Rows 102320 to 102327. -/
theorem rows118 : run test 102320 8 = true := by decide +kernel
/-- Rows 102328 to 102335. -/
theorem rows119 : run test 102328 8 = true := by decide +kernel
/-- Rows 102336 to 102343. -/
theorem rows120 : run test 102336 8 = true := by decide +kernel
/-- Rows 102344 to 102351. -/
theorem rows121 : run test 102344 8 = true := by decide +kernel
/-- Rows 102352 to 102359. -/
theorem rows122 : run test 102352 8 = true := by decide +kernel
/-- Rows 102360 to 102367. -/
theorem rows123 : run test 102360 8 = true := by decide +kernel
/-- Rows 102368 to 102375. -/
theorem rows124 : run test 102368 8 = true := by decide +kernel
/-- Rows 102376 to 102383. -/
theorem rows125 : run test 102376 8 = true := by decide +kernel
/-- Rows 102384 to 102391. -/
theorem rows126 : run test 102384 8 = true := by decide +kernel
/-- Rows 102392 to 102399. -/
theorem rows127 : run test 102392 8 = true := by decide +kernel

/-- Rows 101376 to 101503 pass. -/
theorem upto0016 : Upto test 101376 128 :=
  Upto.nil (p := test) (a := 101376) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 101376 to 101631 pass. -/
theorem upto0032 : Upto test 101376 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 101376 to 101759 pass. -/
theorem upto0048 : Upto test 101376 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 101376 to 101887 pass. -/
theorem upto0064 : Upto test 101376 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 101376 to 102015 pass. -/
theorem upto0080 : Upto test 101376 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 101376 to 102143 pass. -/
theorem upto0096 : Upto test 101376 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 101376 to 102271 pass. -/
theorem upto0112 : Upto test 101376 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 101376 to 102399 pass. -/
theorem rows : Upto test 101376 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part099
