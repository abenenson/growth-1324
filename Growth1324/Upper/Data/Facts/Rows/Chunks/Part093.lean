import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part055
import Growth1324.Upper.Data.Rows.Outputs.Part056
import Growth1324.Upper.Data.Rows.Outputs.Part057
import Growth1324.Upper.Data.Rows.Outputs.Part063
import Growth1324.Upper.Data.Rows.Outputs.Part064
import Growth1324.Upper.Data.Rows.Outputs.Part065
import Growth1324.Upper.Data.Rows.Outputs.Part066

/-! Rows 95232 to 96255 of the row test, window 93 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part093` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part093
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[342,343,344,345,346,363,367,368,370,371,372,373,374,375],[93],[42,43,
    45,46,47],[4362,4363,4364,4365,4366,4367,4368,4369,4370,4371,4372,4373,4374,4375,4376,4377,4378,4379,4380,4381,
    4382,4383,4384,4385,4386,4387,4388,4389,4390,4391,4392,4393,4394,4395,4396,4397,4398,4399,4400,4401,4402,4403,
    4404,4405,4406,4407,4408,4409,4410,4411,4412,4413,4414,4415,4416,4417,4418,4419,4420,4421,4422,4423,4424,4425,
    4426,4427,4428,4429,4430,4431,4432,4433,4434,4435,4436,4437,4438,4439,4440,4441,4442,4443,4444,4445,4446,4447,
    4448,4449,4450,4451,4452,4453,4454,4455,4456,4457,4458,4459,4460,4461,4462,4463,4464,4465,4466,4467,4468,4469,
    4470,4471,4472,4473,4474,4475,4476,4477,4478,4479,4480,4481,4482,4483,4484,4485,4486,4487,4488,4489,4490,4491,
    4925,4926,4927,4928,4929,4930,4931,4932,4933,4934,4935,4936,4937,4938,4939,4940,4941,4942,5051,5058,5065,5145,
    5146,5147,5148,5149,5150,5151,5152,5153,5154,5155,5156,5157,5158,5159,5160,5161,5162,5163,5164,5165],[46,47],[],
    [],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 367 (.fork 345 (.fork 343 (.fork 342 (.one 342 Edges.chunk00342) (.one 343
    Edges.chunk00343)) (.fork 344 (.one 344 Edges.chunk00344) (.one 345 Edges.chunk00345))) (.fork 363 (.fork 346
    (.one 346 Edges.chunk00346) (.one 363 Edges.chunk00363)) (.one 367 Edges.chunk00367))) (.fork 372 (.fork 370
    (.fork 368 (.one 368 Edges.chunk00368) (.one 370 Edges.chunk00370)) (.fork 371 (.one 371 Edges.chunk00371)
    (.one 372 Edges.chunk00372))) (.fork 374 (.fork 373 (.one 373 Edges.chunk00373) (.one 374 Edges.chunk00374))
    (.one 375 Edges.chunk00375))))
  gauge := ChunkTree.get (.one 93 Gauges.chunk00093)
  start := ChunkTree.get (.fork 45 (.fork 43 (.fork 42 (.one 42 OutputStarts.chunk00042) (.one 43
    OutputStarts.chunk00043)) (.one 45 OutputStarts.chunk00045)) (.fork 46 (.one 46 OutputStarts.chunk00046) (.one 47
    OutputStarts.chunk00047)))
  out := ChunkTree.get (.fork 4447 (.fork 4404 (.fork 4383 (.fork 4372 (.fork 4367 (.fork 4364 (.fork 4363
    (.fork 4362 (.one 4362 Outputs.chunk04362) (.one 4363 Outputs.chunk04363)) (.one 4364 Outputs.chunk04364))
    (.fork 4366 (.fork 4365 (.one 4365 Outputs.chunk04365) (.one 4366 Outputs.chunk04366)) (.one 4367
    Outputs.chunk04367))) (.fork 4370 (.fork 4369 (.fork 4368 (.one 4368 Outputs.chunk04368) (.one 4369
    Outputs.chunk04369)) (.one 4370 Outputs.chunk04370)) (.fork 4371 (.one 4371 Outputs.chunk04371) (.one 4372
    Outputs.chunk04372)))) (.fork 4378 (.fork 4375 (.fork 4374 (.fork 4373 (.one 4373 Outputs.chunk04373) (.one 4374
    Outputs.chunk04374)) (.one 4375 Outputs.chunk04375)) (.fork 4377 (.fork 4376 (.one 4376 Outputs.chunk04376)
    (.one 4377 Outputs.chunk04377)) (.one 4378 Outputs.chunk04378))) (.fork 4381 (.fork 4380 (.fork 4379 (.one 4379
    Outputs.chunk04379) (.one 4380 Outputs.chunk04380)) (.one 4381 Outputs.chunk04381)) (.fork 4382 (.one 4382
    Outputs.chunk04382) (.one 4383 Outputs.chunk04383))))) (.fork 4394 (.fork 4389 (.fork 4386 (.fork 4385
    (.fork 4384 (.one 4384 Outputs.chunk04384) (.one 4385 Outputs.chunk04385)) (.one 4386 Outputs.chunk04386))
    (.fork 4388 (.fork 4387 (.one 4387 Outputs.chunk04387) (.one 4388 Outputs.chunk04388)) (.one 4389
    Outputs.chunk04389))) (.fork 4392 (.fork 4391 (.fork 4390 (.one 4390 Outputs.chunk04390) (.one 4391
    Outputs.chunk04391)) (.one 4392 Outputs.chunk04392)) (.fork 4393 (.one 4393 Outputs.chunk04393) (.one 4394
    Outputs.chunk04394)))) (.fork 4399 (.fork 4397 (.fork 4396 (.fork 4395 (.one 4395 Outputs.chunk04395) (.one 4396
    Outputs.chunk04396)) (.one 4397 Outputs.chunk04397)) (.fork 4398 (.one 4398 Outputs.chunk04398) (.one 4399
    Outputs.chunk04399))) (.fork 4402 (.fork 4401 (.fork 4400 (.one 4400 Outputs.chunk04400) (.one 4401
    Outputs.chunk04401)) (.one 4402 Outputs.chunk04402)) (.fork 4403 (.one 4403 Outputs.chunk04403) (.one 4404
    Outputs.chunk04404)))))) (.fork 4426 (.fork 4415 (.fork 4410 (.fork 4407 (.fork 4406 (.fork 4405 (.one 4405
    Outputs.chunk04405) (.one 4406 Outputs.chunk04406)) (.one 4407 Outputs.chunk04407)) (.fork 4409 (.fork 4408
    (.one 4408 Outputs.chunk04408) (.one 4409 Outputs.chunk04409)) (.one 4410 Outputs.chunk04410))) (.fork 4413
    (.fork 4412 (.fork 4411 (.one 4411 Outputs.chunk04411) (.one 4412 Outputs.chunk04412)) (.one 4413
    Outputs.chunk04413)) (.fork 4414 (.one 4414 Outputs.chunk04414) (.one 4415 Outputs.chunk04415)))) (.fork 4421
    (.fork 4418 (.fork 4417 (.fork 4416 (.one 4416 Outputs.chunk04416) (.one 4417 Outputs.chunk04417)) (.one 4418
    Outputs.chunk04418)) (.fork 4420 (.fork 4419 (.one 4419 Outputs.chunk04419) (.one 4420 Outputs.chunk04420))
    (.one 4421 Outputs.chunk04421))) (.fork 4424 (.fork 4423 (.fork 4422 (.one 4422 Outputs.chunk04422) (.one 4423
    Outputs.chunk04423)) (.one 4424 Outputs.chunk04424)) (.fork 4425 (.one 4425 Outputs.chunk04425) (.one 4426
    Outputs.chunk04426))))) (.fork 4437 (.fork 4432 (.fork 4429 (.fork 4428 (.fork 4427 (.one 4427
    Outputs.chunk04427) (.one 4428 Outputs.chunk04428)) (.one 4429 Outputs.chunk04429)) (.fork 4431 (.fork 4430
    (.one 4430 Outputs.chunk04430) (.one 4431 Outputs.chunk04431)) (.one 4432 Outputs.chunk04432))) (.fork 4435
    (.fork 4434 (.fork 4433 (.one 4433 Outputs.chunk04433) (.one 4434 Outputs.chunk04434)) (.one 4435
    Outputs.chunk04435)) (.fork 4436 (.one 4436 Outputs.chunk04436) (.one 4437 Outputs.chunk04437)))) (.fork 4442
    (.fork 4440 (.fork 4439 (.fork 4438 (.one 4438 Outputs.chunk04438) (.one 4439 Outputs.chunk04439)) (.one 4440
    Outputs.chunk04440)) (.fork 4441 (.one 4441 Outputs.chunk04441) (.one 4442 Outputs.chunk04442))) (.fork 4445
    (.fork 4444 (.fork 4443 (.one 4443 Outputs.chunk04443) (.one 4444 Outputs.chunk04444)) (.one 4445
    Outputs.chunk04445)) (.fork 4446 (.one 4446 Outputs.chunk04446) (.one 4447 Outputs.chunk04447))))))) (.fork 4490
    (.fork 4469 (.fork 4458 (.fork 4453 (.fork 4450 (.fork 4449 (.fork 4448 (.one 4448 Outputs.chunk04448) (.one 4449
    Outputs.chunk04449)) (.one 4450 Outputs.chunk04450)) (.fork 4452 (.fork 4451 (.one 4451 Outputs.chunk04451)
    (.one 4452 Outputs.chunk04452)) (.one 4453 Outputs.chunk04453))) (.fork 4456 (.fork 4455 (.fork 4454 (.one 4454
    Outputs.chunk04454) (.one 4455 Outputs.chunk04455)) (.one 4456 Outputs.chunk04456)) (.fork 4457 (.one 4457
    Outputs.chunk04457) (.one 4458 Outputs.chunk04458)))) (.fork 4464 (.fork 4461 (.fork 4460 (.fork 4459 (.one 4459
    Outputs.chunk04459) (.one 4460 Outputs.chunk04460)) (.one 4461 Outputs.chunk04461)) (.fork 4463 (.fork 4462
    (.one 4462 Outputs.chunk04462) (.one 4463 Outputs.chunk04463)) (.one 4464 Outputs.chunk04464))) (.fork 4467
    (.fork 4466 (.fork 4465 (.one 4465 Outputs.chunk04465) (.one 4466 Outputs.chunk04466)) (.one 4467
    Outputs.chunk04467)) (.fork 4468 (.one 4468 Outputs.chunk04468) (.one 4469 Outputs.chunk04469))))) (.fork 4480
    (.fork 4475 (.fork 4472 (.fork 4471 (.fork 4470 (.one 4470 Outputs.chunk04470) (.one 4471 Outputs.chunk04471))
    (.one 4472 Outputs.chunk04472)) (.fork 4474 (.fork 4473 (.one 4473 Outputs.chunk04473) (.one 4474
    Outputs.chunk04474)) (.one 4475 Outputs.chunk04475))) (.fork 4478 (.fork 4477 (.fork 4476 (.one 4476
    Outputs.chunk04476) (.one 4477 Outputs.chunk04477)) (.one 4478 Outputs.chunk04478)) (.fork 4479 (.one 4479
    Outputs.chunk04479) (.one 4480 Outputs.chunk04480)))) (.fork 4485 (.fork 4483 (.fork 4482 (.fork 4481 (.one 4481
    Outputs.chunk04481) (.one 4482 Outputs.chunk04482)) (.one 4483 Outputs.chunk04483)) (.fork 4484 (.one 4484
    Outputs.chunk04484) (.one 4485 Outputs.chunk04485))) (.fork 4488 (.fork 4487 (.fork 4486 (.one 4486
    Outputs.chunk04486) (.one 4487 Outputs.chunk04487)) (.one 4488 Outputs.chunk04488)) (.fork 4489 (.one 4489
    Outputs.chunk04489) (.one 4490 Outputs.chunk04490)))))) (.fork 5065 (.fork 4934 (.fork 4929 (.fork 4926
    (.fork 4925 (.fork 4491 (.one 4491 Outputs.chunk04491) (.one 4925 Outputs.chunk04925)) (.one 4926
    Outputs.chunk04926)) (.fork 4928 (.fork 4927 (.one 4927 Outputs.chunk04927) (.one 4928 Outputs.chunk04928))
    (.one 4929 Outputs.chunk04929))) (.fork 4932 (.fork 4931 (.fork 4930 (.one 4930 Outputs.chunk04930) (.one 4931
    Outputs.chunk04931)) (.one 4932 Outputs.chunk04932)) (.fork 4933 (.one 4933 Outputs.chunk04933) (.one 4934
    Outputs.chunk04934)))) (.fork 4940 (.fork 4937 (.fork 4936 (.fork 4935 (.one 4935 Outputs.chunk04935) (.one 4936
    Outputs.chunk04936)) (.one 4937 Outputs.chunk04937)) (.fork 4939 (.fork 4938 (.one 4938 Outputs.chunk04938)
    (.one 4939 Outputs.chunk04939)) (.one 4940 Outputs.chunk04940))) (.fork 5051 (.fork 4942 (.fork 4941 (.one 4941
    Outputs.chunk04941) (.one 4942 Outputs.chunk04942)) (.one 5051 Outputs.chunk05051)) (.fork 5058 (.one 5058
    Outputs.chunk05058) (.one 5065 Outputs.chunk05065))))) (.fork 5155 (.fork 5150 (.fork 5147 (.fork 5146
    (.fork 5145 (.one 5145 Outputs.chunk05145) (.one 5146 Outputs.chunk05146)) (.one 5147 Outputs.chunk05147))
    (.fork 5149 (.fork 5148 (.one 5148 Outputs.chunk05148) (.one 5149 Outputs.chunk05149)) (.one 5150
    Outputs.chunk05150))) (.fork 5153 (.fork 5152 (.fork 5151 (.one 5151 Outputs.chunk05151) (.one 5152
    Outputs.chunk05152)) (.one 5153 Outputs.chunk05153)) (.fork 5154 (.one 5154 Outputs.chunk05154) (.one 5155
    Outputs.chunk05155)))) (.fork 5160 (.fork 5158 (.fork 5157 (.fork 5156 (.one 5156 Outputs.chunk05156) (.one 5157
    Outputs.chunk05157)) (.one 5158 Outputs.chunk05158)) (.fork 5159 (.one 5159 Outputs.chunk05159) (.one 5160
    Outputs.chunk05160))) (.fork 5163 (.fork 5162 (.fork 5161 (.one 5161 Outputs.chunk05161) (.one 5162
    Outputs.chunk05162)) (.one 5163 Outputs.chunk05163)) (.fork 5164 (.one 5164 Outputs.chunk05164) (.one 5165
    Outputs.chunk05165))))))))
  cstart := ChunkTree.get (.fork 46 (.one 46 CopyStarts.chunk00046) (.one 47 CopyStarts.chunk00047))
  copy := ChunkTree.get .none
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 95232 to 95239. -/
theorem rows000 : run test 95232 8 = true := by decide +kernel
/-- Rows 95240 to 95247. -/
theorem rows001 : run test 95240 8 = true := by decide +kernel
/-- Rows 95248 to 95255. -/
theorem rows002 : run test 95248 8 = true := by decide +kernel
/-- Rows 95256 to 95263. -/
theorem rows003 : run test 95256 8 = true := by decide +kernel
/-- Rows 95264 to 95271. -/
theorem rows004 : run test 95264 8 = true := by decide +kernel
/-- Rows 95272 to 95279. -/
theorem rows005 : run test 95272 8 = true := by decide +kernel
/-- Rows 95280 to 95287. -/
theorem rows006 : run test 95280 8 = true := by decide +kernel
/-- Rows 95288 to 95295. -/
theorem rows007 : run test 95288 8 = true := by decide +kernel
/-- Rows 95296 to 95303. -/
theorem rows008 : run test 95296 8 = true := by decide +kernel
/-- Rows 95304 to 95311. -/
theorem rows009 : run test 95304 8 = true := by decide +kernel
/-- Rows 95312 to 95319. -/
theorem rows010 : run test 95312 8 = true := by decide +kernel
/-- Rows 95320 to 95327. -/
theorem rows011 : run test 95320 8 = true := by decide +kernel
/-- Rows 95328 to 95335. -/
theorem rows012 : run test 95328 8 = true := by decide +kernel
/-- Rows 95336 to 95343. -/
theorem rows013 : run test 95336 8 = true := by decide +kernel
/-- Rows 95344 to 95351. -/
theorem rows014 : run test 95344 8 = true := by decide +kernel
/-- Rows 95352 to 95359. -/
theorem rows015 : run test 95352 8 = true := by decide +kernel
/-- Rows 95360 to 95367. -/
theorem rows016 : run test 95360 8 = true := by decide +kernel
/-- Rows 95368 to 95375. -/
theorem rows017 : run test 95368 8 = true := by decide +kernel
/-- Rows 95376 to 95383. -/
theorem rows018 : run test 95376 8 = true := by decide +kernel
/-- Rows 95384 to 95391. -/
theorem rows019 : run test 95384 8 = true := by decide +kernel
/-- Rows 95392 to 95399. -/
theorem rows020 : run test 95392 8 = true := by decide +kernel
/-- Rows 95400 to 95407. -/
theorem rows021 : run test 95400 8 = true := by decide +kernel
/-- Rows 95408 to 95415. -/
theorem rows022 : run test 95408 8 = true := by decide +kernel
/-- Rows 95416 to 95423. -/
theorem rows023 : run test 95416 8 = true := by decide +kernel
/-- Rows 95424 to 95431. -/
theorem rows024 : run test 95424 8 = true := by decide +kernel
/-- Rows 95432 to 95439. -/
theorem rows025 : run test 95432 8 = true := by decide +kernel
/-- Rows 95440 to 95447. -/
theorem rows026 : run test 95440 8 = true := by decide +kernel
/-- Rows 95448 to 95455. -/
theorem rows027 : run test 95448 8 = true := by decide +kernel
/-- Rows 95456 to 95463. -/
theorem rows028 : run test 95456 8 = true := by decide +kernel
/-- Rows 95464 to 95471. -/
theorem rows029 : run test 95464 8 = true := by decide +kernel
/-- Rows 95472 to 95479. -/
theorem rows030 : run test 95472 8 = true := by decide +kernel
/-- Rows 95480 to 95487. -/
theorem rows031 : run test 95480 8 = true := by decide +kernel
/-- Rows 95488 to 95495. -/
theorem rows032 : run test 95488 8 = true := by decide +kernel
/-- Rows 95496 to 95503. -/
theorem rows033 : run test 95496 8 = true := by decide +kernel
/-- Rows 95504 to 95511. -/
theorem rows034 : run test 95504 8 = true := by decide +kernel
/-- Rows 95512 to 95519. -/
theorem rows035 : run test 95512 8 = true := by decide +kernel
/-- Rows 95520 to 95527. -/
theorem rows036 : run test 95520 8 = true := by decide +kernel
/-- Rows 95528 to 95535. -/
theorem rows037 : run test 95528 8 = true := by decide +kernel
/-- Rows 95536 to 95543. -/
theorem rows038 : run test 95536 8 = true := by decide +kernel
/-- Rows 95544 to 95551. -/
theorem rows039 : run test 95544 8 = true := by decide +kernel
/-- Rows 95552 to 95559. -/
theorem rows040 : run test 95552 8 = true := by decide +kernel
/-- Rows 95560 to 95567. -/
theorem rows041 : run test 95560 8 = true := by decide +kernel
/-- Rows 95568 to 95575. -/
theorem rows042 : run test 95568 8 = true := by decide +kernel
/-- Rows 95576 to 95583. -/
theorem rows043 : run test 95576 8 = true := by decide +kernel
/-- Rows 95584 to 95591. -/
theorem rows044 : run test 95584 8 = true := by decide +kernel
/-- Rows 95592 to 95599. -/
theorem rows045 : run test 95592 8 = true := by decide +kernel
/-- Rows 95600 to 95607. -/
theorem rows046 : run test 95600 8 = true := by decide +kernel
/-- Rows 95608 to 95615. -/
theorem rows047 : run test 95608 8 = true := by decide +kernel
/-- Rows 95616 to 95623. -/
theorem rows048 : run test 95616 8 = true := by decide +kernel
/-- Rows 95624 to 95631. -/
theorem rows049 : run test 95624 8 = true := by decide +kernel
/-- Rows 95632 to 95639. -/
theorem rows050 : run test 95632 8 = true := by decide +kernel
/-- Rows 95640 to 95647. -/
theorem rows051 : run test 95640 8 = true := by decide +kernel
/-- Rows 95648 to 95655. -/
theorem rows052 : run test 95648 8 = true := by decide +kernel
/-- Rows 95656 to 95663. -/
theorem rows053 : run test 95656 8 = true := by decide +kernel
/-- Rows 95664 to 95671. -/
theorem rows054 : run test 95664 8 = true := by decide +kernel
/-- Rows 95672 to 95679. -/
theorem rows055 : run test 95672 8 = true := by decide +kernel
/-- Rows 95680 to 95687. -/
theorem rows056 : run test 95680 8 = true := by decide +kernel
/-- Rows 95688 to 95695. -/
theorem rows057 : run test 95688 8 = true := by decide +kernel
/-- Rows 95696 to 95703. -/
theorem rows058 : run test 95696 8 = true := by decide +kernel
/-- Rows 95704 to 95711. -/
theorem rows059 : run test 95704 8 = true := by decide +kernel
/-- Rows 95712 to 95719. -/
theorem rows060 : run test 95712 8 = true := by decide +kernel
/-- Rows 95720 to 95727. -/
theorem rows061 : run test 95720 8 = true := by decide +kernel
/-- Rows 95728 to 95735. -/
theorem rows062 : run test 95728 8 = true := by decide +kernel
/-- Rows 95736 to 95743. -/
theorem rows063 : run test 95736 8 = true := by decide +kernel
/-- Rows 95744 to 95751. -/
theorem rows064 : run test 95744 8 = true := by decide +kernel
/-- Rows 95752 to 95759. -/
theorem rows065 : run test 95752 8 = true := by decide +kernel
/-- Rows 95760 to 95767. -/
theorem rows066 : run test 95760 8 = true := by decide +kernel
/-- Rows 95768 to 95775. -/
theorem rows067 : run test 95768 8 = true := by decide +kernel
/-- Rows 95776 to 95783. -/
theorem rows068 : run test 95776 8 = true := by decide +kernel
/-- Rows 95784 to 95791. -/
theorem rows069 : run test 95784 8 = true := by decide +kernel
/-- Rows 95792 to 95799. -/
theorem rows070 : run test 95792 8 = true := by decide +kernel
/-- Rows 95800 to 95807. -/
theorem rows071 : run test 95800 8 = true := by decide +kernel
/-- Rows 95808 to 95815. -/
theorem rows072 : run test 95808 8 = true := by decide +kernel
/-- Rows 95816 to 95823. -/
theorem rows073 : run test 95816 8 = true := by decide +kernel
/-- Rows 95824 to 95831. -/
theorem rows074 : run test 95824 8 = true := by decide +kernel
/-- Rows 95832 to 95839. -/
theorem rows075 : run test 95832 8 = true := by decide +kernel
/-- Rows 95840 to 95847. -/
theorem rows076 : run test 95840 8 = true := by decide +kernel
/-- Rows 95848 to 95855. -/
theorem rows077 : run test 95848 8 = true := by decide +kernel
/-- Rows 95856 to 95863. -/
theorem rows078 : run test 95856 8 = true := by decide +kernel
/-- Rows 95864 to 95871. -/
theorem rows079 : run test 95864 8 = true := by decide +kernel
/-- Rows 95872 to 95879. -/
theorem rows080 : run test 95872 8 = true := by decide +kernel
/-- Rows 95880 to 95887. -/
theorem rows081 : run test 95880 8 = true := by decide +kernel
/-- Rows 95888 to 95895. -/
theorem rows082 : run test 95888 8 = true := by decide +kernel
/-- Rows 95896 to 95903. -/
theorem rows083 : run test 95896 8 = true := by decide +kernel
/-- Rows 95904 to 95911. -/
theorem rows084 : run test 95904 8 = true := by decide +kernel
/-- Rows 95912 to 95919. -/
theorem rows085 : run test 95912 8 = true := by decide +kernel
/-- Rows 95920 to 95927. -/
theorem rows086 : run test 95920 8 = true := by decide +kernel
/-- Rows 95928 to 95935. -/
theorem rows087 : run test 95928 8 = true := by decide +kernel
/-- Rows 95936 to 95943. -/
theorem rows088 : run test 95936 8 = true := by decide +kernel
/-- Rows 95944 to 95951. -/
theorem rows089 : run test 95944 8 = true := by decide +kernel
/-- Rows 95952 to 95959. -/
theorem rows090 : run test 95952 8 = true := by decide +kernel
/-- Rows 95960 to 95967. -/
theorem rows091 : run test 95960 8 = true := by decide +kernel
/-- Rows 95968 to 95975. -/
theorem rows092 : run test 95968 8 = true := by decide +kernel
/-- Rows 95976 to 95983. -/
theorem rows093 : run test 95976 8 = true := by decide +kernel
/-- Rows 95984 to 95991. -/
theorem rows094 : run test 95984 8 = true := by decide +kernel
/-- Rows 95992 to 95999. -/
theorem rows095 : run test 95992 8 = true := by decide +kernel
/-- Rows 96000 to 96007. -/
theorem rows096 : run test 96000 8 = true := by decide +kernel
/-- Rows 96008 to 96015. -/
theorem rows097 : run test 96008 8 = true := by decide +kernel
/-- Rows 96016 to 96023. -/
theorem rows098 : run test 96016 8 = true := by decide +kernel
/-- Rows 96024 to 96031. -/
theorem rows099 : run test 96024 8 = true := by decide +kernel
/-- Rows 96032 to 96039. -/
theorem rows100 : run test 96032 8 = true := by decide +kernel
/-- Rows 96040 to 96047. -/
theorem rows101 : run test 96040 8 = true := by decide +kernel
/-- Rows 96048 to 96055. -/
theorem rows102 : run test 96048 8 = true := by decide +kernel
/-- Rows 96056 to 96063. -/
theorem rows103 : run test 96056 8 = true := by decide +kernel
/-- Rows 96064 to 96071. -/
theorem rows104 : run test 96064 8 = true := by decide +kernel
/-- Rows 96072 to 96079. -/
theorem rows105 : run test 96072 8 = true := by decide +kernel
/-- Rows 96080 to 96087. -/
theorem rows106 : run test 96080 8 = true := by decide +kernel
/-- Rows 96088 to 96095. -/
theorem rows107 : run test 96088 8 = true := by decide +kernel
/-- Rows 96096 to 96103. -/
theorem rows108 : run test 96096 8 = true := by decide +kernel
/-- Rows 96104 to 96111. -/
theorem rows109 : run test 96104 8 = true := by decide +kernel
/-- Rows 96112 to 96119. -/
theorem rows110 : run test 96112 8 = true := by decide +kernel
/-- Rows 96120 to 96127. -/
theorem rows111 : run test 96120 8 = true := by decide +kernel
/-- Rows 96128 to 96135. -/
theorem rows112 : run test 96128 8 = true := by decide +kernel
/-- Rows 96136 to 96143. -/
theorem rows113 : run test 96136 8 = true := by decide +kernel
/-- Rows 96144 to 96151. -/
theorem rows114 : run test 96144 8 = true := by decide +kernel
/-- Rows 96152 to 96159. -/
theorem rows115 : run test 96152 8 = true := by decide +kernel
/-- Rows 96160 to 96167. -/
theorem rows116 : run test 96160 8 = true := by decide +kernel
/-- Rows 96168 to 96175. -/
theorem rows117 : run test 96168 8 = true := by decide +kernel
/-- Rows 96176 to 96183. -/
theorem rows118 : run test 96176 8 = true := by decide +kernel
/-- Rows 96184 to 96191. -/
theorem rows119 : run test 96184 8 = true := by decide +kernel
/-- Rows 96192 to 96199. -/
theorem rows120 : run test 96192 8 = true := by decide +kernel
/-- Rows 96200 to 96207. -/
theorem rows121 : run test 96200 8 = true := by decide +kernel
/-- Rows 96208 to 96215. -/
theorem rows122 : run test 96208 8 = true := by decide +kernel
/-- Rows 96216 to 96223. -/
theorem rows123 : run test 96216 8 = true := by decide +kernel
/-- Rows 96224 to 96231. -/
theorem rows124 : run test 96224 8 = true := by decide +kernel
/-- Rows 96232 to 96239. -/
theorem rows125 : run test 96232 8 = true := by decide +kernel
/-- Rows 96240 to 96247. -/
theorem rows126 : run test 96240 8 = true := by decide +kernel
/-- Rows 96248 to 96255. -/
theorem rows127 : run test 96248 8 = true := by decide +kernel

/-- Rows 95232 to 95359 pass. -/
theorem upto0016 : Upto test 95232 128 :=
  Upto.nil (p := test) (a := 95232) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 95232 to 95487 pass. -/
theorem upto0032 : Upto test 95232 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 95232 to 95615 pass. -/
theorem upto0048 : Upto test 95232 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 95232 to 95743 pass. -/
theorem upto0064 : Upto test 95232 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 95232 to 95871 pass. -/
theorem upto0080 : Upto test 95232 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 95232 to 95999 pass. -/
theorem upto0096 : Upto test 95232 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 95232 to 96127 pass. -/
theorem upto0112 : Upto test 95232 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 95232 to 96255 pass. -/
theorem rows : Upto test 95232 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part093
