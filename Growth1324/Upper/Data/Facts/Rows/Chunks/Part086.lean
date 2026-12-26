import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part042
import Growth1324.Upper.Data.Rows.Outputs.Part047
import Growth1324.Upper.Data.Rows.Outputs.Part048
import Growth1324.Upper.Data.Rows.Outputs.Part052
import Growth1324.Upper.Data.Rows.Outputs.Part054
import Growth1324.Upper.Data.Rows.Outputs.Part056
import Growth1324.Upper.Data.Rows.Outputs.Part057
import Growth1324.Upper.Data.Rows.Outputs.Part058

/-! Rows 88064 to 89087 of the row test, window 86 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part086` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part086
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[300,301,319,333,334,338,343,344,345,346,347],[86],[37,39,41,42,43],
    [3298,3299,3300,3301,3302,3303,3304,3305,3306,3307,3308,3309,3310,3311,3312,3313,3314,3315,3316,3742,3743,3744,
    3745,3746,3747,3748,3749,3750,3751,3752,3753,3754,3755,3756,3757,3758,3759,3760,4093,4094,4096,4097,4098,4099,
    4100,4101,4102,4103,4104,4105,4106,4107,4108,4109,4110,4111,4239,4246,4376,4383,4390,4397,4404,4405,4406,4407,
    4408,4409,4410,4411,4412,4413,4414,4415,4416,4417,4418,4419,4420,4421,4422,4423,4424,4425,4426,4427,4428,4429,
    4430,4431,4432,4433,4434,4435,4436,4437,4438,4439,4440,4441,4442,4443,4444,4445,4446,4447,4448,4449,4450,4451,
    4452,4453,4454,4455,4456,4457,4458,4459,4460,4461,4462,4463,4464,4465,4466,4467,4468,4469,4470,4471,4472,4473,
    4474,4475,4476,4477,4478,4479,4480,4481,4482,4483,4484,4485,4486,4487,4488,4489,4490,4491,4492,4493,4494,4495,
    4496,4497,4498,4499,4500,4501,4502,4503,4504,4505,4506,4507,4508,4509,4510,4511,4512,4513,4514,4515,4516,4517,
    4518,4519,4520,4521,4522,4523,4524,4525,4526,4527,4528,4529,4530,4531,4532,4533,4534,4535],[42,43],[408],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 338 (.fork 319 (.fork 301 (.fork 300 (.one 300 Edges.chunk00300) (.one 301
    Edges.chunk00301)) (.one 319 Edges.chunk00319)) (.fork 334 (.fork 333 (.one 333 Edges.chunk00333) (.one 334
    Edges.chunk00334)) (.one 338 Edges.chunk00338))) (.fork 345 (.fork 344 (.fork 343 (.one 343 Edges.chunk00343)
    (.one 344 Edges.chunk00344)) (.one 345 Edges.chunk00345)) (.fork 346 (.one 346 Edges.chunk00346) (.one 347
    Edges.chunk00347))))
  gauge := ChunkTree.get (.one 86 Gauges.chunk00086)
  start := ChunkTree.get (.fork 41 (.fork 39 (.fork 37 (.one 37 OutputStarts.chunk00037) (.one 39
    OutputStarts.chunk00039)) (.one 41 OutputStarts.chunk00041)) (.fork 42 (.one 42 OutputStarts.chunk00042) (.one 43
    OutputStarts.chunk00043)))
  out := ChunkTree.get (.fork 4438 (.fork 4104 (.fork 3747 (.fork 3310 (.fork 3304 (.fork 3301 (.fork 3299
    (.fork 3298 (.one 3298 Outputs.chunk03298) (.one 3299 Outputs.chunk03299)) (.fork 3300 (.one 3300
    Outputs.chunk03300) (.one 3301 Outputs.chunk03301))) (.fork 3303 (.fork 3302 (.one 3302 Outputs.chunk03302)
    (.one 3303 Outputs.chunk03303)) (.one 3304 Outputs.chunk03304))) (.fork 3307 (.fork 3306 (.fork 3305 (.one 3305
    Outputs.chunk03305) (.one 3306 Outputs.chunk03306)) (.one 3307 Outputs.chunk03307)) (.fork 3309 (.fork 3308
    (.one 3308 Outputs.chunk03308) (.one 3309 Outputs.chunk03309)) (.one 3310 Outputs.chunk03310)))) (.fork 3316
    (.fork 3313 (.fork 3312 (.fork 3311 (.one 3311 Outputs.chunk03311) (.one 3312 Outputs.chunk03312)) (.one 3313
    Outputs.chunk03313)) (.fork 3315 (.fork 3314 (.one 3314 Outputs.chunk03314) (.one 3315 Outputs.chunk03315))
    (.one 3316 Outputs.chunk03316))) (.fork 3744 (.fork 3743 (.fork 3742 (.one 3742 Outputs.chunk03742) (.one 3743
    Outputs.chunk03743)) (.one 3744 Outputs.chunk03744)) (.fork 3746 (.fork 3745 (.one 3745 Outputs.chunk03745)
    (.one 3746 Outputs.chunk03746)) (.one 3747 Outputs.chunk03747))))) (.fork 3759 (.fork 3753 (.fork 3750
    (.fork 3749 (.fork 3748 (.one 3748 Outputs.chunk03748) (.one 3749 Outputs.chunk03749)) (.one 3750
    Outputs.chunk03750)) (.fork 3752 (.fork 3751 (.one 3751 Outputs.chunk03751) (.one 3752 Outputs.chunk03752))
    (.one 3753 Outputs.chunk03753))) (.fork 3756 (.fork 3755 (.fork 3754 (.one 3754 Outputs.chunk03754) (.one 3755
    Outputs.chunk03755)) (.one 3756 Outputs.chunk03756)) (.fork 3758 (.fork 3757 (.one 3757 Outputs.chunk03757)
    (.one 3758 Outputs.chunk03758)) (.one 3759 Outputs.chunk03759)))) (.fork 4098 (.fork 4094 (.fork 4093 (.fork 3760
    (.one 3760 Outputs.chunk03760) (.one 4093 Outputs.chunk04093)) (.one 4094 Outputs.chunk04094)) (.fork 4097
    (.fork 4096 (.one 4096 Outputs.chunk04096) (.one 4097 Outputs.chunk04097)) (.one 4098 Outputs.chunk04098)))
    (.fork 4101 (.fork 4100 (.fork 4099 (.one 4099 Outputs.chunk04099) (.one 4100 Outputs.chunk04100)) (.one 4101
    Outputs.chunk04101)) (.fork 4103 (.fork 4102 (.one 4102 Outputs.chunk04102) (.one 4103 Outputs.chunk04103))
    (.one 4104 Outputs.chunk04104)))))) (.fork 4414 (.fork 4390 (.fork 4110 (.fork 4107 (.fork 4106 (.fork 4105
    (.one 4105 Outputs.chunk04105) (.one 4106 Outputs.chunk04106)) (.one 4107 Outputs.chunk04107)) (.fork 4109
    (.fork 4108 (.one 4108 Outputs.chunk04108) (.one 4109 Outputs.chunk04109)) (.one 4110 Outputs.chunk04110)))
    (.fork 4246 (.fork 4239 (.fork 4111 (.one 4111 Outputs.chunk04111) (.one 4239 Outputs.chunk04239)) (.one 4246
    Outputs.chunk04246)) (.fork 4383 (.fork 4376 (.one 4376 Outputs.chunk04376) (.one 4383 Outputs.chunk04383))
    (.one 4390 Outputs.chunk04390)))) (.fork 4408 (.fork 4405 (.fork 4404 (.fork 4397 (.one 4397 Outputs.chunk04397)
    (.one 4404 Outputs.chunk04404)) (.one 4405 Outputs.chunk04405)) (.fork 4407 (.fork 4406 (.one 4406
    Outputs.chunk04406) (.one 4407 Outputs.chunk04407)) (.one 4408 Outputs.chunk04408))) (.fork 4411 (.fork 4410
    (.fork 4409 (.one 4409 Outputs.chunk04409) (.one 4410 Outputs.chunk04410)) (.one 4411 Outputs.chunk04411))
    (.fork 4413 (.fork 4412 (.one 4412 Outputs.chunk04412) (.one 4413 Outputs.chunk04413)) (.one 4414
    Outputs.chunk04414))))) (.fork 4426 (.fork 4420 (.fork 4417 (.fork 4416 (.fork 4415 (.one 4415
    Outputs.chunk04415) (.one 4416 Outputs.chunk04416)) (.one 4417 Outputs.chunk04417)) (.fork 4419 (.fork 4418
    (.one 4418 Outputs.chunk04418) (.one 4419 Outputs.chunk04419)) (.one 4420 Outputs.chunk04420))) (.fork 4423
    (.fork 4422 (.fork 4421 (.one 4421 Outputs.chunk04421) (.one 4422 Outputs.chunk04422)) (.one 4423
    Outputs.chunk04423)) (.fork 4425 (.fork 4424 (.one 4424 Outputs.chunk04424) (.one 4425 Outputs.chunk04425))
    (.one 4426 Outputs.chunk04426)))) (.fork 4432 (.fork 4429 (.fork 4428 (.fork 4427 (.one 4427 Outputs.chunk04427)
    (.one 4428 Outputs.chunk04428)) (.one 4429 Outputs.chunk04429)) (.fork 4431 (.fork 4430 (.one 4430
    Outputs.chunk04430) (.one 4431 Outputs.chunk04431)) (.one 4432 Outputs.chunk04432))) (.fork 4435 (.fork 4434
    (.fork 4433 (.one 4433 Outputs.chunk04433) (.one 4434 Outputs.chunk04434)) (.one 4435 Outputs.chunk04435))
    (.fork 4437 (.fork 4436 (.one 4436 Outputs.chunk04436) (.one 4437 Outputs.chunk04437)) (.one 4438
    Outputs.chunk04438))))))) (.fork 4487 (.fork 4463 (.fork 4451 (.fork 4445 (.fork 4442 (.fork 4440 (.fork 4439
    (.one 4439 Outputs.chunk04439) (.one 4440 Outputs.chunk04440)) (.fork 4441 (.one 4441 Outputs.chunk04441)
    (.one 4442 Outputs.chunk04442))) (.fork 4444 (.fork 4443 (.one 4443 Outputs.chunk04443) (.one 4444
    Outputs.chunk04444)) (.one 4445 Outputs.chunk04445))) (.fork 4448 (.fork 4447 (.fork 4446 (.one 4446
    Outputs.chunk04446) (.one 4447 Outputs.chunk04447)) (.one 4448 Outputs.chunk04448)) (.fork 4450 (.fork 4449
    (.one 4449 Outputs.chunk04449) (.one 4450 Outputs.chunk04450)) (.one 4451 Outputs.chunk04451)))) (.fork 4457
    (.fork 4454 (.fork 4453 (.fork 4452 (.one 4452 Outputs.chunk04452) (.one 4453 Outputs.chunk04453)) (.one 4454
    Outputs.chunk04454)) (.fork 4456 (.fork 4455 (.one 4455 Outputs.chunk04455) (.one 4456 Outputs.chunk04456))
    (.one 4457 Outputs.chunk04457))) (.fork 4460 (.fork 4459 (.fork 4458 (.one 4458 Outputs.chunk04458) (.one 4459
    Outputs.chunk04459)) (.one 4460 Outputs.chunk04460)) (.fork 4462 (.fork 4461 (.one 4461 Outputs.chunk04461)
    (.one 4462 Outputs.chunk04462)) (.one 4463 Outputs.chunk04463))))) (.fork 4475 (.fork 4469 (.fork 4466
    (.fork 4465 (.fork 4464 (.one 4464 Outputs.chunk04464) (.one 4465 Outputs.chunk04465)) (.one 4466
    Outputs.chunk04466)) (.fork 4468 (.fork 4467 (.one 4467 Outputs.chunk04467) (.one 4468 Outputs.chunk04468))
    (.one 4469 Outputs.chunk04469))) (.fork 4472 (.fork 4471 (.fork 4470 (.one 4470 Outputs.chunk04470) (.one 4471
    Outputs.chunk04471)) (.one 4472 Outputs.chunk04472)) (.fork 4474 (.fork 4473 (.one 4473 Outputs.chunk04473)
    (.one 4474 Outputs.chunk04474)) (.one 4475 Outputs.chunk04475)))) (.fork 4481 (.fork 4478 (.fork 4477 (.fork 4476
    (.one 4476 Outputs.chunk04476) (.one 4477 Outputs.chunk04477)) (.one 4478 Outputs.chunk04478)) (.fork 4480
    (.fork 4479 (.one 4479 Outputs.chunk04479) (.one 4480 Outputs.chunk04480)) (.one 4481 Outputs.chunk04481)))
    (.fork 4484 (.fork 4483 (.fork 4482 (.one 4482 Outputs.chunk04482) (.one 4483 Outputs.chunk04483)) (.one 4484
    Outputs.chunk04484)) (.fork 4486 (.fork 4485 (.one 4485 Outputs.chunk04485) (.one 4486 Outputs.chunk04486))
    (.one 4487 Outputs.chunk04487)))))) (.fork 4511 (.fork 4499 (.fork 4493 (.fork 4490 (.fork 4489 (.fork 4488
    (.one 4488 Outputs.chunk04488) (.one 4489 Outputs.chunk04489)) (.one 4490 Outputs.chunk04490)) (.fork 4492
    (.fork 4491 (.one 4491 Outputs.chunk04491) (.one 4492 Outputs.chunk04492)) (.one 4493 Outputs.chunk04493)))
    (.fork 4496 (.fork 4495 (.fork 4494 (.one 4494 Outputs.chunk04494) (.one 4495 Outputs.chunk04495)) (.one 4496
    Outputs.chunk04496)) (.fork 4498 (.fork 4497 (.one 4497 Outputs.chunk04497) (.one 4498 Outputs.chunk04498))
    (.one 4499 Outputs.chunk04499)))) (.fork 4505 (.fork 4502 (.fork 4501 (.fork 4500 (.one 4500 Outputs.chunk04500)
    (.one 4501 Outputs.chunk04501)) (.one 4502 Outputs.chunk04502)) (.fork 4504 (.fork 4503 (.one 4503
    Outputs.chunk04503) (.one 4504 Outputs.chunk04504)) (.one 4505 Outputs.chunk04505))) (.fork 4508 (.fork 4507
    (.fork 4506 (.one 4506 Outputs.chunk04506) (.one 4507 Outputs.chunk04507)) (.one 4508 Outputs.chunk04508))
    (.fork 4510 (.fork 4509 (.one 4509 Outputs.chunk04509) (.one 4510 Outputs.chunk04510)) (.one 4511
    Outputs.chunk04511))))) (.fork 4523 (.fork 4517 (.fork 4514 (.fork 4513 (.fork 4512 (.one 4512
    Outputs.chunk04512) (.one 4513 Outputs.chunk04513)) (.one 4514 Outputs.chunk04514)) (.fork 4516 (.fork 4515
    (.one 4515 Outputs.chunk04515) (.one 4516 Outputs.chunk04516)) (.one 4517 Outputs.chunk04517))) (.fork 4520
    (.fork 4519 (.fork 4518 (.one 4518 Outputs.chunk04518) (.one 4519 Outputs.chunk04519)) (.one 4520
    Outputs.chunk04520)) (.fork 4522 (.fork 4521 (.one 4521 Outputs.chunk04521) (.one 4522 Outputs.chunk04522))
    (.one 4523 Outputs.chunk04523)))) (.fork 4529 (.fork 4526 (.fork 4525 (.fork 4524 (.one 4524 Outputs.chunk04524)
    (.one 4525 Outputs.chunk04525)) (.one 4526 Outputs.chunk04526)) (.fork 4528 (.fork 4527 (.one 4527
    Outputs.chunk04527) (.one 4528 Outputs.chunk04528)) (.one 4529 Outputs.chunk04529))) (.fork 4532 (.fork 4531
    (.fork 4530 (.one 4530 Outputs.chunk04530) (.one 4531 Outputs.chunk04531)) (.one 4532 Outputs.chunk04532))
    (.fork 4534 (.fork 4533 (.one 4533 Outputs.chunk04533) (.one 4534 Outputs.chunk04534)) (.one 4535
    Outputs.chunk04535))))))))
  cstart := ChunkTree.get (.fork 42 (.one 42 CopyStarts.chunk00042) (.one 43 CopyStarts.chunk00043))
  copy := ChunkTree.get (.one 408 Copies.chunk00408)
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 88064 to 88071. -/
theorem rows000 : run test 88064 8 = true := by decide +kernel
/-- Rows 88072 to 88079. -/
theorem rows001 : run test 88072 8 = true := by decide +kernel
/-- Rows 88080 to 88087. -/
theorem rows002 : run test 88080 8 = true := by decide +kernel
/-- Rows 88088 to 88095. -/
theorem rows003 : run test 88088 8 = true := by decide +kernel
/-- Rows 88096 to 88103. -/
theorem rows004 : run test 88096 8 = true := by decide +kernel
/-- Rows 88104 to 88111. -/
theorem rows005 : run test 88104 8 = true := by decide +kernel
/-- Rows 88112 to 88119. -/
theorem rows006 : run test 88112 8 = true := by decide +kernel
/-- Rows 88120 to 88127. -/
theorem rows007 : run test 88120 8 = true := by decide +kernel
/-- Rows 88128 to 88135. -/
theorem rows008 : run test 88128 8 = true := by decide +kernel
/-- Rows 88136 to 88143. -/
theorem rows009 : run test 88136 8 = true := by decide +kernel
/-- Rows 88144 to 88151. -/
theorem rows010 : run test 88144 8 = true := by decide +kernel
/-- Rows 88152 to 88159. -/
theorem rows011 : run test 88152 8 = true := by decide +kernel
/-- Rows 88160 to 88167. -/
theorem rows012 : run test 88160 8 = true := by decide +kernel
/-- Rows 88168 to 88175. -/
theorem rows013 : run test 88168 8 = true := by decide +kernel
/-- Rows 88176 to 88183. -/
theorem rows014 : run test 88176 8 = true := by decide +kernel
/-- Rows 88184 to 88191. -/
theorem rows015 : run test 88184 8 = true := by decide +kernel
/-- Rows 88192 to 88199. -/
theorem rows016 : run test 88192 8 = true := by decide +kernel
/-- Rows 88200 to 88207. -/
theorem rows017 : run test 88200 8 = true := by decide +kernel
/-- Rows 88208 to 88215. -/
theorem rows018 : run test 88208 8 = true := by decide +kernel
/-- Rows 88216 to 88223. -/
theorem rows019 : run test 88216 8 = true := by decide +kernel
/-- Rows 88224 to 88231. -/
theorem rows020 : run test 88224 8 = true := by decide +kernel
/-- Rows 88232 to 88239. -/
theorem rows021 : run test 88232 8 = true := by decide +kernel
/-- Rows 88240 to 88247. -/
theorem rows022 : run test 88240 8 = true := by decide +kernel
/-- Rows 88248 to 88255. -/
theorem rows023 : run test 88248 8 = true := by decide +kernel
/-- Rows 88256 to 88263. -/
theorem rows024 : run test 88256 8 = true := by decide +kernel
/-- Rows 88264 to 88271. -/
theorem rows025 : run test 88264 8 = true := by decide +kernel
/-- Rows 88272 to 88279. -/
theorem rows026 : run test 88272 8 = true := by decide +kernel
/-- Rows 88280 to 88287. -/
theorem rows027 : run test 88280 8 = true := by decide +kernel
/-- Rows 88288 to 88295. -/
theorem rows028 : run test 88288 8 = true := by decide +kernel
/-- Rows 88296 to 88303. -/
theorem rows029 : run test 88296 8 = true := by decide +kernel
/-- Rows 88304 to 88311. -/
theorem rows030 : run test 88304 8 = true := by decide +kernel
/-- Rows 88312 to 88319. -/
theorem rows031 : run test 88312 8 = true := by decide +kernel
/-- Rows 88320 to 88327. -/
theorem rows032 : run test 88320 8 = true := by decide +kernel
/-- Rows 88328 to 88335. -/
theorem rows033 : run test 88328 8 = true := by decide +kernel
/-- Rows 88336 to 88343. -/
theorem rows034 : run test 88336 8 = true := by decide +kernel
/-- Rows 88344 to 88351. -/
theorem rows035 : run test 88344 8 = true := by decide +kernel
/-- Rows 88352 to 88359. -/
theorem rows036 : run test 88352 8 = true := by decide +kernel
/-- Rows 88360 to 88367. -/
theorem rows037 : run test 88360 8 = true := by decide +kernel
/-- Rows 88368 to 88375. -/
theorem rows038 : run test 88368 8 = true := by decide +kernel
/-- Rows 88376 to 88383. -/
theorem rows039 : run test 88376 8 = true := by decide +kernel
/-- Rows 88384 to 88391. -/
theorem rows040 : run test 88384 8 = true := by decide +kernel
/-- Rows 88392 to 88399. -/
theorem rows041 : run test 88392 8 = true := by decide +kernel
/-- Rows 88400 to 88407. -/
theorem rows042 : run test 88400 8 = true := by decide +kernel
/-- Rows 88408 to 88415. -/
theorem rows043 : run test 88408 8 = true := by decide +kernel
/-- Rows 88416 to 88423. -/
theorem rows044 : run test 88416 8 = true := by decide +kernel
/-- Rows 88424 to 88431. -/
theorem rows045 : run test 88424 8 = true := by decide +kernel
/-- Rows 88432 to 88439. -/
theorem rows046 : run test 88432 8 = true := by decide +kernel
/-- Rows 88440 to 88447. -/
theorem rows047 : run test 88440 8 = true := by decide +kernel
/-- Rows 88448 to 88455. -/
theorem rows048 : run test 88448 8 = true := by decide +kernel
/-- Rows 88456 to 88463. -/
theorem rows049 : run test 88456 8 = true := by decide +kernel
/-- Rows 88464 to 88471. -/
theorem rows050 : run test 88464 8 = true := by decide +kernel
/-- Rows 88472 to 88479. -/
theorem rows051 : run test 88472 8 = true := by decide +kernel
/-- Rows 88480 to 88487. -/
theorem rows052 : run test 88480 8 = true := by decide +kernel
/-- Rows 88488 to 88495. -/
theorem rows053 : run test 88488 8 = true := by decide +kernel
/-- Rows 88496 to 88503. -/
theorem rows054 : run test 88496 8 = true := by decide +kernel
/-- Rows 88504 to 88511. -/
theorem rows055 : run test 88504 8 = true := by decide +kernel
/-- Rows 88512 to 88519. -/
theorem rows056 : run test 88512 8 = true := by decide +kernel
/-- Rows 88520 to 88527. -/
theorem rows057 : run test 88520 8 = true := by decide +kernel
/-- Rows 88528 to 88535. -/
theorem rows058 : run test 88528 8 = true := by decide +kernel
/-- Rows 88536 to 88543. -/
theorem rows059 : run test 88536 8 = true := by decide +kernel
/-- Rows 88544 to 88551. -/
theorem rows060 : run test 88544 8 = true := by decide +kernel
/-- Rows 88552 to 88559. -/
theorem rows061 : run test 88552 8 = true := by decide +kernel
/-- Rows 88560 to 88567. -/
theorem rows062 : run test 88560 8 = true := by decide +kernel
/-- Rows 88568 to 88575. -/
theorem rows063 : run test 88568 8 = true := by decide +kernel
/-- Rows 88576 to 88583. -/
theorem rows064 : run test 88576 8 = true := by decide +kernel
/-- Rows 88584 to 88591. -/
theorem rows065 : run test 88584 8 = true := by decide +kernel
/-- Rows 88592 to 88599. -/
theorem rows066 : run test 88592 8 = true := by decide +kernel
/-- Rows 88600 to 88607. -/
theorem rows067 : run test 88600 8 = true := by decide +kernel
/-- Rows 88608 to 88615. -/
theorem rows068 : run test 88608 8 = true := by decide +kernel
/-- Rows 88616 to 88623. -/
theorem rows069 : run test 88616 8 = true := by decide +kernel
/-- Rows 88624 to 88631. -/
theorem rows070 : run test 88624 8 = true := by decide +kernel
/-- Rows 88632 to 88639. -/
theorem rows071 : run test 88632 8 = true := by decide +kernel
/-- Rows 88640 to 88647. -/
theorem rows072 : run test 88640 8 = true := by decide +kernel
/-- Rows 88648 to 88655. -/
theorem rows073 : run test 88648 8 = true := by decide +kernel
/-- Rows 88656 to 88663. -/
theorem rows074 : run test 88656 8 = true := by decide +kernel
/-- Rows 88664 to 88671. -/
theorem rows075 : run test 88664 8 = true := by decide +kernel
/-- Rows 88672 to 88679. -/
theorem rows076 : run test 88672 8 = true := by decide +kernel
/-- Rows 88680 to 88687. -/
theorem rows077 : run test 88680 8 = true := by decide +kernel
/-- Rows 88688 to 88695. -/
theorem rows078 : run test 88688 8 = true := by decide +kernel
/-- Rows 88696 to 88703. -/
theorem rows079 : run test 88696 8 = true := by decide +kernel
/-- Rows 88704 to 88711. -/
theorem rows080 : run test 88704 8 = true := by decide +kernel
/-- Rows 88712 to 88719. -/
theorem rows081 : run test 88712 8 = true := by decide +kernel
/-- Rows 88720 to 88727. -/
theorem rows082 : run test 88720 8 = true := by decide +kernel
/-- Rows 88728 to 88735. -/
theorem rows083 : run test 88728 8 = true := by decide +kernel
/-- Rows 88736 to 88743. -/
theorem rows084 : run test 88736 8 = true := by decide +kernel
/-- Rows 88744 to 88751. -/
theorem rows085 : run test 88744 8 = true := by decide +kernel
/-- Rows 88752 to 88759. -/
theorem rows086 : run test 88752 8 = true := by decide +kernel
/-- Rows 88760 to 88767. -/
theorem rows087 : run test 88760 8 = true := by decide +kernel
/-- Rows 88768 to 88775. -/
theorem rows088 : run test 88768 8 = true := by decide +kernel
/-- Rows 88776 to 88783. -/
theorem rows089 : run test 88776 8 = true := by decide +kernel
/-- Rows 88784 to 88791. -/
theorem rows090 : run test 88784 8 = true := by decide +kernel
/-- Rows 88792 to 88799. -/
theorem rows091 : run test 88792 8 = true := by decide +kernel
/-- Rows 88800 to 88807. -/
theorem rows092 : run test 88800 8 = true := by decide +kernel
/-- Rows 88808 to 88815. -/
theorem rows093 : run test 88808 8 = true := by decide +kernel
/-- Rows 88816 to 88823. -/
theorem rows094 : run test 88816 8 = true := by decide +kernel
/-- Rows 88824 to 88831. -/
theorem rows095 : run test 88824 8 = true := by decide +kernel
/-- Rows 88832 to 88839. -/
theorem rows096 : run test 88832 8 = true := by decide +kernel
/-- Rows 88840 to 88847. -/
theorem rows097 : run test 88840 8 = true := by decide +kernel
/-- Rows 88848 to 88855. -/
theorem rows098 : run test 88848 8 = true := by decide +kernel
/-- Rows 88856 to 88863. -/
theorem rows099 : run test 88856 8 = true := by decide +kernel
/-- Rows 88864 to 88871. -/
theorem rows100 : run test 88864 8 = true := by decide +kernel
/-- Rows 88872 to 88879. -/
theorem rows101 : run test 88872 8 = true := by decide +kernel
/-- Rows 88880 to 88887. -/
theorem rows102 : run test 88880 8 = true := by decide +kernel
/-- Rows 88888 to 88895. -/
theorem rows103 : run test 88888 8 = true := by decide +kernel
/-- Rows 88896 to 88903. -/
theorem rows104 : run test 88896 8 = true := by decide +kernel
/-- Rows 88904 to 88911. -/
theorem rows105 : run test 88904 8 = true := by decide +kernel
/-- Rows 88912 to 88919. -/
theorem rows106 : run test 88912 8 = true := by decide +kernel
/-- Rows 88920 to 88927. -/
theorem rows107 : run test 88920 8 = true := by decide +kernel
/-- Rows 88928 to 88935. -/
theorem rows108 : run test 88928 8 = true := by decide +kernel
/-- Rows 88936 to 88943. -/
theorem rows109 : run test 88936 8 = true := by decide +kernel
/-- Rows 88944 to 88951. -/
theorem rows110 : run test 88944 8 = true := by decide +kernel
/-- Rows 88952 to 88959. -/
theorem rows111 : run test 88952 8 = true := by decide +kernel
/-- Rows 88960 to 88967. -/
theorem rows112 : run test 88960 8 = true := by decide +kernel
/-- Rows 88968 to 88975. -/
theorem rows113 : run test 88968 8 = true := by decide +kernel
/-- Rows 88976 to 88983. -/
theorem rows114 : run test 88976 8 = true := by decide +kernel
/-- Rows 88984 to 88991. -/
theorem rows115 : run test 88984 8 = true := by decide +kernel
/-- Rows 88992 to 88999. -/
theorem rows116 : run test 88992 8 = true := by decide +kernel
/-- Rows 89000 to 89007. -/
theorem rows117 : run test 89000 8 = true := by decide +kernel
/-- Rows 89008 to 89015. -/
theorem rows118 : run test 89008 8 = true := by decide +kernel
/-- Rows 89016 to 89023. -/
theorem rows119 : run test 89016 8 = true := by decide +kernel
/-- Rows 89024 to 89031. -/
theorem rows120 : run test 89024 8 = true := by decide +kernel
/-- Rows 89032 to 89039. -/
theorem rows121 : run test 89032 8 = true := by decide +kernel
/-- Rows 89040 to 89047. -/
theorem rows122 : run test 89040 8 = true := by decide +kernel
/-- Rows 89048 to 89055. -/
theorem rows123 : run test 89048 8 = true := by decide +kernel
/-- Rows 89056 to 89063. -/
theorem rows124 : run test 89056 8 = true := by decide +kernel
/-- Rows 89064 to 89071. -/
theorem rows125 : run test 89064 8 = true := by decide +kernel
/-- Rows 89072 to 89079. -/
theorem rows126 : run test 89072 8 = true := by decide +kernel
/-- Rows 89080 to 89087. -/
theorem rows127 : run test 89080 8 = true := by decide +kernel

/-- Rows 88064 to 88191 pass. -/
theorem upto0016 : Upto test 88064 128 :=
  Upto.nil (p := test) (a := 88064) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 88064 to 88319 pass. -/
theorem upto0032 : Upto test 88064 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 88064 to 88447 pass. -/
theorem upto0048 : Upto test 88064 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 88064 to 88575 pass. -/
theorem upto0064 : Upto test 88064 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 88064 to 88703 pass. -/
theorem upto0080 : Upto test 88064 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 88064 to 88831 pass. -/
theorem upto0096 : Upto test 88064 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 88064 to 88959 pass. -/
theorem upto0112 : Upto test 88064 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 88064 to 89087 pass. -/
theorem rows : Upto test 88064 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part086
