import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part055
import Growth1324.Upper.Data.Rows.Outputs.Part056
import Growth1324.Upper.Data.Rows.Outputs.Part074
import Growth1324.Upper.Data.Rows.Outputs.Part077
import Growth1324.Upper.Data.Rows.Outputs.Part078
import Growth1324.Upper.Data.Rows.Outputs.Part079
import Growth1324.Upper.Data.Rows.Outputs.Part080

/-! Rows 111616 to 112639 of the row test, window 109 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part109` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part109
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[340,341,342,343,344,418,429,433,435,436,437,438,439],[109],[42,43,52,
    53,54,55],[4302,4303,4304,4305,4306,4307,4308,4309,4310,4311,4312,4313,4314,4315,4316,4317,4318,4319,4320,4321,
    4322,4323,4324,4325,4326,4327,4328,4329,4330,4331,4332,4333,4334,4335,4336,4337,4338,4339,4340,4341,4342,4343,
    4344,4345,4346,4347,4348,4349,4350,4351,4352,4353,4354,4355,4356,4357,4358,4359,4360,4361,4362,4363,4364,4365,
    4366,4367,4368,4369,4370,4371,4372,4373,4374,4375,4376,4377,4378,4379,4380,4381,4382,4383,4384,4385,4386,4387,
    4388,4389,4390,4391,4392,4393,4394,4395,4396,4397,4398,4399,4400,4401,4402,4403,4404,4405,4406,4407,4408,4409,
    4410,4411,4412,4413,4414,4415,4416,4417,4418,4419,4420,4421,4422,4423,4424,4425,4426,4427,4428,4429,4430,5787,
    5788,5789,5790,5791,5792,5793,5794,5795,5796,5797,5798,5799,5800,5801,5802,5803,5804,5805,6023,6024,6025,6026,
    6027,6028,6029,6030,6031,6032,6034,6035,6036,6037,6038,6039,6040,6041,6151,6158,6166,6209,6216,6223,6230,6231,
    6232,6233,6234,6235,6236,6237,6238,6239,6240,6241,6242,6243,6244,6245,6246,6247,6248,6249,6250,6251,6252,6253,
    6254,6255,6256,6257,6258,6259,6260,6261,6262,6263,6264,6265],[54,55],[],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 429 (.fork 343 (.fork 341 (.fork 340 (.one 340 Edges.chunk00340) (.one 341
    Edges.chunk00341)) (.fork 342 (.one 342 Edges.chunk00342) (.one 343 Edges.chunk00343))) (.fork 418 (.fork 344
    (.one 344 Edges.chunk00344) (.one 418 Edges.chunk00418)) (.one 429 Edges.chunk00429))) (.fork 436 (.fork 435
    (.fork 433 (.one 433 Edges.chunk00433) (.one 435 Edges.chunk00435)) (.one 436 Edges.chunk00436)) (.fork 438
    (.fork 437 (.one 437 Edges.chunk00437) (.one 438 Edges.chunk00438)) (.one 439 Edges.chunk00439))))
  gauge := ChunkTree.get (.one 109 Gauges.chunk00109)
  start := ChunkTree.get (.fork 52 (.fork 43 (.fork 42 (.one 42 OutputStarts.chunk00042) (.one 43
    OutputStarts.chunk00043)) (.one 52 OutputStarts.chunk00052)) (.fork 54 (.fork 53 (.one 53
    OutputStarts.chunk00053) (.one 54 OutputStarts.chunk00054)) (.one 55 OutputStarts.chunk00055)))
  out := ChunkTree.get (.fork 4405 (.fork 4353 (.fork 4327 (.fork 4314 (.fork 4308 (.fork 4305 (.fork 4303
    (.fork 4302 (.one 4302 Outputs.chunk04302) (.one 4303 Outputs.chunk04303)) (.fork 4304 (.one 4304
    Outputs.chunk04304) (.one 4305 Outputs.chunk04305))) (.fork 4307 (.fork 4306 (.one 4306 Outputs.chunk04306)
    (.one 4307 Outputs.chunk04307)) (.one 4308 Outputs.chunk04308))) (.fork 4311 (.fork 4310 (.fork 4309 (.one 4309
    Outputs.chunk04309) (.one 4310 Outputs.chunk04310)) (.one 4311 Outputs.chunk04311)) (.fork 4313 (.fork 4312
    (.one 4312 Outputs.chunk04312) (.one 4313 Outputs.chunk04313)) (.one 4314 Outputs.chunk04314)))) (.fork 4321
    (.fork 4318 (.fork 4316 (.fork 4315 (.one 4315 Outputs.chunk04315) (.one 4316 Outputs.chunk04316)) (.fork 4317
    (.one 4317 Outputs.chunk04317) (.one 4318 Outputs.chunk04318))) (.fork 4320 (.fork 4319 (.one 4319
    Outputs.chunk04319) (.one 4320 Outputs.chunk04320)) (.one 4321 Outputs.chunk04321))) (.fork 4324 (.fork 4323
    (.fork 4322 (.one 4322 Outputs.chunk04322) (.one 4323 Outputs.chunk04323)) (.one 4324 Outputs.chunk04324))
    (.fork 4326 (.fork 4325 (.one 4325 Outputs.chunk04325) (.one 4326 Outputs.chunk04326)) (.one 4327
    Outputs.chunk04327))))) (.fork 4340 (.fork 4334 (.fork 4331 (.fork 4329 (.fork 4328 (.one 4328
    Outputs.chunk04328) (.one 4329 Outputs.chunk04329)) (.fork 4330 (.one 4330 Outputs.chunk04330) (.one 4331
    Outputs.chunk04331))) (.fork 4333 (.fork 4332 (.one 4332 Outputs.chunk04332) (.one 4333 Outputs.chunk04333))
    (.one 4334 Outputs.chunk04334))) (.fork 4337 (.fork 4336 (.fork 4335 (.one 4335 Outputs.chunk04335) (.one 4336
    Outputs.chunk04336)) (.one 4337 Outputs.chunk04337)) (.fork 4339 (.fork 4338 (.one 4338 Outputs.chunk04338)
    (.one 4339 Outputs.chunk04339)) (.one 4340 Outputs.chunk04340)))) (.fork 4347 (.fork 4344 (.fork 4342 (.fork 4341
    (.one 4341 Outputs.chunk04341) (.one 4342 Outputs.chunk04342)) (.fork 4343 (.one 4343 Outputs.chunk04343)
    (.one 4344 Outputs.chunk04344))) (.fork 4346 (.fork 4345 (.one 4345 Outputs.chunk04345) (.one 4346
    Outputs.chunk04346)) (.one 4347 Outputs.chunk04347))) (.fork 4350 (.fork 4349 (.fork 4348 (.one 4348
    Outputs.chunk04348) (.one 4349 Outputs.chunk04349)) (.one 4350 Outputs.chunk04350)) (.fork 4352 (.fork 4351
    (.one 4351 Outputs.chunk04351) (.one 4352 Outputs.chunk04352)) (.one 4353 Outputs.chunk04353)))))) (.fork 4379
    (.fork 4366 (.fork 4360 (.fork 4357 (.fork 4355 (.fork 4354 (.one 4354 Outputs.chunk04354) (.one 4355
    Outputs.chunk04355)) (.fork 4356 (.one 4356 Outputs.chunk04356) (.one 4357 Outputs.chunk04357))) (.fork 4359
    (.fork 4358 (.one 4358 Outputs.chunk04358) (.one 4359 Outputs.chunk04359)) (.one 4360 Outputs.chunk04360)))
    (.fork 4363 (.fork 4362 (.fork 4361 (.one 4361 Outputs.chunk04361) (.one 4362 Outputs.chunk04362)) (.one 4363
    Outputs.chunk04363)) (.fork 4365 (.fork 4364 (.one 4364 Outputs.chunk04364) (.one 4365 Outputs.chunk04365))
    (.one 4366 Outputs.chunk04366)))) (.fork 4373 (.fork 4370 (.fork 4368 (.fork 4367 (.one 4367 Outputs.chunk04367)
    (.one 4368 Outputs.chunk04368)) (.fork 4369 (.one 4369 Outputs.chunk04369) (.one 4370 Outputs.chunk04370)))
    (.fork 4372 (.fork 4371 (.one 4371 Outputs.chunk04371) (.one 4372 Outputs.chunk04372)) (.one 4373
    Outputs.chunk04373))) (.fork 4376 (.fork 4375 (.fork 4374 (.one 4374 Outputs.chunk04374) (.one 4375
    Outputs.chunk04375)) (.one 4376 Outputs.chunk04376)) (.fork 4378 (.fork 4377 (.one 4377 Outputs.chunk04377)
    (.one 4378 Outputs.chunk04378)) (.one 4379 Outputs.chunk04379))))) (.fork 4392 (.fork 4386 (.fork 4383
    (.fork 4381 (.fork 4380 (.one 4380 Outputs.chunk04380) (.one 4381 Outputs.chunk04381)) (.fork 4382 (.one 4382
    Outputs.chunk04382) (.one 4383 Outputs.chunk04383))) (.fork 4385 (.fork 4384 (.one 4384 Outputs.chunk04384)
    (.one 4385 Outputs.chunk04385)) (.one 4386 Outputs.chunk04386))) (.fork 4389 (.fork 4388 (.fork 4387 (.one 4387
    Outputs.chunk04387) (.one 4388 Outputs.chunk04388)) (.one 4389 Outputs.chunk04389)) (.fork 4391 (.fork 4390
    (.one 4390 Outputs.chunk04390) (.one 4391 Outputs.chunk04391)) (.one 4392 Outputs.chunk04392)))) (.fork 4399
    (.fork 4396 (.fork 4394 (.fork 4393 (.one 4393 Outputs.chunk04393) (.one 4394 Outputs.chunk04394)) (.fork 4395
    (.one 4395 Outputs.chunk04395) (.one 4396 Outputs.chunk04396))) (.fork 4398 (.fork 4397 (.one 4397
    Outputs.chunk04397) (.one 4398 Outputs.chunk04398)) (.one 4399 Outputs.chunk04399))) (.fork 4402 (.fork 4401
    (.fork 4400 (.one 4400 Outputs.chunk04400) (.one 4401 Outputs.chunk04401)) (.one 4402 Outputs.chunk04402))
    (.fork 4404 (.fork 4403 (.one 4403 Outputs.chunk04403) (.one 4404 Outputs.chunk04404)) (.one 4405
    Outputs.chunk04405))))))) (.fork 6030 (.fork 5787 (.fork 4418 (.fork 4412 (.fork 4409 (.fork 4407 (.fork 4406
    (.one 4406 Outputs.chunk04406) (.one 4407 Outputs.chunk04407)) (.fork 4408 (.one 4408 Outputs.chunk04408)
    (.one 4409 Outputs.chunk04409))) (.fork 4411 (.fork 4410 (.one 4410 Outputs.chunk04410) (.one 4411
    Outputs.chunk04411)) (.one 4412 Outputs.chunk04412))) (.fork 4415 (.fork 4414 (.fork 4413 (.one 4413
    Outputs.chunk04413) (.one 4414 Outputs.chunk04414)) (.one 4415 Outputs.chunk04415)) (.fork 4417 (.fork 4416
    (.one 4416 Outputs.chunk04416) (.one 4417 Outputs.chunk04417)) (.one 4418 Outputs.chunk04418)))) (.fork 4425
    (.fork 4422 (.fork 4420 (.fork 4419 (.one 4419 Outputs.chunk04419) (.one 4420 Outputs.chunk04420)) (.fork 4421
    (.one 4421 Outputs.chunk04421) (.one 4422 Outputs.chunk04422))) (.fork 4424 (.fork 4423 (.one 4423
    Outputs.chunk04423) (.one 4424 Outputs.chunk04424)) (.one 4425 Outputs.chunk04425))) (.fork 4428 (.fork 4427
    (.fork 4426 (.one 4426 Outputs.chunk04426) (.one 4427 Outputs.chunk04427)) (.one 4428 Outputs.chunk04428))
    (.fork 4430 (.fork 4429 (.one 4429 Outputs.chunk04429) (.one 4430 Outputs.chunk04430)) (.one 5787
    Outputs.chunk05787))))) (.fork 5800 (.fork 5794 (.fork 5791 (.fork 5789 (.fork 5788 (.one 5788
    Outputs.chunk05788) (.one 5789 Outputs.chunk05789)) (.fork 5790 (.one 5790 Outputs.chunk05790) (.one 5791
    Outputs.chunk05791))) (.fork 5793 (.fork 5792 (.one 5792 Outputs.chunk05792) (.one 5793 Outputs.chunk05793))
    (.one 5794 Outputs.chunk05794))) (.fork 5797 (.fork 5796 (.fork 5795 (.one 5795 Outputs.chunk05795) (.one 5796
    Outputs.chunk05796)) (.one 5797 Outputs.chunk05797)) (.fork 5799 (.fork 5798 (.one 5798 Outputs.chunk05798)
    (.one 5799 Outputs.chunk05799)) (.one 5800 Outputs.chunk05800)))) (.fork 6024 (.fork 5804 (.fork 5802 (.fork 5801
    (.one 5801 Outputs.chunk05801) (.one 5802 Outputs.chunk05802)) (.fork 5803 (.one 5803 Outputs.chunk05803)
    (.one 5804 Outputs.chunk05804))) (.fork 6023 (.fork 5805 (.one 5805 Outputs.chunk05805) (.one 6023
    Outputs.chunk06023)) (.one 6024 Outputs.chunk06024))) (.fork 6027 (.fork 6026 (.fork 6025 (.one 6025
    Outputs.chunk06025) (.one 6026 Outputs.chunk06026)) (.one 6027 Outputs.chunk06027)) (.fork 6029 (.fork 6028
    (.one 6028 Outputs.chunk06028) (.one 6029 Outputs.chunk06029)) (.one 6030 Outputs.chunk06030)))))) (.fork 6239
    (.fork 6166 (.fork 6038 (.fork 6035 (.fork 6032 (.fork 6031 (.one 6031 Outputs.chunk06031) (.one 6032
    Outputs.chunk06032)) (.fork 6034 (.one 6034 Outputs.chunk06034) (.one 6035 Outputs.chunk06035))) (.fork 6037
    (.fork 6036 (.one 6036 Outputs.chunk06036) (.one 6037 Outputs.chunk06037)) (.one 6038 Outputs.chunk06038)))
    (.fork 6041 (.fork 6040 (.fork 6039 (.one 6039 Outputs.chunk06039) (.one 6040 Outputs.chunk06040)) (.one 6041
    Outputs.chunk06041)) (.fork 6158 (.fork 6151 (.one 6151 Outputs.chunk06151) (.one 6158 Outputs.chunk06158))
    (.one 6166 Outputs.chunk06166)))) (.fork 6233 (.fork 6230 (.fork 6216 (.fork 6209 (.one 6209 Outputs.chunk06209)
    (.one 6216 Outputs.chunk06216)) (.fork 6223 (.one 6223 Outputs.chunk06223) (.one 6230 Outputs.chunk06230)))
    (.fork 6232 (.fork 6231 (.one 6231 Outputs.chunk06231) (.one 6232 Outputs.chunk06232)) (.one 6233
    Outputs.chunk06233))) (.fork 6236 (.fork 6235 (.fork 6234 (.one 6234 Outputs.chunk06234) (.one 6235
    Outputs.chunk06235)) (.one 6236 Outputs.chunk06236)) (.fork 6238 (.fork 6237 (.one 6237 Outputs.chunk06237)
    (.one 6238 Outputs.chunk06238)) (.one 6239 Outputs.chunk06239))))) (.fork 6252 (.fork 6246 (.fork 6243
    (.fork 6241 (.fork 6240 (.one 6240 Outputs.chunk06240) (.one 6241 Outputs.chunk06241)) (.fork 6242 (.one 6242
    Outputs.chunk06242) (.one 6243 Outputs.chunk06243))) (.fork 6245 (.fork 6244 (.one 6244 Outputs.chunk06244)
    (.one 6245 Outputs.chunk06245)) (.one 6246 Outputs.chunk06246))) (.fork 6249 (.fork 6248 (.fork 6247 (.one 6247
    Outputs.chunk06247) (.one 6248 Outputs.chunk06248)) (.one 6249 Outputs.chunk06249)) (.fork 6251 (.fork 6250
    (.one 6250 Outputs.chunk06250) (.one 6251 Outputs.chunk06251)) (.one 6252 Outputs.chunk06252)))) (.fork 6259
    (.fork 6256 (.fork 6254 (.fork 6253 (.one 6253 Outputs.chunk06253) (.one 6254 Outputs.chunk06254)) (.fork 6255
    (.one 6255 Outputs.chunk06255) (.one 6256 Outputs.chunk06256))) (.fork 6258 (.fork 6257 (.one 6257
    Outputs.chunk06257) (.one 6258 Outputs.chunk06258)) (.one 6259 Outputs.chunk06259))) (.fork 6262 (.fork 6261
    (.fork 6260 (.one 6260 Outputs.chunk06260) (.one 6261 Outputs.chunk06261)) (.one 6262 Outputs.chunk06262))
    (.fork 6264 (.fork 6263 (.one 6263 Outputs.chunk06263) (.one 6264 Outputs.chunk06264)) (.one 6265
    Outputs.chunk06265))))))))
  cstart := ChunkTree.get (.fork 54 (.one 54 CopyStarts.chunk00054) (.one 55 CopyStarts.chunk00055))
  copy := ChunkTree.get .none
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 111616 to 111623. -/
theorem rows000 : run test 111616 8 = true := by decide +kernel
/-- Rows 111624 to 111631. -/
theorem rows001 : run test 111624 8 = true := by decide +kernel
/-- Rows 111632 to 111639. -/
theorem rows002 : run test 111632 8 = true := by decide +kernel
/-- Rows 111640 to 111647. -/
theorem rows003 : run test 111640 8 = true := by decide +kernel
/-- Rows 111648 to 111655. -/
theorem rows004 : run test 111648 8 = true := by decide +kernel
/-- Rows 111656 to 111663. -/
theorem rows005 : run test 111656 8 = true := by decide +kernel
/-- Rows 111664 to 111671. -/
theorem rows006 : run test 111664 8 = true := by decide +kernel
/-- Rows 111672 to 111679. -/
theorem rows007 : run test 111672 8 = true := by decide +kernel
/-- Rows 111680 to 111687. -/
theorem rows008 : run test 111680 8 = true := by decide +kernel
/-- Rows 111688 to 111695. -/
theorem rows009 : run test 111688 8 = true := by decide +kernel
/-- Rows 111696 to 111703. -/
theorem rows010 : run test 111696 8 = true := by decide +kernel
/-- Rows 111704 to 111711. -/
theorem rows011 : run test 111704 8 = true := by decide +kernel
/-- Rows 111712 to 111719. -/
theorem rows012 : run test 111712 8 = true := by decide +kernel
/-- Rows 111720 to 111727. -/
theorem rows013 : run test 111720 8 = true := by decide +kernel
/-- Rows 111728 to 111735. -/
theorem rows014 : run test 111728 8 = true := by decide +kernel
/-- Rows 111736 to 111743. -/
theorem rows015 : run test 111736 8 = true := by decide +kernel
/-- Rows 111744 to 111751. -/
theorem rows016 : run test 111744 8 = true := by decide +kernel
/-- Rows 111752 to 111759. -/
theorem rows017 : run test 111752 8 = true := by decide +kernel
/-- Rows 111760 to 111767. -/
theorem rows018 : run test 111760 8 = true := by decide +kernel
/-- Rows 111768 to 111775. -/
theorem rows019 : run test 111768 8 = true := by decide +kernel
/-- Rows 111776 to 111783. -/
theorem rows020 : run test 111776 8 = true := by decide +kernel
/-- Rows 111784 to 111791. -/
theorem rows021 : run test 111784 8 = true := by decide +kernel
/-- Rows 111792 to 111799. -/
theorem rows022 : run test 111792 8 = true := by decide +kernel
/-- Rows 111800 to 111807. -/
theorem rows023 : run test 111800 8 = true := by decide +kernel
/-- Rows 111808 to 111815. -/
theorem rows024 : run test 111808 8 = true := by decide +kernel
/-- Rows 111816 to 111823. -/
theorem rows025 : run test 111816 8 = true := by decide +kernel
/-- Rows 111824 to 111831. -/
theorem rows026 : run test 111824 8 = true := by decide +kernel
/-- Rows 111832 to 111839. -/
theorem rows027 : run test 111832 8 = true := by decide +kernel
/-- Rows 111840 to 111847. -/
theorem rows028 : run test 111840 8 = true := by decide +kernel
/-- Rows 111848 to 111855. -/
theorem rows029 : run test 111848 8 = true := by decide +kernel
/-- Rows 111856 to 111863. -/
theorem rows030 : run test 111856 8 = true := by decide +kernel
/-- Rows 111864 to 111871. -/
theorem rows031 : run test 111864 8 = true := by decide +kernel
/-- Rows 111872 to 111879. -/
theorem rows032 : run test 111872 8 = true := by decide +kernel
/-- Rows 111880 to 111887. -/
theorem rows033 : run test 111880 8 = true := by decide +kernel
/-- Rows 111888 to 111895. -/
theorem rows034 : run test 111888 8 = true := by decide +kernel
/-- Rows 111896 to 111903. -/
theorem rows035 : run test 111896 8 = true := by decide +kernel
/-- Rows 111904 to 111911. -/
theorem rows036 : run test 111904 8 = true := by decide +kernel
/-- Rows 111912 to 111919. -/
theorem rows037 : run test 111912 8 = true := by decide +kernel
/-- Rows 111920 to 111927. -/
theorem rows038 : run test 111920 8 = true := by decide +kernel
/-- Rows 111928 to 111935. -/
theorem rows039 : run test 111928 8 = true := by decide +kernel
/-- Rows 111936 to 111943. -/
theorem rows040 : run test 111936 8 = true := by decide +kernel
/-- Rows 111944 to 111951. -/
theorem rows041 : run test 111944 8 = true := by decide +kernel
/-- Rows 111952 to 111959. -/
theorem rows042 : run test 111952 8 = true := by decide +kernel
/-- Rows 111960 to 111967. -/
theorem rows043 : run test 111960 8 = true := by decide +kernel
/-- Rows 111968 to 111975. -/
theorem rows044 : run test 111968 8 = true := by decide +kernel
/-- Rows 111976 to 111983. -/
theorem rows045 : run test 111976 8 = true := by decide +kernel
/-- Rows 111984 to 111991. -/
theorem rows046 : run test 111984 8 = true := by decide +kernel
/-- Rows 111992 to 111999. -/
theorem rows047 : run test 111992 8 = true := by decide +kernel
/-- Rows 112000 to 112007. -/
theorem rows048 : run test 112000 8 = true := by decide +kernel
/-- Rows 112008 to 112015. -/
theorem rows049 : run test 112008 8 = true := by decide +kernel
/-- Rows 112016 to 112023. -/
theorem rows050 : run test 112016 8 = true := by decide +kernel
/-- Rows 112024 to 112031. -/
theorem rows051 : run test 112024 8 = true := by decide +kernel
/-- Rows 112032 to 112039. -/
theorem rows052 : run test 112032 8 = true := by decide +kernel
/-- Rows 112040 to 112047. -/
theorem rows053 : run test 112040 8 = true := by decide +kernel
/-- Rows 112048 to 112055. -/
theorem rows054 : run test 112048 8 = true := by decide +kernel
/-- Rows 112056 to 112063. -/
theorem rows055 : run test 112056 8 = true := by decide +kernel
/-- Rows 112064 to 112071. -/
theorem rows056 : run test 112064 8 = true := by decide +kernel
/-- Rows 112072 to 112079. -/
theorem rows057 : run test 112072 8 = true := by decide +kernel
/-- Rows 112080 to 112087. -/
theorem rows058 : run test 112080 8 = true := by decide +kernel
/-- Rows 112088 to 112095. -/
theorem rows059 : run test 112088 8 = true := by decide +kernel
/-- Rows 112096 to 112103. -/
theorem rows060 : run test 112096 8 = true := by decide +kernel
/-- Rows 112104 to 112111. -/
theorem rows061 : run test 112104 8 = true := by decide +kernel
/-- Rows 112112 to 112119. -/
theorem rows062 : run test 112112 8 = true := by decide +kernel
/-- Rows 112120 to 112127. -/
theorem rows063 : run test 112120 8 = true := by decide +kernel
/-- Rows 112128 to 112135. -/
theorem rows064 : run test 112128 8 = true := by decide +kernel
/-- Rows 112136 to 112143. -/
theorem rows065 : run test 112136 8 = true := by decide +kernel
/-- Rows 112144 to 112151. -/
theorem rows066 : run test 112144 8 = true := by decide +kernel
/-- Rows 112152 to 112159. -/
theorem rows067 : run test 112152 8 = true := by decide +kernel
/-- Rows 112160 to 112167. -/
theorem rows068 : run test 112160 8 = true := by decide +kernel
/-- Rows 112168 to 112175. -/
theorem rows069 : run test 112168 8 = true := by decide +kernel
/-- Rows 112176 to 112183. -/
theorem rows070 : run test 112176 8 = true := by decide +kernel
/-- Rows 112184 to 112191. -/
theorem rows071 : run test 112184 8 = true := by decide +kernel
/-- Rows 112192 to 112199. -/
theorem rows072 : run test 112192 8 = true := by decide +kernel
/-- Rows 112200 to 112207. -/
theorem rows073 : run test 112200 8 = true := by decide +kernel
/-- Rows 112208 to 112215. -/
theorem rows074 : run test 112208 8 = true := by decide +kernel
/-- Rows 112216 to 112223. -/
theorem rows075 : run test 112216 8 = true := by decide +kernel
/-- Rows 112224 to 112231. -/
theorem rows076 : run test 112224 8 = true := by decide +kernel
/-- Rows 112232 to 112239. -/
theorem rows077 : run test 112232 8 = true := by decide +kernel
/-- Rows 112240 to 112247. -/
theorem rows078 : run test 112240 8 = true := by decide +kernel
/-- Rows 112248 to 112255. -/
theorem rows079 : run test 112248 8 = true := by decide +kernel
/-- Rows 112256 to 112263. -/
theorem rows080 : run test 112256 8 = true := by decide +kernel
/-- Rows 112264 to 112271. -/
theorem rows081 : run test 112264 8 = true := by decide +kernel
/-- Rows 112272 to 112279. -/
theorem rows082 : run test 112272 8 = true := by decide +kernel
/-- Rows 112280 to 112287. -/
theorem rows083 : run test 112280 8 = true := by decide +kernel
/-- Rows 112288 to 112295. -/
theorem rows084 : run test 112288 8 = true := by decide +kernel
/-- Rows 112296 to 112303. -/
theorem rows085 : run test 112296 8 = true := by decide +kernel
/-- Rows 112304 to 112311. -/
theorem rows086 : run test 112304 8 = true := by decide +kernel
/-- Rows 112312 to 112319. -/
theorem rows087 : run test 112312 8 = true := by decide +kernel
/-- Rows 112320 to 112327. -/
theorem rows088 : run test 112320 8 = true := by decide +kernel
/-- Rows 112328 to 112335. -/
theorem rows089 : run test 112328 8 = true := by decide +kernel
/-- Rows 112336 to 112343. -/
theorem rows090 : run test 112336 8 = true := by decide +kernel
/-- Rows 112344 to 112351. -/
theorem rows091 : run test 112344 8 = true := by decide +kernel
/-- Rows 112352 to 112359. -/
theorem rows092 : run test 112352 8 = true := by decide +kernel
/-- Rows 112360 to 112367. -/
theorem rows093 : run test 112360 8 = true := by decide +kernel
/-- Rows 112368 to 112375. -/
theorem rows094 : run test 112368 8 = true := by decide +kernel
/-- Rows 112376 to 112383. -/
theorem rows095 : run test 112376 8 = true := by decide +kernel
/-- Rows 112384 to 112391. -/
theorem rows096 : run test 112384 8 = true := by decide +kernel
/-- Rows 112392 to 112399. -/
theorem rows097 : run test 112392 8 = true := by decide +kernel
/-- Rows 112400 to 112407. -/
theorem rows098 : run test 112400 8 = true := by decide +kernel
/-- Rows 112408 to 112415. -/
theorem rows099 : run test 112408 8 = true := by decide +kernel
/-- Rows 112416 to 112423. -/
theorem rows100 : run test 112416 8 = true := by decide +kernel
/-- Rows 112424 to 112431. -/
theorem rows101 : run test 112424 8 = true := by decide +kernel
/-- Rows 112432 to 112439. -/
theorem rows102 : run test 112432 8 = true := by decide +kernel
/-- Rows 112440 to 112447. -/
theorem rows103 : run test 112440 8 = true := by decide +kernel
/-- Rows 112448 to 112455. -/
theorem rows104 : run test 112448 8 = true := by decide +kernel
/-- Rows 112456 to 112463. -/
theorem rows105 : run test 112456 8 = true := by decide +kernel
/-- Rows 112464 to 112471. -/
theorem rows106 : run test 112464 8 = true := by decide +kernel
/-- Rows 112472 to 112479. -/
theorem rows107 : run test 112472 8 = true := by decide +kernel
/-- Rows 112480 to 112487. -/
theorem rows108 : run test 112480 8 = true := by decide +kernel
/-- Rows 112488 to 112495. -/
theorem rows109 : run test 112488 8 = true := by decide +kernel
/-- Rows 112496 to 112503. -/
theorem rows110 : run test 112496 8 = true := by decide +kernel
/-- Rows 112504 to 112511. -/
theorem rows111 : run test 112504 8 = true := by decide +kernel
/-- Rows 112512 to 112519. -/
theorem rows112 : run test 112512 8 = true := by decide +kernel
/-- Rows 112520 to 112527. -/
theorem rows113 : run test 112520 8 = true := by decide +kernel
/-- Rows 112528 to 112535. -/
theorem rows114 : run test 112528 8 = true := by decide +kernel
/-- Rows 112536 to 112543. -/
theorem rows115 : run test 112536 8 = true := by decide +kernel
/-- Rows 112544 to 112551. -/
theorem rows116 : run test 112544 8 = true := by decide +kernel
/-- Rows 112552 to 112559. -/
theorem rows117 : run test 112552 8 = true := by decide +kernel
/-- Rows 112560 to 112567. -/
theorem rows118 : run test 112560 8 = true := by decide +kernel
/-- Rows 112568 to 112575. -/
theorem rows119 : run test 112568 8 = true := by decide +kernel
/-- Rows 112576 to 112583. -/
theorem rows120 : run test 112576 8 = true := by decide +kernel
/-- Rows 112584 to 112591. -/
theorem rows121 : run test 112584 8 = true := by decide +kernel
/-- Rows 112592 to 112599. -/
theorem rows122 : run test 112592 8 = true := by decide +kernel
/-- Rows 112600 to 112607. -/
theorem rows123 : run test 112600 8 = true := by decide +kernel
/-- Rows 112608 to 112615. -/
theorem rows124 : run test 112608 8 = true := by decide +kernel
/-- Rows 112616 to 112623. -/
theorem rows125 : run test 112616 8 = true := by decide +kernel
/-- Rows 112624 to 112631. -/
theorem rows126 : run test 112624 8 = true := by decide +kernel
/-- Rows 112632 to 112639. -/
theorem rows127 : run test 112632 8 = true := by decide +kernel

/-- Rows 111616 to 111743 pass. -/
theorem upto0016 : Upto test 111616 128 :=
  Upto.nil (p := test) (a := 111616) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 111616 to 111871 pass. -/
theorem upto0032 : Upto test 111616 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 111616 to 111999 pass. -/
theorem upto0048 : Upto test 111616 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 111616 to 112127 pass. -/
theorem upto0064 : Upto test 111616 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 111616 to 112255 pass. -/
theorem upto0080 : Upto test 111616 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 111616 to 112383 pass. -/
theorem upto0096 : Upto test 111616 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 111616 to 112511 pass. -/
theorem upto0112 : Upto test 111616 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 111616 to 112639 pass. -/
theorem rows : Upto test 111616 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part109
