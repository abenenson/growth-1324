import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part042
import Growth1324.Upper.Data.Rows.Outputs.Part047
import Growth1324.Upper.Data.Rows.Outputs.Part052
import Growth1324.Upper.Data.Rows.Outputs.Part054
import Growth1324.Upper.Data.Rows.Outputs.Part055
import Growth1324.Upper.Data.Rows.Outputs.Part056

/-! Rows 87040 to 88063 of the row test, window 85 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part085` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part085
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[299,300,318,319,333,338,339,340,341,342,343],[85],[37,39,41,42,43],
    [3280,3281,3282,3283,3284,3285,3286,3287,3288,3289,3290,3291,3292,3293,3294,3295,3296,3297,3298,3724,3725,3726,
    3727,3728,3729,3730,3731,3732,3733,3734,3735,3736,3737,3738,3739,3740,3741,3742,4075,4076,4079,4081,4082,4083,
    4084,4085,4086,4087,4088,4089,4090,4091,4092,4218,4276,4277,4278,4279,4280,4281,4282,4283,4284,4285,4286,4287,
    4288,4289,4290,4291,4292,4293,4294,4295,4296,4297,4298,4299,4300,4301,4302,4303,4304,4305,4306,4307,4308,4309,
    4310,4311,4312,4313,4314,4315,4316,4317,4318,4319,4320,4321,4322,4323,4324,4325,4326,4327,4328,4329,4330,4331,
    4332,4333,4334,4335,4336,4337,4338,4339,4340,4341,4342,4343,4344,4345,4346,4347,4348,4349,4350,4351,4352,4353,
    4354,4355,4356,4357,4358,4359,4360,4361,4362,4363,4364,4365,4366,4367,4368,4369,4370,4371,4372,4373,4374,4375,
    4376,4377,4378,4379,4380,4381,4382,4383,4384,4385,4386,4387,4388,4389,4390,4391,4392,4393,4394,4395,4396,4397,
    4398,4399,4400,4401,4402,4403,4404,4405,4406,4407],[37,39,41,42,43],[304,305,306,365,399,408],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 338 (.fork 318 (.fork 300 (.fork 299 (.one 299 Edges.chunk00299) (.one 300
    Edges.chunk00300)) (.one 318 Edges.chunk00318)) (.fork 333 (.fork 319 (.one 319 Edges.chunk00319) (.one 333
    Edges.chunk00333)) (.one 338 Edges.chunk00338))) (.fork 341 (.fork 340 (.fork 339 (.one 339 Edges.chunk00339)
    (.one 340 Edges.chunk00340)) (.one 341 Edges.chunk00341)) (.fork 342 (.one 342 Edges.chunk00342) (.one 343
    Edges.chunk00343))))
  gauge := ChunkTree.get (.one 85 Gauges.chunk00085)
  start := ChunkTree.get (.fork 41 (.fork 39 (.fork 37 (.one 37 OutputStarts.chunk00037) (.one 39
    OutputStarts.chunk00039)) (.one 41 OutputStarts.chunk00041)) (.fork 42 (.one 42 OutputStarts.chunk00042) (.one 43
    OutputStarts.chunk00043)))
  out := ChunkTree.get (.fork 4314 (.fork 4086 (.fork 3728 (.fork 3291 (.fork 3285 (.fork 3282 (.fork 3281
    (.fork 3280 (.one 3280 Outputs.chunk03280) (.one 3281 Outputs.chunk03281)) (.one 3282 Outputs.chunk03282))
    (.fork 3284 (.fork 3283 (.one 3283 Outputs.chunk03283) (.one 3284 Outputs.chunk03284)) (.one 3285
    Outputs.chunk03285))) (.fork 3288 (.fork 3287 (.fork 3286 (.one 3286 Outputs.chunk03286) (.one 3287
    Outputs.chunk03287)) (.one 3288 Outputs.chunk03288)) (.fork 3290 (.fork 3289 (.one 3289 Outputs.chunk03289)
    (.one 3290 Outputs.chunk03290)) (.one 3291 Outputs.chunk03291)))) (.fork 3297 (.fork 3294 (.fork 3293 (.fork 3292
    (.one 3292 Outputs.chunk03292) (.one 3293 Outputs.chunk03293)) (.one 3294 Outputs.chunk03294)) (.fork 3296
    (.fork 3295 (.one 3295 Outputs.chunk03295) (.one 3296 Outputs.chunk03296)) (.one 3297 Outputs.chunk03297)))
    (.fork 3725 (.fork 3724 (.fork 3298 (.one 3298 Outputs.chunk03298) (.one 3724 Outputs.chunk03724)) (.one 3725
    Outputs.chunk03725)) (.fork 3727 (.fork 3726 (.one 3726 Outputs.chunk03726) (.one 3727 Outputs.chunk03727))
    (.one 3728 Outputs.chunk03728))))) (.fork 3740 (.fork 3734 (.fork 3731 (.fork 3730 (.fork 3729 (.one 3729
    Outputs.chunk03729) (.one 3730 Outputs.chunk03730)) (.one 3731 Outputs.chunk03731)) (.fork 3733 (.fork 3732
    (.one 3732 Outputs.chunk03732) (.one 3733 Outputs.chunk03733)) (.one 3734 Outputs.chunk03734))) (.fork 3737
    (.fork 3736 (.fork 3735 (.one 3735 Outputs.chunk03735) (.one 3736 Outputs.chunk03736)) (.one 3737
    Outputs.chunk03737)) (.fork 3739 (.fork 3738 (.one 3738 Outputs.chunk03738) (.one 3739 Outputs.chunk03739))
    (.one 3740 Outputs.chunk03740)))) (.fork 4081 (.fork 4075 (.fork 3742 (.fork 3741 (.one 3741 Outputs.chunk03741)
    (.one 3742 Outputs.chunk03742)) (.one 4075 Outputs.chunk04075)) (.fork 4079 (.fork 4076 (.one 4076
    Outputs.chunk04076) (.one 4079 Outputs.chunk04079)) (.one 4081 Outputs.chunk04081))) (.fork 4084 (.fork 4083
    (.fork 4082 (.one 4082 Outputs.chunk04082) (.one 4083 Outputs.chunk04083)) (.one 4084 Outputs.chunk04084))
    (.fork 4085 (.one 4085 Outputs.chunk04085) (.one 4086 Outputs.chunk04086)))))) (.fork 4291 (.fork 4280
    (.fork 4092 (.fork 4089 (.fork 4088 (.fork 4087 (.one 4087 Outputs.chunk04087) (.one 4088 Outputs.chunk04088))
    (.one 4089 Outputs.chunk04089)) (.fork 4091 (.fork 4090 (.one 4090 Outputs.chunk04090) (.one 4091
    Outputs.chunk04091)) (.one 4092 Outputs.chunk04092))) (.fork 4277 (.fork 4276 (.fork 4218 (.one 4218
    Outputs.chunk04218) (.one 4276 Outputs.chunk04276)) (.one 4277 Outputs.chunk04277)) (.fork 4279 (.fork 4278
    (.one 4278 Outputs.chunk04278) (.one 4279 Outputs.chunk04279)) (.one 4280 Outputs.chunk04280)))) (.fork 4286
    (.fork 4283 (.fork 4282 (.fork 4281 (.one 4281 Outputs.chunk04281) (.one 4282 Outputs.chunk04282)) (.one 4283
    Outputs.chunk04283)) (.fork 4285 (.fork 4284 (.one 4284 Outputs.chunk04284) (.one 4285 Outputs.chunk04285))
    (.one 4286 Outputs.chunk04286))) (.fork 4289 (.fork 4288 (.fork 4287 (.one 4287 Outputs.chunk04287) (.one 4288
    Outputs.chunk04288)) (.one 4289 Outputs.chunk04289)) (.fork 4290 (.one 4290 Outputs.chunk04290) (.one 4291
    Outputs.chunk04291))))) (.fork 4303 (.fork 4297 (.fork 4294 (.fork 4293 (.fork 4292 (.one 4292
    Outputs.chunk04292) (.one 4293 Outputs.chunk04293)) (.one 4294 Outputs.chunk04294)) (.fork 4296 (.fork 4295
    (.one 4295 Outputs.chunk04295) (.one 4296 Outputs.chunk04296)) (.one 4297 Outputs.chunk04297))) (.fork 4300
    (.fork 4299 (.fork 4298 (.one 4298 Outputs.chunk04298) (.one 4299 Outputs.chunk04299)) (.one 4300
    Outputs.chunk04300)) (.fork 4302 (.fork 4301 (.one 4301 Outputs.chunk04301) (.one 4302 Outputs.chunk04302))
    (.one 4303 Outputs.chunk04303)))) (.fork 4309 (.fork 4306 (.fork 4305 (.fork 4304 (.one 4304 Outputs.chunk04304)
    (.one 4305 Outputs.chunk04305)) (.one 4306 Outputs.chunk04306)) (.fork 4308 (.fork 4307 (.one 4307
    Outputs.chunk04307) (.one 4308 Outputs.chunk04308)) (.one 4309 Outputs.chunk04309))) (.fork 4312 (.fork 4311
    (.fork 4310 (.one 4310 Outputs.chunk04310) (.one 4311 Outputs.chunk04311)) (.one 4312 Outputs.chunk04312))
    (.fork 4313 (.one 4313 Outputs.chunk04313) (.one 4314 Outputs.chunk04314))))))) (.fork 4361 (.fork 4338
    (.fork 4326 (.fork 4320 (.fork 4317 (.fork 4316 (.fork 4315 (.one 4315 Outputs.chunk04315) (.one 4316
    Outputs.chunk04316)) (.one 4317 Outputs.chunk04317)) (.fork 4319 (.fork 4318 (.one 4318 Outputs.chunk04318)
    (.one 4319 Outputs.chunk04319)) (.one 4320 Outputs.chunk04320))) (.fork 4323 (.fork 4322 (.fork 4321 (.one 4321
    Outputs.chunk04321) (.one 4322 Outputs.chunk04322)) (.one 4323 Outputs.chunk04323)) (.fork 4325 (.fork 4324
    (.one 4324 Outputs.chunk04324) (.one 4325 Outputs.chunk04325)) (.one 4326 Outputs.chunk04326)))) (.fork 4332
    (.fork 4329 (.fork 4328 (.fork 4327 (.one 4327 Outputs.chunk04327) (.one 4328 Outputs.chunk04328)) (.one 4329
    Outputs.chunk04329)) (.fork 4331 (.fork 4330 (.one 4330 Outputs.chunk04330) (.one 4331 Outputs.chunk04331))
    (.one 4332 Outputs.chunk04332))) (.fork 4335 (.fork 4334 (.fork 4333 (.one 4333 Outputs.chunk04333) (.one 4334
    Outputs.chunk04334)) (.one 4335 Outputs.chunk04335)) (.fork 4337 (.fork 4336 (.one 4336 Outputs.chunk04336)
    (.one 4337 Outputs.chunk04337)) (.one 4338 Outputs.chunk04338))))) (.fork 4350 (.fork 4344 (.fork 4341
    (.fork 4340 (.fork 4339 (.one 4339 Outputs.chunk04339) (.one 4340 Outputs.chunk04340)) (.one 4341
    Outputs.chunk04341)) (.fork 4343 (.fork 4342 (.one 4342 Outputs.chunk04342) (.one 4343 Outputs.chunk04343))
    (.one 4344 Outputs.chunk04344))) (.fork 4347 (.fork 4346 (.fork 4345 (.one 4345 Outputs.chunk04345) (.one 4346
    Outputs.chunk04346)) (.one 4347 Outputs.chunk04347)) (.fork 4349 (.fork 4348 (.one 4348 Outputs.chunk04348)
    (.one 4349 Outputs.chunk04349)) (.one 4350 Outputs.chunk04350)))) (.fork 4356 (.fork 4353 (.fork 4352 (.fork 4351
    (.one 4351 Outputs.chunk04351) (.one 4352 Outputs.chunk04352)) (.one 4353 Outputs.chunk04353)) (.fork 4355
    (.fork 4354 (.one 4354 Outputs.chunk04354) (.one 4355 Outputs.chunk04355)) (.one 4356 Outputs.chunk04356)))
    (.fork 4359 (.fork 4358 (.fork 4357 (.one 4357 Outputs.chunk04357) (.one 4358 Outputs.chunk04358)) (.one 4359
    Outputs.chunk04359)) (.fork 4360 (.one 4360 Outputs.chunk04360) (.one 4361 Outputs.chunk04361)))))) (.fork 4384
    (.fork 4373 (.fork 4367 (.fork 4364 (.fork 4363 (.fork 4362 (.one 4362 Outputs.chunk04362) (.one 4363
    Outputs.chunk04363)) (.one 4364 Outputs.chunk04364)) (.fork 4366 (.fork 4365 (.one 4365 Outputs.chunk04365)
    (.one 4366 Outputs.chunk04366)) (.one 4367 Outputs.chunk04367))) (.fork 4370 (.fork 4369 (.fork 4368 (.one 4368
    Outputs.chunk04368) (.one 4369 Outputs.chunk04369)) (.one 4370 Outputs.chunk04370)) (.fork 4372 (.fork 4371
    (.one 4371 Outputs.chunk04371) (.one 4372 Outputs.chunk04372)) (.one 4373 Outputs.chunk04373)))) (.fork 4379
    (.fork 4376 (.fork 4375 (.fork 4374 (.one 4374 Outputs.chunk04374) (.one 4375 Outputs.chunk04375)) (.one 4376
    Outputs.chunk04376)) (.fork 4378 (.fork 4377 (.one 4377 Outputs.chunk04377) (.one 4378 Outputs.chunk04378))
    (.one 4379 Outputs.chunk04379))) (.fork 4382 (.fork 4381 (.fork 4380 (.one 4380 Outputs.chunk04380) (.one 4381
    Outputs.chunk04381)) (.one 4382 Outputs.chunk04382)) (.fork 4383 (.one 4383 Outputs.chunk04383) (.one 4384
    Outputs.chunk04384))))) (.fork 4396 (.fork 4390 (.fork 4387 (.fork 4386 (.fork 4385 (.one 4385
    Outputs.chunk04385) (.one 4386 Outputs.chunk04386)) (.one 4387 Outputs.chunk04387)) (.fork 4389 (.fork 4388
    (.one 4388 Outputs.chunk04388) (.one 4389 Outputs.chunk04389)) (.one 4390 Outputs.chunk04390))) (.fork 4393
    (.fork 4392 (.fork 4391 (.one 4391 Outputs.chunk04391) (.one 4392 Outputs.chunk04392)) (.one 4393
    Outputs.chunk04393)) (.fork 4395 (.fork 4394 (.one 4394 Outputs.chunk04394) (.one 4395 Outputs.chunk04395))
    (.one 4396 Outputs.chunk04396)))) (.fork 4402 (.fork 4399 (.fork 4398 (.fork 4397 (.one 4397 Outputs.chunk04397)
    (.one 4398 Outputs.chunk04398)) (.one 4399 Outputs.chunk04399)) (.fork 4401 (.fork 4400 (.one 4400
    Outputs.chunk04400) (.one 4401 Outputs.chunk04401)) (.one 4402 Outputs.chunk04402))) (.fork 4405 (.fork 4404
    (.fork 4403 (.one 4403 Outputs.chunk04403) (.one 4404 Outputs.chunk04404)) (.one 4405 Outputs.chunk04405))
    (.fork 4406 (.one 4406 Outputs.chunk04406) (.one 4407 Outputs.chunk04407))))))))
  cstart := ChunkTree.get (.fork 41 (.fork 39 (.fork 37 (.one 37 CopyStarts.chunk00037) (.one 39
    CopyStarts.chunk00039)) (.one 41 CopyStarts.chunk00041)) (.fork 42 (.one 42 CopyStarts.chunk00042) (.one 43
    CopyStarts.chunk00043)))
  copy := ChunkTree.get (.fork 306 (.fork 305 (.fork 304 (.one 304 Copies.chunk00304) (.one 305 Copies.chunk00305))
    (.one 306 Copies.chunk00306)) (.fork 399 (.fork 365 (.one 365 Copies.chunk00365) (.one 399 Copies.chunk00399))
    (.one 408 Copies.chunk00408)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 87040 to 87047. -/
theorem rows000 : run test 87040 8 = true := by decide +kernel
/-- Rows 87048 to 87055. -/
theorem rows001 : run test 87048 8 = true := by decide +kernel
/-- Rows 87056 to 87063. -/
theorem rows002 : run test 87056 8 = true := by decide +kernel
/-- Rows 87064 to 87071. -/
theorem rows003 : run test 87064 8 = true := by decide +kernel
/-- Rows 87072 to 87079. -/
theorem rows004 : run test 87072 8 = true := by decide +kernel
/-- Rows 87080 to 87087. -/
theorem rows005 : run test 87080 8 = true := by decide +kernel
/-- Rows 87088 to 87095. -/
theorem rows006 : run test 87088 8 = true := by decide +kernel
/-- Rows 87096 to 87103. -/
theorem rows007 : run test 87096 8 = true := by decide +kernel
/-- Rows 87104 to 87111. -/
theorem rows008 : run test 87104 8 = true := by decide +kernel
/-- Rows 87112 to 87119. -/
theorem rows009 : run test 87112 8 = true := by decide +kernel
/-- Rows 87120 to 87127. -/
theorem rows010 : run test 87120 8 = true := by decide +kernel
/-- Rows 87128 to 87135. -/
theorem rows011 : run test 87128 8 = true := by decide +kernel
/-- Rows 87136 to 87143. -/
theorem rows012 : run test 87136 8 = true := by decide +kernel
/-- Rows 87144 to 87151. -/
theorem rows013 : run test 87144 8 = true := by decide +kernel
/-- Rows 87152 to 87159. -/
theorem rows014 : run test 87152 8 = true := by decide +kernel
/-- Rows 87160 to 87167. -/
theorem rows015 : run test 87160 8 = true := by decide +kernel
/-- Rows 87168 to 87175. -/
theorem rows016 : run test 87168 8 = true := by decide +kernel
/-- Rows 87176 to 87183. -/
theorem rows017 : run test 87176 8 = true := by decide +kernel
/-- Rows 87184 to 87191. -/
theorem rows018 : run test 87184 8 = true := by decide +kernel
/-- Rows 87192 to 87199. -/
theorem rows019 : run test 87192 8 = true := by decide +kernel
/-- Rows 87200 to 87207. -/
theorem rows020 : run test 87200 8 = true := by decide +kernel
/-- Rows 87208 to 87215. -/
theorem rows021 : run test 87208 8 = true := by decide +kernel
/-- Rows 87216 to 87223. -/
theorem rows022 : run test 87216 8 = true := by decide +kernel
/-- Rows 87224 to 87231. -/
theorem rows023 : run test 87224 8 = true := by decide +kernel
/-- Rows 87232 to 87239. -/
theorem rows024 : run test 87232 8 = true := by decide +kernel
/-- Rows 87240 to 87247. -/
theorem rows025 : run test 87240 8 = true := by decide +kernel
/-- Rows 87248 to 87255. -/
theorem rows026 : run test 87248 8 = true := by decide +kernel
/-- Rows 87256 to 87263. -/
theorem rows027 : run test 87256 8 = true := by decide +kernel
/-- Rows 87264 to 87271. -/
theorem rows028 : run test 87264 8 = true := by decide +kernel
/-- Rows 87272 to 87279. -/
theorem rows029 : run test 87272 8 = true := by decide +kernel
/-- Rows 87280 to 87287. -/
theorem rows030 : run test 87280 8 = true := by decide +kernel
/-- Rows 87288 to 87295. -/
theorem rows031 : run test 87288 8 = true := by decide +kernel
/-- Rows 87296 to 87303. -/
theorem rows032 : run test 87296 8 = true := by decide +kernel
/-- Rows 87304 to 87311. -/
theorem rows033 : run test 87304 8 = true := by decide +kernel
/-- Rows 87312 to 87319. -/
theorem rows034 : run test 87312 8 = true := by decide +kernel
/-- Rows 87320 to 87327. -/
theorem rows035 : run test 87320 8 = true := by decide +kernel
/-- Rows 87328 to 87335. -/
theorem rows036 : run test 87328 8 = true := by decide +kernel
/-- Rows 87336 to 87343. -/
theorem rows037 : run test 87336 8 = true := by decide +kernel
/-- Rows 87344 to 87351. -/
theorem rows038 : run test 87344 8 = true := by decide +kernel
/-- Rows 87352 to 87359. -/
theorem rows039 : run test 87352 8 = true := by decide +kernel
/-- Rows 87360 to 87367. -/
theorem rows040 : run test 87360 8 = true := by decide +kernel
/-- Rows 87368 to 87375. -/
theorem rows041 : run test 87368 8 = true := by decide +kernel
/-- Rows 87376 to 87383. -/
theorem rows042 : run test 87376 8 = true := by decide +kernel
/-- Rows 87384 to 87391. -/
theorem rows043 : run test 87384 8 = true := by decide +kernel
/-- Rows 87392 to 87399. -/
theorem rows044 : run test 87392 8 = true := by decide +kernel
/-- Rows 87400 to 87407. -/
theorem rows045 : run test 87400 8 = true := by decide +kernel
/-- Rows 87408 to 87415. -/
theorem rows046 : run test 87408 8 = true := by decide +kernel
/-- Rows 87416 to 87423. -/
theorem rows047 : run test 87416 8 = true := by decide +kernel
/-- Rows 87424 to 87431. -/
theorem rows048 : run test 87424 8 = true := by decide +kernel
/-- Rows 87432 to 87439. -/
theorem rows049 : run test 87432 8 = true := by decide +kernel
/-- Rows 87440 to 87447. -/
theorem rows050 : run test 87440 8 = true := by decide +kernel
/-- Rows 87448 to 87455. -/
theorem rows051 : run test 87448 8 = true := by decide +kernel
/-- Rows 87456 to 87463. -/
theorem rows052 : run test 87456 8 = true := by decide +kernel
/-- Rows 87464 to 87471. -/
theorem rows053 : run test 87464 8 = true := by decide +kernel
/-- Rows 87472 to 87479. -/
theorem rows054 : run test 87472 8 = true := by decide +kernel
/-- Rows 87480 to 87487. -/
theorem rows055 : run test 87480 8 = true := by decide +kernel
/-- Rows 87488 to 87495. -/
theorem rows056 : run test 87488 8 = true := by decide +kernel
/-- Rows 87496 to 87503. -/
theorem rows057 : run test 87496 8 = true := by decide +kernel
/-- Rows 87504 to 87511. -/
theorem rows058 : run test 87504 8 = true := by decide +kernel
/-- Rows 87512 to 87519. -/
theorem rows059 : run test 87512 8 = true := by decide +kernel
/-- Rows 87520 to 87527. -/
theorem rows060 : run test 87520 8 = true := by decide +kernel
/-- Rows 87528 to 87535. -/
theorem rows061 : run test 87528 8 = true := by decide +kernel
/-- Rows 87536 to 87543. -/
theorem rows062 : run test 87536 8 = true := by decide +kernel
/-- Rows 87544 to 87551. -/
theorem rows063 : run test 87544 8 = true := by decide +kernel
/-- Rows 87552 to 87559. -/
theorem rows064 : run test 87552 8 = true := by decide +kernel
/-- Rows 87560 to 87567. -/
theorem rows065 : run test 87560 8 = true := by decide +kernel
/-- Rows 87568 to 87575. -/
theorem rows066 : run test 87568 8 = true := by decide +kernel
/-- Rows 87576 to 87583. -/
theorem rows067 : run test 87576 8 = true := by decide +kernel
/-- Rows 87584 to 87591. -/
theorem rows068 : run test 87584 8 = true := by decide +kernel
/-- Rows 87592 to 87599. -/
theorem rows069 : run test 87592 8 = true := by decide +kernel
/-- Rows 87600 to 87607. -/
theorem rows070 : run test 87600 8 = true := by decide +kernel
/-- Rows 87608 to 87615. -/
theorem rows071 : run test 87608 8 = true := by decide +kernel
/-- Rows 87616 to 87623. -/
theorem rows072 : run test 87616 8 = true := by decide +kernel
/-- Rows 87624 to 87631. -/
theorem rows073 : run test 87624 8 = true := by decide +kernel
/-- Rows 87632 to 87639. -/
theorem rows074 : run test 87632 8 = true := by decide +kernel
/-- Rows 87640 to 87647. -/
theorem rows075 : run test 87640 8 = true := by decide +kernel
/-- Rows 87648 to 87655. -/
theorem rows076 : run test 87648 8 = true := by decide +kernel
/-- Rows 87656 to 87663. -/
theorem rows077 : run test 87656 8 = true := by decide +kernel
/-- Rows 87664 to 87671. -/
theorem rows078 : run test 87664 8 = true := by decide +kernel
/-- Rows 87672 to 87679. -/
theorem rows079 : run test 87672 8 = true := by decide +kernel
/-- Rows 87680 to 87687. -/
theorem rows080 : run test 87680 8 = true := by decide +kernel
/-- Rows 87688 to 87695. -/
theorem rows081 : run test 87688 8 = true := by decide +kernel
/-- Rows 87696 to 87703. -/
theorem rows082 : run test 87696 8 = true := by decide +kernel
/-- Rows 87704 to 87711. -/
theorem rows083 : run test 87704 8 = true := by decide +kernel
/-- Rows 87712 to 87719. -/
theorem rows084 : run test 87712 8 = true := by decide +kernel
/-- Rows 87720 to 87727. -/
theorem rows085 : run test 87720 8 = true := by decide +kernel
/-- Rows 87728 to 87735. -/
theorem rows086 : run test 87728 8 = true := by decide +kernel
/-- Rows 87736 to 87743. -/
theorem rows087 : run test 87736 8 = true := by decide +kernel
/-- Rows 87744 to 87751. -/
theorem rows088 : run test 87744 8 = true := by decide +kernel
/-- Rows 87752 to 87759. -/
theorem rows089 : run test 87752 8 = true := by decide +kernel
/-- Rows 87760 to 87767. -/
theorem rows090 : run test 87760 8 = true := by decide +kernel
/-- Rows 87768 to 87775. -/
theorem rows091 : run test 87768 8 = true := by decide +kernel
/-- Rows 87776 to 87783. -/
theorem rows092 : run test 87776 8 = true := by decide +kernel
/-- Rows 87784 to 87791. -/
theorem rows093 : run test 87784 8 = true := by decide +kernel
/-- Rows 87792 to 87799. -/
theorem rows094 : run test 87792 8 = true := by decide +kernel
/-- Rows 87800 to 87807. -/
theorem rows095 : run test 87800 8 = true := by decide +kernel
/-- Rows 87808 to 87815. -/
theorem rows096 : run test 87808 8 = true := by decide +kernel
/-- Rows 87816 to 87823. -/
theorem rows097 : run test 87816 8 = true := by decide +kernel
/-- Rows 87824 to 87831. -/
theorem rows098 : run test 87824 8 = true := by decide +kernel
/-- Rows 87832 to 87839. -/
theorem rows099 : run test 87832 8 = true := by decide +kernel
/-- Rows 87840 to 87847. -/
theorem rows100 : run test 87840 8 = true := by decide +kernel
/-- Rows 87848 to 87855. -/
theorem rows101 : run test 87848 8 = true := by decide +kernel
/-- Rows 87856 to 87863. -/
theorem rows102 : run test 87856 8 = true := by decide +kernel
/-- Rows 87864 to 87871. -/
theorem rows103 : run test 87864 8 = true := by decide +kernel
/-- Rows 87872 to 87879. -/
theorem rows104 : run test 87872 8 = true := by decide +kernel
/-- Rows 87880 to 87887. -/
theorem rows105 : run test 87880 8 = true := by decide +kernel
/-- Rows 87888 to 87895. -/
theorem rows106 : run test 87888 8 = true := by decide +kernel
/-- Rows 87896 to 87903. -/
theorem rows107 : run test 87896 8 = true := by decide +kernel
/-- Rows 87904 to 87911. -/
theorem rows108 : run test 87904 8 = true := by decide +kernel
/-- Rows 87912 to 87919. -/
theorem rows109 : run test 87912 8 = true := by decide +kernel
/-- Rows 87920 to 87927. -/
theorem rows110 : run test 87920 8 = true := by decide +kernel
/-- Rows 87928 to 87935. -/
theorem rows111 : run test 87928 8 = true := by decide +kernel
/-- Rows 87936 to 87943. -/
theorem rows112 : run test 87936 8 = true := by decide +kernel
/-- Rows 87944 to 87951. -/
theorem rows113 : run test 87944 8 = true := by decide +kernel
/-- Rows 87952 to 87959. -/
theorem rows114 : run test 87952 8 = true := by decide +kernel
/-- Rows 87960 to 87967. -/
theorem rows115 : run test 87960 8 = true := by decide +kernel
/-- Rows 87968 to 87975. -/
theorem rows116 : run test 87968 8 = true := by decide +kernel
/-- Rows 87976 to 87983. -/
theorem rows117 : run test 87976 8 = true := by decide +kernel
/-- Rows 87984 to 87991. -/
theorem rows118 : run test 87984 8 = true := by decide +kernel
/-- Rows 87992 to 87999. -/
theorem rows119 : run test 87992 8 = true := by decide +kernel
/-- Rows 88000 to 88007. -/
theorem rows120 : run test 88000 8 = true := by decide +kernel
/-- Rows 88008 to 88015. -/
theorem rows121 : run test 88008 8 = true := by decide +kernel
/-- Rows 88016 to 88023. -/
theorem rows122 : run test 88016 8 = true := by decide +kernel
/-- Rows 88024 to 88031. -/
theorem rows123 : run test 88024 8 = true := by decide +kernel
/-- Rows 88032 to 88039. -/
theorem rows124 : run test 88032 8 = true := by decide +kernel
/-- Rows 88040 to 88047. -/
theorem rows125 : run test 88040 8 = true := by decide +kernel
/-- Rows 88048 to 88055. -/
theorem rows126 : run test 88048 8 = true := by decide +kernel
/-- Rows 88056 to 88063. -/
theorem rows127 : run test 88056 8 = true := by decide +kernel

/-- Rows 87040 to 87167 pass. -/
theorem upto0016 : Upto test 87040 128 :=
  Upto.nil (p := test) (a := 87040) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 87040 to 87295 pass. -/
theorem upto0032 : Upto test 87040 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 87040 to 87423 pass. -/
theorem upto0048 : Upto test 87040 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 87040 to 87551 pass. -/
theorem upto0064 : Upto test 87040 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 87040 to 87679 pass. -/
theorem upto0080 : Upto test 87040 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 87040 to 87807 pass. -/
theorem upto0096 : Upto test 87040 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 87040 to 87935 pass. -/
theorem upto0112 : Upto test 87040 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 87040 to 88063 pass. -/
theorem rows : Upto test 87040 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part085
