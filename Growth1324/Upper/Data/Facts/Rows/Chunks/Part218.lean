import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part052
import Growth1324.Upper.Data.Rows.Outputs.Part053
import Growth1324.Upper.Data.Rows.Outputs.Part054
import Growth1324.Upper.Data.Rows.Outputs.Part123
import Growth1324.Upper.Data.Rows.Outputs.Part124
import Growth1324.Upper.Data.Rows.Outputs.Part146
import Growth1324.Upper.Data.Rows.Outputs.Part147

/-! Rows 223232 to 224255 of the row test, window 218 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part218` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part218
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[334,335,336,337,338,339,707,708,869,870,871,872,873,874,875],[218],
    [41,42,88,108,109],[4126,4127,4128,4129,4130,4143,4149,4158,4160,4161,4162,4163,4164,4165,4166,4167,4168,4169,
    4170,4171,4172,4173,4174,4175,4176,4177,4178,4179,4180,4181,4182,4183,4184,4185,4186,4187,4188,4189,4190,4191,
    4192,4193,4194,4195,4196,4197,4198,4199,4200,4201,4202,4203,4204,4205,4206,4207,4208,4209,4216,4217,4219,4220,
    4221,4222,4223,4224,4225,4226,4227,4228,4229,4230,4231,4232,4233,4234,4235,4236,4237,4238,4239,4240,4241,4242,
    4243,4244,4245,4246,4247,4248,4249,4250,4251,4252,4253,4254,4255,4256,4257,4258,4259,4260,4261,4262,4263,4264,
    4265,4266,9661,9662,9664,9665,9667,9668,9669,9670,9671,9672,9673,9674,9675,9676,9677,9678,9679,9680,9681,9682,
    11448,11449,11450,11451,11452,11453,11454,11455,11456,11458,11459,11460,11461,11462,11463,11466,11467,11468,11469,
    11470,11471,11472,11473,11474,11475,11476,11477,11478,11479,11480,11481,11482,11483,11484,11485,11486,11487,11488,
    11489,11490,11491,11492,11493,11494,11495,11496,11497,11498,11499,11500,11501,11502,11503,11504,11505,11506,11507,
    11508,11509,11510,11511,11512],[41,42,88,108,109],[401,402,403,404,405,406,407,408,676,677,678,795,796,797],[37],
    []]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 708 (.fork 337 (.fork 335 (.fork 334 (.one 334 Edges.chunk00334) (.one 335
    Edges.chunk00335)) (.fork 336 (.one 336 Edges.chunk00336) (.one 337 Edges.chunk00337))) (.fork 339 (.fork 338
    (.one 338 Edges.chunk00338) (.one 339 Edges.chunk00339)) (.fork 707 (.one 707 Edges.chunk00707) (.one 708
    Edges.chunk00708)))) (.fork 872 (.fork 870 (.fork 869 (.one 869 Edges.chunk00869) (.one 870 Edges.chunk00870))
    (.fork 871 (.one 871 Edges.chunk00871) (.one 872 Edges.chunk00872))) (.fork 874 (.fork 873 (.one 873
    Edges.chunk00873) (.one 874 Edges.chunk00874)) (.one 875 Edges.chunk00875))))
  gauge := ChunkTree.get (.one 218 Gauges.chunk00218)
  start := ChunkTree.get (.fork 88 (.fork 42 (.fork 41 (.one 41 OutputStarts.chunk00041) (.one 42
    OutputStarts.chunk00042)) (.one 88 OutputStarts.chunk00088)) (.fork 108 (.one 108 OutputStarts.chunk00108)
    (.one 109 OutputStarts.chunk00109)))
  out := ChunkTree.get (.fork 4253 (.fork 4199 (.fork 4175 (.fork 4163 (.fork 4143 (.fork 4128 (.fork 4127
    (.fork 4126 (.one 4126 Outputs.chunk04126) (.one 4127 Outputs.chunk04127)) (.one 4128 Outputs.chunk04128))
    (.fork 4130 (.fork 4129 (.one 4129 Outputs.chunk04129) (.one 4130 Outputs.chunk04130)) (.one 4143
    Outputs.chunk04143))) (.fork 4160 (.fork 4158 (.fork 4149 (.one 4149 Outputs.chunk04149) (.one 4158
    Outputs.chunk04158)) (.one 4160 Outputs.chunk04160)) (.fork 4162 (.fork 4161 (.one 4161 Outputs.chunk04161)
    (.one 4162 Outputs.chunk04162)) (.one 4163 Outputs.chunk04163)))) (.fork 4169 (.fork 4166 (.fork 4165 (.fork 4164
    (.one 4164 Outputs.chunk04164) (.one 4165 Outputs.chunk04165)) (.one 4166 Outputs.chunk04166)) (.fork 4168
    (.fork 4167 (.one 4167 Outputs.chunk04167) (.one 4168 Outputs.chunk04168)) (.one 4169 Outputs.chunk04169)))
    (.fork 4172 (.fork 4171 (.fork 4170 (.one 4170 Outputs.chunk04170) (.one 4171 Outputs.chunk04171)) (.one 4172
    Outputs.chunk04172)) (.fork 4174 (.fork 4173 (.one 4173 Outputs.chunk04173) (.one 4174 Outputs.chunk04174))
    (.one 4175 Outputs.chunk04175))))) (.fork 4187 (.fork 4181 (.fork 4178 (.fork 4177 (.fork 4176 (.one 4176
    Outputs.chunk04176) (.one 4177 Outputs.chunk04177)) (.one 4178 Outputs.chunk04178)) (.fork 4180 (.fork 4179
    (.one 4179 Outputs.chunk04179) (.one 4180 Outputs.chunk04180)) (.one 4181 Outputs.chunk04181))) (.fork 4184
    (.fork 4183 (.fork 4182 (.one 4182 Outputs.chunk04182) (.one 4183 Outputs.chunk04183)) (.one 4184
    Outputs.chunk04184)) (.fork 4186 (.fork 4185 (.one 4185 Outputs.chunk04185) (.one 4186 Outputs.chunk04186))
    (.one 4187 Outputs.chunk04187)))) (.fork 4193 (.fork 4190 (.fork 4189 (.fork 4188 (.one 4188 Outputs.chunk04188)
    (.one 4189 Outputs.chunk04189)) (.one 4190 Outputs.chunk04190)) (.fork 4192 (.fork 4191 (.one 4191
    Outputs.chunk04191) (.one 4192 Outputs.chunk04192)) (.one 4193 Outputs.chunk04193))) (.fork 4196 (.fork 4195
    (.fork 4194 (.one 4194 Outputs.chunk04194) (.one 4195 Outputs.chunk04195)) (.one 4196 Outputs.chunk04196))
    (.fork 4198 (.fork 4197 (.one 4197 Outputs.chunk04197) (.one 4198 Outputs.chunk04198)) (.one 4199
    Outputs.chunk04199)))))) (.fork 4230 (.fork 4217 (.fork 4205 (.fork 4202 (.fork 4201 (.fork 4200 (.one 4200
    Outputs.chunk04200) (.one 4201 Outputs.chunk04201)) (.one 4202 Outputs.chunk04202)) (.fork 4204 (.fork 4203
    (.one 4203 Outputs.chunk04203) (.one 4204 Outputs.chunk04204)) (.one 4205 Outputs.chunk04205))) (.fork 4208
    (.fork 4207 (.fork 4206 (.one 4206 Outputs.chunk04206) (.one 4207 Outputs.chunk04207)) (.one 4208
    Outputs.chunk04208)) (.fork 4216 (.fork 4209 (.one 4209 Outputs.chunk04209) (.one 4216 Outputs.chunk04216))
    (.one 4217 Outputs.chunk04217)))) (.fork 4224 (.fork 4221 (.fork 4220 (.fork 4219 (.one 4219 Outputs.chunk04219)
    (.one 4220 Outputs.chunk04220)) (.one 4221 Outputs.chunk04221)) (.fork 4223 (.fork 4222 (.one 4222
    Outputs.chunk04222) (.one 4223 Outputs.chunk04223)) (.one 4224 Outputs.chunk04224))) (.fork 4227 (.fork 4226
    (.fork 4225 (.one 4225 Outputs.chunk04225) (.one 4226 Outputs.chunk04226)) (.one 4227 Outputs.chunk04227))
    (.fork 4229 (.fork 4228 (.one 4228 Outputs.chunk04228) (.one 4229 Outputs.chunk04229)) (.one 4230
    Outputs.chunk04230))))) (.fork 4242 (.fork 4236 (.fork 4233 (.fork 4232 (.fork 4231 (.one 4231
    Outputs.chunk04231) (.one 4232 Outputs.chunk04232)) (.one 4233 Outputs.chunk04233)) (.fork 4235 (.fork 4234
    (.one 4234 Outputs.chunk04234) (.one 4235 Outputs.chunk04235)) (.one 4236 Outputs.chunk04236))) (.fork 4239
    (.fork 4238 (.fork 4237 (.one 4237 Outputs.chunk04237) (.one 4238 Outputs.chunk04238)) (.one 4239
    Outputs.chunk04239)) (.fork 4241 (.fork 4240 (.one 4240 Outputs.chunk04240) (.one 4241 Outputs.chunk04241))
    (.one 4242 Outputs.chunk04242)))) (.fork 4248 (.fork 4245 (.fork 4244 (.fork 4243 (.one 4243 Outputs.chunk04243)
    (.one 4244 Outputs.chunk04244)) (.one 4245 Outputs.chunk04245)) (.fork 4247 (.fork 4246 (.one 4246
    Outputs.chunk04246) (.one 4247 Outputs.chunk04247)) (.one 4248 Outputs.chunk04248))) (.fork 4251 (.fork 4250
    (.fork 4249 (.one 4249 Outputs.chunk04249) (.one 4250 Outputs.chunk04250)) (.one 4251 Outputs.chunk04251))
    (.fork 4252 (.one 4252 Outputs.chunk04252) (.one 4253 Outputs.chunk04253))))))) (.fork 11463 (.fork 9673
    (.fork 4265 (.fork 4259 (.fork 4256 (.fork 4255 (.fork 4254 (.one 4254 Outputs.chunk04254) (.one 4255
    Outputs.chunk04255)) (.one 4256 Outputs.chunk04256)) (.fork 4258 (.fork 4257 (.one 4257 Outputs.chunk04257)
    (.one 4258 Outputs.chunk04258)) (.one 4259 Outputs.chunk04259))) (.fork 4262 (.fork 4261 (.fork 4260 (.one 4260
    Outputs.chunk04260) (.one 4261 Outputs.chunk04261)) (.one 4262 Outputs.chunk04262)) (.fork 4264 (.fork 4263
    (.one 4263 Outputs.chunk04263) (.one 4264 Outputs.chunk04264)) (.one 4265 Outputs.chunk04265)))) (.fork 9667
    (.fork 9662 (.fork 9661 (.fork 4266 (.one 4266 Outputs.chunk04266) (.one 9661 Outputs.chunk09661)) (.one 9662
    Outputs.chunk09662)) (.fork 9665 (.fork 9664 (.one 9664 Outputs.chunk09664) (.one 9665 Outputs.chunk09665))
    (.one 9667 Outputs.chunk09667))) (.fork 9670 (.fork 9669 (.fork 9668 (.one 9668 Outputs.chunk09668) (.one 9669
    Outputs.chunk09669)) (.one 9670 Outputs.chunk09670)) (.fork 9672 (.fork 9671 (.one 9671 Outputs.chunk09671)
    (.one 9672 Outputs.chunk09672)) (.one 9673 Outputs.chunk09673))))) (.fork 11450 (.fork 9679 (.fork 9676
    (.fork 9675 (.fork 9674 (.one 9674 Outputs.chunk09674) (.one 9675 Outputs.chunk09675)) (.one 9676
    Outputs.chunk09676)) (.fork 9678 (.fork 9677 (.one 9677 Outputs.chunk09677) (.one 9678 Outputs.chunk09678))
    (.one 9679 Outputs.chunk09679))) (.fork 9682 (.fork 9681 (.fork 9680 (.one 9680 Outputs.chunk09680) (.one 9681
    Outputs.chunk09681)) (.one 9682 Outputs.chunk09682)) (.fork 11449 (.fork 11448 (.one 11448 Outputs.chunk11448)
    (.one 11449 Outputs.chunk11449)) (.one 11450 Outputs.chunk11450)))) (.fork 11456 (.fork 11453 (.fork 11452
    (.fork 11451 (.one 11451 Outputs.chunk11451) (.one 11452 Outputs.chunk11452)) (.one 11453 Outputs.chunk11453))
    (.fork 11455 (.fork 11454 (.one 11454 Outputs.chunk11454) (.one 11455 Outputs.chunk11455)) (.one 11456
    Outputs.chunk11456))) (.fork 11460 (.fork 11459 (.fork 11458 (.one 11458 Outputs.chunk11458) (.one 11459
    Outputs.chunk11459)) (.one 11460 Outputs.chunk11460)) (.fork 11462 (.fork 11461 (.one 11461 Outputs.chunk11461)
    (.one 11462 Outputs.chunk11462)) (.one 11463 Outputs.chunk11463)))))) (.fork 11489 (.fork 11477 (.fork 11471
    (.fork 11468 (.fork 11467 (.fork 11466 (.one 11466 Outputs.chunk11466) (.one 11467 Outputs.chunk11467))
    (.one 11468 Outputs.chunk11468)) (.fork 11470 (.fork 11469 (.one 11469 Outputs.chunk11469) (.one 11470
    Outputs.chunk11470)) (.one 11471 Outputs.chunk11471))) (.fork 11474 (.fork 11473 (.fork 11472 (.one 11472
    Outputs.chunk11472) (.one 11473 Outputs.chunk11473)) (.one 11474 Outputs.chunk11474)) (.fork 11476 (.fork 11475
    (.one 11475 Outputs.chunk11475) (.one 11476 Outputs.chunk11476)) (.one 11477 Outputs.chunk11477)))) (.fork 11483
    (.fork 11480 (.fork 11479 (.fork 11478 (.one 11478 Outputs.chunk11478) (.one 11479 Outputs.chunk11479))
    (.one 11480 Outputs.chunk11480)) (.fork 11482 (.fork 11481 (.one 11481 Outputs.chunk11481) (.one 11482
    Outputs.chunk11482)) (.one 11483 Outputs.chunk11483))) (.fork 11486 (.fork 11485 (.fork 11484 (.one 11484
    Outputs.chunk11484) (.one 11485 Outputs.chunk11485)) (.one 11486 Outputs.chunk11486)) (.fork 11488 (.fork 11487
    (.one 11487 Outputs.chunk11487) (.one 11488 Outputs.chunk11488)) (.one 11489 Outputs.chunk11489))))) (.fork 11501
    (.fork 11495 (.fork 11492 (.fork 11491 (.fork 11490 (.one 11490 Outputs.chunk11490) (.one 11491
    Outputs.chunk11491)) (.one 11492 Outputs.chunk11492)) (.fork 11494 (.fork 11493 (.one 11493 Outputs.chunk11493)
    (.one 11494 Outputs.chunk11494)) (.one 11495 Outputs.chunk11495))) (.fork 11498 (.fork 11497 (.fork 11496
    (.one 11496 Outputs.chunk11496) (.one 11497 Outputs.chunk11497)) (.one 11498 Outputs.chunk11498)) (.fork 11500
    (.fork 11499 (.one 11499 Outputs.chunk11499) (.one 11500 Outputs.chunk11500)) (.one 11501 Outputs.chunk11501))))
    (.fork 11507 (.fork 11504 (.fork 11503 (.fork 11502 (.one 11502 Outputs.chunk11502) (.one 11503
    Outputs.chunk11503)) (.one 11504 Outputs.chunk11504)) (.fork 11506 (.fork 11505 (.one 11505 Outputs.chunk11505)
    (.one 11506 Outputs.chunk11506)) (.one 11507 Outputs.chunk11507))) (.fork 11510 (.fork 11509 (.fork 11508
    (.one 11508 Outputs.chunk11508) (.one 11509 Outputs.chunk11509)) (.one 11510 Outputs.chunk11510)) (.fork 11511
    (.one 11511 Outputs.chunk11511) (.one 11512 Outputs.chunk11512))))))))
  cstart := ChunkTree.get (.fork 88 (.fork 42 (.fork 41 (.one 41 CopyStarts.chunk00041) (.one 42
    CopyStarts.chunk00042)) (.one 88 CopyStarts.chunk00088)) (.fork 108 (.one 108 CopyStarts.chunk00108) (.one 109
    CopyStarts.chunk00109)))
  copy := ChunkTree.get (.fork 407 (.fork 404 (.fork 402 (.fork 401 (.one 401 Copies.chunk00401) (.one 402
    Copies.chunk00402)) (.fork 403 (.one 403 Copies.chunk00403) (.one 404 Copies.chunk00404))) (.fork 406 (.fork 405
    (.one 405 Copies.chunk00405) (.one 406 Copies.chunk00406)) (.one 407 Copies.chunk00407))) (.fork 678 (.fork 676
    (.fork 408 (.one 408 Copies.chunk00408) (.one 676 Copies.chunk00676)) (.fork 677 (.one 677 Copies.chunk00677)
    (.one 678 Copies.chunk00678))) (.fork 796 (.fork 795 (.one 795 Copies.chunk00795) (.one 796 Copies.chunk00796))
    (.one 797 Copies.chunk00797))))
  label := ChunkTree.get (.one 37 Labels.chunk00037)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 223232 to 223239. -/
theorem rows000 : run test 223232 8 = true := by decide +kernel
/-- Rows 223240 to 223247. -/
theorem rows001 : run test 223240 8 = true := by decide +kernel
/-- Rows 223248 to 223255. -/
theorem rows002 : run test 223248 8 = true := by decide +kernel
/-- Rows 223256 to 223263. -/
theorem rows003 : run test 223256 8 = true := by decide +kernel
/-- Rows 223264 to 223271. -/
theorem rows004 : run test 223264 8 = true := by decide +kernel
/-- Rows 223272 to 223279. -/
theorem rows005 : run test 223272 8 = true := by decide +kernel
/-- Rows 223280 to 223287. -/
theorem rows006 : run test 223280 8 = true := by decide +kernel
/-- Rows 223288 to 223295. -/
theorem rows007 : run test 223288 8 = true := by decide +kernel
/-- Rows 223296 to 223303. -/
theorem rows008 : run test 223296 8 = true := by decide +kernel
/-- Rows 223304 to 223311. -/
theorem rows009 : run test 223304 8 = true := by decide +kernel
/-- Rows 223312 to 223319. -/
theorem rows010 : run test 223312 8 = true := by decide +kernel
/-- Rows 223320 to 223327. -/
theorem rows011 : run test 223320 8 = true := by decide +kernel
/-- Rows 223328 to 223335. -/
theorem rows012 : run test 223328 8 = true := by decide +kernel
/-- Rows 223336 to 223343. -/
theorem rows013 : run test 223336 8 = true := by decide +kernel
/-- Rows 223344 to 223351. -/
theorem rows014 : run test 223344 8 = true := by decide +kernel
/-- Rows 223352 to 223359. -/
theorem rows015 : run test 223352 8 = true := by decide +kernel
/-- Rows 223360 to 223367. -/
theorem rows016 : run test 223360 8 = true := by decide +kernel
/-- Rows 223368 to 223375. -/
theorem rows017 : run test 223368 8 = true := by decide +kernel
/-- Rows 223376 to 223383. -/
theorem rows018 : run test 223376 8 = true := by decide +kernel
/-- Rows 223384 to 223391. -/
theorem rows019 : run test 223384 8 = true := by decide +kernel
/-- Rows 223392 to 223399. -/
theorem rows020 : run test 223392 8 = true := by decide +kernel
/-- Rows 223400 to 223407. -/
theorem rows021 : run test 223400 8 = true := by decide +kernel
/-- Rows 223408 to 223415. -/
theorem rows022 : run test 223408 8 = true := by decide +kernel
/-- Rows 223416 to 223423. -/
theorem rows023 : run test 223416 8 = true := by decide +kernel
/-- Rows 223424 to 223431. -/
theorem rows024 : run test 223424 8 = true := by decide +kernel
/-- Rows 223432 to 223439. -/
theorem rows025 : run test 223432 8 = true := by decide +kernel
/-- Rows 223440 to 223447. -/
theorem rows026 : run test 223440 8 = true := by decide +kernel
/-- Rows 223448 to 223455. -/
theorem rows027 : run test 223448 8 = true := by decide +kernel
/-- Rows 223456 to 223463. -/
theorem rows028 : run test 223456 8 = true := by decide +kernel
/-- Rows 223464 to 223471. -/
theorem rows029 : run test 223464 8 = true := by decide +kernel
/-- Rows 223472 to 223479. -/
theorem rows030 : run test 223472 8 = true := by decide +kernel
/-- Rows 223480 to 223487. -/
theorem rows031 : run test 223480 8 = true := by decide +kernel
/-- Rows 223488 to 223495. -/
theorem rows032 : run test 223488 8 = true := by decide +kernel
/-- Rows 223496 to 223503. -/
theorem rows033 : run test 223496 8 = true := by decide +kernel
/-- Rows 223504 to 223511. -/
theorem rows034 : run test 223504 8 = true := by decide +kernel
/-- Rows 223512 to 223519. -/
theorem rows035 : run test 223512 8 = true := by decide +kernel
/-- Rows 223520 to 223527. -/
theorem rows036 : run test 223520 8 = true := by decide +kernel
/-- Rows 223528 to 223535. -/
theorem rows037 : run test 223528 8 = true := by decide +kernel
/-- Rows 223536 to 223543. -/
theorem rows038 : run test 223536 8 = true := by decide +kernel
/-- Rows 223544 to 223551. -/
theorem rows039 : run test 223544 8 = true := by decide +kernel
/-- Rows 223552 to 223559. -/
theorem rows040 : run test 223552 8 = true := by decide +kernel
/-- Rows 223560 to 223567. -/
theorem rows041 : run test 223560 8 = true := by decide +kernel
/-- Rows 223568 to 223575. -/
theorem rows042 : run test 223568 8 = true := by decide +kernel
/-- Rows 223576 to 223583. -/
theorem rows043 : run test 223576 8 = true := by decide +kernel
/-- Rows 223584 to 223591. -/
theorem rows044 : run test 223584 8 = true := by decide +kernel
/-- Rows 223592 to 223599. -/
theorem rows045 : run test 223592 8 = true := by decide +kernel
/-- Rows 223600 to 223607. -/
theorem rows046 : run test 223600 8 = true := by decide +kernel
/-- Rows 223608 to 223615. -/
theorem rows047 : run test 223608 8 = true := by decide +kernel
/-- Rows 223616 to 223623. -/
theorem rows048 : run test 223616 8 = true := by decide +kernel
/-- Rows 223624 to 223631. -/
theorem rows049 : run test 223624 8 = true := by decide +kernel
/-- Rows 223632 to 223639. -/
theorem rows050 : run test 223632 8 = true := by decide +kernel
/-- Rows 223640 to 223647. -/
theorem rows051 : run test 223640 8 = true := by decide +kernel
/-- Rows 223648 to 223655. -/
theorem rows052 : run test 223648 8 = true := by decide +kernel
/-- Rows 223656 to 223663. -/
theorem rows053 : run test 223656 8 = true := by decide +kernel
/-- Rows 223664 to 223671. -/
theorem rows054 : run test 223664 8 = true := by decide +kernel
/-- Rows 223672 to 223679. -/
theorem rows055 : run test 223672 8 = true := by decide +kernel
/-- Rows 223680 to 223687. -/
theorem rows056 : run test 223680 8 = true := by decide +kernel
/-- Rows 223688 to 223695. -/
theorem rows057 : run test 223688 8 = true := by decide +kernel
/-- Rows 223696 to 223703. -/
theorem rows058 : run test 223696 8 = true := by decide +kernel
/-- Rows 223704 to 223711. -/
theorem rows059 : run test 223704 8 = true := by decide +kernel
/-- Rows 223712 to 223719. -/
theorem rows060 : run test 223712 8 = true := by decide +kernel
/-- Rows 223720 to 223727. -/
theorem rows061 : run test 223720 8 = true := by decide +kernel
/-- Rows 223728 to 223735. -/
theorem rows062 : run test 223728 8 = true := by decide +kernel
/-- Rows 223736 to 223743. -/
theorem rows063 : run test 223736 8 = true := by decide +kernel
/-- Rows 223744 to 223751. -/
theorem rows064 : run test 223744 8 = true := by decide +kernel
/-- Rows 223752 to 223759. -/
theorem rows065 : run test 223752 8 = true := by decide +kernel
/-- Rows 223760 to 223767. -/
theorem rows066 : run test 223760 8 = true := by decide +kernel
/-- Rows 223768 to 223775. -/
theorem rows067 : run test 223768 8 = true := by decide +kernel
/-- Rows 223776 to 223783. -/
theorem rows068 : run test 223776 8 = true := by decide +kernel
/-- Rows 223784 to 223791. -/
theorem rows069 : run test 223784 8 = true := by decide +kernel
/-- Rows 223792 to 223799. -/
theorem rows070 : run test 223792 8 = true := by decide +kernel
/-- Rows 223800 to 223807. -/
theorem rows071 : run test 223800 8 = true := by decide +kernel
/-- Rows 223808 to 223815. -/
theorem rows072 : run test 223808 8 = true := by decide +kernel
/-- Rows 223816 to 223823. -/
theorem rows073 : run test 223816 8 = true := by decide +kernel
/-- Rows 223824 to 223831. -/
theorem rows074 : run test 223824 8 = true := by decide +kernel
/-- Rows 223832 to 223839. -/
theorem rows075 : run test 223832 8 = true := by decide +kernel
/-- Rows 223840 to 223847. -/
theorem rows076 : run test 223840 8 = true := by decide +kernel
/-- Rows 223848 to 223855. -/
theorem rows077 : run test 223848 8 = true := by decide +kernel
/-- Rows 223856 to 223863. -/
theorem rows078 : run test 223856 8 = true := by decide +kernel
/-- Rows 223864 to 223871. -/
theorem rows079 : run test 223864 8 = true := by decide +kernel
/-- Rows 223872 to 223879. -/
theorem rows080 : run test 223872 8 = true := by decide +kernel
/-- Rows 223880 to 223887. -/
theorem rows081 : run test 223880 8 = true := by decide +kernel
/-- Rows 223888 to 223895. -/
theorem rows082 : run test 223888 8 = true := by decide +kernel
/-- Rows 223896 to 223903. -/
theorem rows083 : run test 223896 8 = true := by decide +kernel
/-- Rows 223904 to 223911. -/
theorem rows084 : run test 223904 8 = true := by decide +kernel
/-- Rows 223912 to 223919. -/
theorem rows085 : run test 223912 8 = true := by decide +kernel
/-- Rows 223920 to 223927. -/
theorem rows086 : run test 223920 8 = true := by decide +kernel
/-- Rows 223928 to 223935. -/
theorem rows087 : run test 223928 8 = true := by decide +kernel
/-- Rows 223936 to 223943. -/
theorem rows088 : run test 223936 8 = true := by decide +kernel
/-- Rows 223944 to 223951. -/
theorem rows089 : run test 223944 8 = true := by decide +kernel
/-- Rows 223952 to 223959. -/
theorem rows090 : run test 223952 8 = true := by decide +kernel
/-- Rows 223960 to 223967. -/
theorem rows091 : run test 223960 8 = true := by decide +kernel
/-- Rows 223968 to 223975. -/
theorem rows092 : run test 223968 8 = true := by decide +kernel
/-- Rows 223976 to 223983. -/
theorem rows093 : run test 223976 8 = true := by decide +kernel
/-- Rows 223984 to 223991. -/
theorem rows094 : run test 223984 8 = true := by decide +kernel
/-- Rows 223992 to 223999. -/
theorem rows095 : run test 223992 8 = true := by decide +kernel
/-- Rows 224000 to 224007. -/
theorem rows096 : run test 224000 8 = true := by decide +kernel
/-- Rows 224008 to 224015. -/
theorem rows097 : run test 224008 8 = true := by decide +kernel
/-- Rows 224016 to 224023. -/
theorem rows098 : run test 224016 8 = true := by decide +kernel
/-- Rows 224024 to 224031. -/
theorem rows099 : run test 224024 8 = true := by decide +kernel
/-- Rows 224032 to 224039. -/
theorem rows100 : run test 224032 8 = true := by decide +kernel
/-- Rows 224040 to 224047. -/
theorem rows101 : run test 224040 8 = true := by decide +kernel
/-- Rows 224048 to 224055. -/
theorem rows102 : run test 224048 8 = true := by decide +kernel
/-- Rows 224056 to 224063. -/
theorem rows103 : run test 224056 8 = true := by decide +kernel
/-- Rows 224064 to 224071. -/
theorem rows104 : run test 224064 8 = true := by decide +kernel
/-- Rows 224072 to 224079. -/
theorem rows105 : run test 224072 8 = true := by decide +kernel
/-- Rows 224080 to 224087. -/
theorem rows106 : run test 224080 8 = true := by decide +kernel
/-- Rows 224088 to 224095. -/
theorem rows107 : run test 224088 8 = true := by decide +kernel
/-- Rows 224096 to 224103. -/
theorem rows108 : run test 224096 8 = true := by decide +kernel
/-- Rows 224104 to 224111. -/
theorem rows109 : run test 224104 8 = true := by decide +kernel
/-- Rows 224112 to 224119. -/
theorem rows110 : run test 224112 8 = true := by decide +kernel
/-- Rows 224120 to 224127. -/
theorem rows111 : run test 224120 8 = true := by decide +kernel
/-- Rows 224128 to 224135. -/
theorem rows112 : run test 224128 8 = true := by decide +kernel
/-- Rows 224136 to 224143. -/
theorem rows113 : run test 224136 8 = true := by decide +kernel
/-- Rows 224144 to 224151. -/
theorem rows114 : run test 224144 8 = true := by decide +kernel
/-- Rows 224152 to 224159. -/
theorem rows115 : run test 224152 8 = true := by decide +kernel
/-- Rows 224160 to 224167. -/
theorem rows116 : run test 224160 8 = true := by decide +kernel
/-- Rows 224168 to 224175. -/
theorem rows117 : run test 224168 8 = true := by decide +kernel
/-- Rows 224176 to 224183. -/
theorem rows118 : run test 224176 8 = true := by decide +kernel
/-- Rows 224184 to 224191. -/
theorem rows119 : run test 224184 8 = true := by decide +kernel
/-- Rows 224192 to 224199. -/
theorem rows120 : run test 224192 8 = true := by decide +kernel
/-- Rows 224200 to 224207. -/
theorem rows121 : run test 224200 8 = true := by decide +kernel
/-- Rows 224208 to 224215. -/
theorem rows122 : run test 224208 8 = true := by decide +kernel
/-- Rows 224216 to 224223. -/
theorem rows123 : run test 224216 8 = true := by decide +kernel
/-- Rows 224224 to 224231. -/
theorem rows124 : run test 224224 8 = true := by decide +kernel
/-- Rows 224232 to 224239. -/
theorem rows125 : run test 224232 8 = true := by decide +kernel
/-- Rows 224240 to 224247. -/
theorem rows126 : run test 224240 8 = true := by decide +kernel
/-- Rows 224248 to 224255. -/
theorem rows127 : run test 224248 8 = true := by decide +kernel

/-- Rows 223232 to 223359 pass. -/
theorem upto0016 : Upto test 223232 128 :=
  Upto.nil (p := test) (a := 223232) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 223232 to 223487 pass. -/
theorem upto0032 : Upto test 223232 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 223232 to 223615 pass. -/
theorem upto0048 : Upto test 223232 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 223232 to 223743 pass. -/
theorem upto0064 : Upto test 223232 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 223232 to 223871 pass. -/
theorem upto0080 : Upto test 223232 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 223232 to 223999 pass. -/
theorem upto0096 : Upto test 223232 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 223232 to 224127 pass. -/
theorem upto0112 : Upto test 223232 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 223232 to 224255 pass. -/
theorem rows : Upto test 223232 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part218
