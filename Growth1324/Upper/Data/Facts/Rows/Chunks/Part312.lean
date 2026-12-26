import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part051
import Growth1324.Upper.Data.Rows.Outputs.Part052
import Growth1324.Upper.Data.Rows.Outputs.Part053
import Growth1324.Upper.Data.Rows.Outputs.Part054
import Growth1324.Upper.Data.Rows.Outputs.Part055
import Growth1324.Upper.Data.Rows.Outputs.Part059
import Growth1324.Upper.Data.Rows.Outputs.Part060
import Growth1324.Upper.Data.Rows.Outputs.Part061
import Growth1324.Upper.Data.Rows.Outputs.Part171
import Growth1324.Upper.Data.Rows.Outputs.Part185

/-! Rows 319488 to 320511 of the row test, window 312 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part312` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part312
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[331,332,333,334,335,336,337,338,339,340,341,352,353,354,356,358,359,
    1103,1104,1105,1106,1247,1248,1249,1250,1251],[312],[41,42,44,137,138,155,156],[4032,4033,4051,4061,4062,4071,
    4072,4080,4102,4109,4116,4123,4130,4132,4150,4151,4159,4181,4188,4195,4202,4209,4218,4239,4246,4253,4260,4267,
    4268,4297,4304,4311,4312,4319,4678,4707,4714,4721,4728,4730,4738,4760,4782,4783,4793,4794,4796,4799,4800,4801,
    13357,13358,13359,13360,13361,13362,13363,13364,13365,13366,13367,13368,13369,13370,13371,13372,13373,13374,13375,
    13376,13377,13378,13380,13381,13382,13383,14447,14449,14450,14451,14452,14453,14454,14455,14456,14457,14458,14459,
    14460,14461,14462,14463,14464,14465,14466,14467,14468,14469,14470,14471,14472,14473,14474],[41,42,44,137,138,156],
    [390,394,395,397,399,400,403,405,408,409,411,412,413,416,417,419,420,421,907,908,909],[69],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 353 (.fork 337 (.fork 334 (.fork 332 (.fork 331 (.one 331 Edges.chunk00331) (.one 332
    Edges.chunk00332)) (.fork 333 (.one 333 Edges.chunk00333) (.one 334 Edges.chunk00334))) (.fork 336 (.fork 335
    (.one 335 Edges.chunk00335) (.one 336 Edges.chunk00336)) (.one 337 Edges.chunk00337))) (.fork 340 (.fork 339
    (.fork 338 (.one 338 Edges.chunk00338) (.one 339 Edges.chunk00339)) (.one 340 Edges.chunk00340)) (.fork 352
    (.fork 341 (.one 341 Edges.chunk00341) (.one 352 Edges.chunk00352)) (.one 353 Edges.chunk00353)))) (.fork 1105
    (.fork 359 (.fork 356 (.fork 354 (.one 354 Edges.chunk00354) (.one 356 Edges.chunk00356)) (.fork 358 (.one 358
    Edges.chunk00358) (.one 359 Edges.chunk00359))) (.fork 1104 (.fork 1103 (.one 1103 Edges.chunk01103) (.one 1104
    Edges.chunk01104)) (.one 1105 Edges.chunk01105))) (.fork 1248 (.fork 1247 (.fork 1106 (.one 1106
    Edges.chunk01106) (.one 1247 Edges.chunk01247)) (.one 1248 Edges.chunk01248)) (.fork 1250 (.fork 1249 (.one 1249
    Edges.chunk01249) (.one 1250 Edges.chunk01250)) (.one 1251 Edges.chunk01251)))))
  gauge := ChunkTree.get (.one 312 Gauges.chunk00312)
  start := ChunkTree.get (.fork 137 (.fork 42 (.fork 41 (.one 41 OutputStarts.chunk00041) (.one 42
    OutputStarts.chunk00042)) (.fork 44 (.one 44 OutputStarts.chunk00044) (.one 137 OutputStarts.chunk00137)))
    (.fork 155 (.fork 138 (.one 138 OutputStarts.chunk00138) (.one 155 OutputStarts.chunk00155)) (.one 156
    OutputStarts.chunk00156)))
  out := ChunkTree.get (.fork 13358 (.fork 4253 (.fork 4130 (.fork 4072 (.fork 4061 (.fork 4033 (.fork 4032
    (.one 4032 Outputs.chunk04032) (.one 4033 Outputs.chunk04033)) (.fork 4051 (.one 4051 Outputs.chunk04051)
    (.one 4061 Outputs.chunk04061))) (.fork 4071 (.fork 4062 (.one 4062 Outputs.chunk04062) (.one 4071
    Outputs.chunk04071)) (.one 4072 Outputs.chunk04072))) (.fork 4109 (.fork 4102 (.fork 4080 (.one 4080
    Outputs.chunk04080) (.one 4102 Outputs.chunk04102)) (.one 4109 Outputs.chunk04109)) (.fork 4123 (.fork 4116
    (.one 4116 Outputs.chunk04116) (.one 4123 Outputs.chunk04123)) (.one 4130 Outputs.chunk04130)))) (.fork 4195
    (.fork 4159 (.fork 4150 (.fork 4132 (.one 4132 Outputs.chunk04132) (.one 4150 Outputs.chunk04150)) (.fork 4151
    (.one 4151 Outputs.chunk04151) (.one 4159 Outputs.chunk04159))) (.fork 4188 (.fork 4181 (.one 4181
    Outputs.chunk04181) (.one 4188 Outputs.chunk04188)) (.one 4195 Outputs.chunk04195))) (.fork 4218 (.fork 4209
    (.fork 4202 (.one 4202 Outputs.chunk04202) (.one 4209 Outputs.chunk04209)) (.one 4218 Outputs.chunk04218))
    (.fork 4246 (.fork 4239 (.one 4239 Outputs.chunk04239) (.one 4246 Outputs.chunk04246)) (.one 4253
    Outputs.chunk04253))))) (.fork 4728 (.fork 4312 (.fork 4297 (.fork 4267 (.fork 4260 (.one 4260
    Outputs.chunk04260) (.one 4267 Outputs.chunk04267)) (.fork 4268 (.one 4268 Outputs.chunk04268) (.one 4297
    Outputs.chunk04297))) (.fork 4311 (.fork 4304 (.one 4304 Outputs.chunk04304) (.one 4311 Outputs.chunk04311))
    (.one 4312 Outputs.chunk04312))) (.fork 4707 (.fork 4678 (.fork 4319 (.one 4319 Outputs.chunk04319) (.one 4678
    Outputs.chunk04678)) (.one 4707 Outputs.chunk04707)) (.fork 4721 (.fork 4714 (.one 4714 Outputs.chunk04714)
    (.one 4721 Outputs.chunk04721)) (.one 4728 Outputs.chunk04728)))) (.fork 4794 (.fork 4782 (.fork 4738 (.fork 4730
    (.one 4730 Outputs.chunk04730) (.one 4738 Outputs.chunk04738)) (.fork 4760 (.one 4760 Outputs.chunk04760)
    (.one 4782 Outputs.chunk04782))) (.fork 4793 (.fork 4783 (.one 4783 Outputs.chunk04783) (.one 4793
    Outputs.chunk04793)) (.one 4794 Outputs.chunk04794))) (.fork 4800 (.fork 4799 (.fork 4796 (.one 4796
    Outputs.chunk04796) (.one 4799 Outputs.chunk04799)) (.one 4800 Outputs.chunk04800)) (.fork 13357 (.fork 4801
    (.one 4801 Outputs.chunk04801) (.one 13357 Outputs.chunk13357)) (.one 13358 Outputs.chunk13358)))))) (.fork 14449
    (.fork 13371 (.fork 13365 (.fork 13362 (.fork 13360 (.fork 13359 (.one 13359 Outputs.chunk13359) (.one 13360
    Outputs.chunk13360)) (.fork 13361 (.one 13361 Outputs.chunk13361) (.one 13362 Outputs.chunk13362))) (.fork 13364
    (.fork 13363 (.one 13363 Outputs.chunk13363) (.one 13364 Outputs.chunk13364)) (.one 13365 Outputs.chunk13365)))
    (.fork 13368 (.fork 13367 (.fork 13366 (.one 13366 Outputs.chunk13366) (.one 13367 Outputs.chunk13367))
    (.one 13368 Outputs.chunk13368)) (.fork 13370 (.fork 13369 (.one 13369 Outputs.chunk13369) (.one 13370
    Outputs.chunk13370)) (.one 13371 Outputs.chunk13371)))) (.fork 13378 (.fork 13375 (.fork 13373 (.fork 13372
    (.one 13372 Outputs.chunk13372) (.one 13373 Outputs.chunk13373)) (.fork 13374 (.one 13374 Outputs.chunk13374)
    (.one 13375 Outputs.chunk13375))) (.fork 13377 (.fork 13376 (.one 13376 Outputs.chunk13376) (.one 13377
    Outputs.chunk13377)) (.one 13378 Outputs.chunk13378))) (.fork 13382 (.fork 13381 (.fork 13380 (.one 13380
    Outputs.chunk13380) (.one 13381 Outputs.chunk13381)) (.one 13382 Outputs.chunk13382)) (.fork 14447 (.fork 13383
    (.one 13383 Outputs.chunk13383) (.one 14447 Outputs.chunk14447)) (.one 14449 Outputs.chunk14449))))) (.fork 14462
    (.fork 14456 (.fork 14453 (.fork 14451 (.fork 14450 (.one 14450 Outputs.chunk14450) (.one 14451
    Outputs.chunk14451)) (.fork 14452 (.one 14452 Outputs.chunk14452) (.one 14453 Outputs.chunk14453))) (.fork 14455
    (.fork 14454 (.one 14454 Outputs.chunk14454) (.one 14455 Outputs.chunk14455)) (.one 14456 Outputs.chunk14456)))
    (.fork 14459 (.fork 14458 (.fork 14457 (.one 14457 Outputs.chunk14457) (.one 14458 Outputs.chunk14458))
    (.one 14459 Outputs.chunk14459)) (.fork 14461 (.fork 14460 (.one 14460 Outputs.chunk14460) (.one 14461
    Outputs.chunk14461)) (.one 14462 Outputs.chunk14462)))) (.fork 14468 (.fork 14465 (.fork 14464 (.fork 14463
    (.one 14463 Outputs.chunk14463) (.one 14464 Outputs.chunk14464)) (.one 14465 Outputs.chunk14465)) (.fork 14467
    (.fork 14466 (.one 14466 Outputs.chunk14466) (.one 14467 Outputs.chunk14467)) (.one 14468 Outputs.chunk14468)))
    (.fork 14471 (.fork 14470 (.fork 14469 (.one 14469 Outputs.chunk14469) (.one 14470 Outputs.chunk14470))
    (.one 14471 Outputs.chunk14471)) (.fork 14473 (.fork 14472 (.one 14472 Outputs.chunk14472) (.one 14473
    Outputs.chunk14473)) (.one 14474 Outputs.chunk14474)))))))
  cstart := ChunkTree.get (.fork 44 (.fork 42 (.fork 41 (.one 41 CopyStarts.chunk00041) (.one 42
    CopyStarts.chunk00042)) (.one 44 CopyStarts.chunk00044)) (.fork 138 (.fork 137 (.one 137 CopyStarts.chunk00137)
    (.one 138 CopyStarts.chunk00138)) (.one 156 CopyStarts.chunk00156)))
  copy := ChunkTree.get (.fork 411 (.fork 400 (.fork 395 (.fork 394 (.fork 390 (.one 390 Copies.chunk00390) (.one 394
    Copies.chunk00394)) (.one 395 Copies.chunk00395)) (.fork 399 (.fork 397 (.one 397 Copies.chunk00397) (.one 399
    Copies.chunk00399)) (.one 400 Copies.chunk00400))) (.fork 408 (.fork 405 (.fork 403 (.one 403 Copies.chunk00403)
    (.one 405 Copies.chunk00405)) (.one 408 Copies.chunk00408)) (.fork 409 (.one 409 Copies.chunk00409) (.one 411
    Copies.chunk00411)))) (.fork 419 (.fork 416 (.fork 413 (.fork 412 (.one 412 Copies.chunk00412) (.one 413
    Copies.chunk00413)) (.one 416 Copies.chunk00416)) (.fork 417 (.one 417 Copies.chunk00417) (.one 419
    Copies.chunk00419))) (.fork 907 (.fork 421 (.fork 420 (.one 420 Copies.chunk00420) (.one 421 Copies.chunk00421))
    (.one 907 Copies.chunk00907)) (.fork 908 (.one 908 Copies.chunk00908) (.one 909 Copies.chunk00909)))))
  label := ChunkTree.get (.one 69 Labels.chunk00069)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 319488 to 319495. -/
theorem rows000 : run test 319488 8 = true := by decide +kernel
/-- Rows 319496 to 319503. -/
theorem rows001 : run test 319496 8 = true := by decide +kernel
/-- Rows 319504 to 319511. -/
theorem rows002 : run test 319504 8 = true := by decide +kernel
/-- Rows 319512 to 319519. -/
theorem rows003 : run test 319512 8 = true := by decide +kernel
/-- Rows 319520 to 319527. -/
theorem rows004 : run test 319520 8 = true := by decide +kernel
/-- Rows 319528 to 319535. -/
theorem rows005 : run test 319528 8 = true := by decide +kernel
/-- Rows 319536 to 319543. -/
theorem rows006 : run test 319536 8 = true := by decide +kernel
/-- Rows 319544 to 319551. -/
theorem rows007 : run test 319544 8 = true := by decide +kernel
/-- Rows 319552 to 319559. -/
theorem rows008 : run test 319552 8 = true := by decide +kernel
/-- Rows 319560 to 319567. -/
theorem rows009 : run test 319560 8 = true := by decide +kernel
/-- Rows 319568 to 319575. -/
theorem rows010 : run test 319568 8 = true := by decide +kernel
/-- Rows 319576 to 319583. -/
theorem rows011 : run test 319576 8 = true := by decide +kernel
/-- Rows 319584 to 319591. -/
theorem rows012 : run test 319584 8 = true := by decide +kernel
/-- Rows 319592 to 319599. -/
theorem rows013 : run test 319592 8 = true := by decide +kernel
/-- Rows 319600 to 319607. -/
theorem rows014 : run test 319600 8 = true := by decide +kernel
/-- Rows 319608 to 319615. -/
theorem rows015 : run test 319608 8 = true := by decide +kernel
/-- Rows 319616 to 319623. -/
theorem rows016 : run test 319616 8 = true := by decide +kernel
/-- Rows 319624 to 319631. -/
theorem rows017 : run test 319624 8 = true := by decide +kernel
/-- Rows 319632 to 319639. -/
theorem rows018 : run test 319632 8 = true := by decide +kernel
/-- Rows 319640 to 319647. -/
theorem rows019 : run test 319640 8 = true := by decide +kernel
/-- Rows 319648 to 319655. -/
theorem rows020 : run test 319648 8 = true := by decide +kernel
/-- Rows 319656 to 319663. -/
theorem rows021 : run test 319656 8 = true := by decide +kernel
/-- Rows 319664 to 319671. -/
theorem rows022 : run test 319664 8 = true := by decide +kernel
/-- Rows 319672 to 319679. -/
theorem rows023 : run test 319672 8 = true := by decide +kernel
/-- Rows 319680 to 319687. -/
theorem rows024 : run test 319680 8 = true := by decide +kernel
/-- Rows 319688 to 319695. -/
theorem rows025 : run test 319688 8 = true := by decide +kernel
/-- Rows 319696 to 319703. -/
theorem rows026 : run test 319696 8 = true := by decide +kernel
/-- Rows 319704 to 319711. -/
theorem rows027 : run test 319704 8 = true := by decide +kernel
/-- Rows 319712 to 319719. -/
theorem rows028 : run test 319712 8 = true := by decide +kernel
/-- Rows 319720 to 319727. -/
theorem rows029 : run test 319720 8 = true := by decide +kernel
/-- Rows 319728 to 319735. -/
theorem rows030 : run test 319728 8 = true := by decide +kernel
/-- Rows 319736 to 319743. -/
theorem rows031 : run test 319736 8 = true := by decide +kernel
/-- Rows 319744 to 319751. -/
theorem rows032 : run test 319744 8 = true := by decide +kernel
/-- Rows 319752 to 319759. -/
theorem rows033 : run test 319752 8 = true := by decide +kernel
/-- Rows 319760 to 319767. -/
theorem rows034 : run test 319760 8 = true := by decide +kernel
/-- Rows 319768 to 319775. -/
theorem rows035 : run test 319768 8 = true := by decide +kernel
/-- Rows 319776 to 319783. -/
theorem rows036 : run test 319776 8 = true := by decide +kernel
/-- Rows 319784 to 319791. -/
theorem rows037 : run test 319784 8 = true := by decide +kernel
/-- Rows 319792 to 319799. -/
theorem rows038 : run test 319792 8 = true := by decide +kernel
/-- Rows 319800 to 319807. -/
theorem rows039 : run test 319800 8 = true := by decide +kernel
/-- Rows 319808 to 319815. -/
theorem rows040 : run test 319808 8 = true := by decide +kernel
/-- Rows 319816 to 319823. -/
theorem rows041 : run test 319816 8 = true := by decide +kernel
/-- Rows 319824 to 319831. -/
theorem rows042 : run test 319824 8 = true := by decide +kernel
/-- Rows 319832 to 319839. -/
theorem rows043 : run test 319832 8 = true := by decide +kernel
/-- Rows 319840 to 319847. -/
theorem rows044 : run test 319840 8 = true := by decide +kernel
/-- Rows 319848 to 319855. -/
theorem rows045 : run test 319848 8 = true := by decide +kernel
/-- Rows 319856 to 319863. -/
theorem rows046 : run test 319856 8 = true := by decide +kernel
/-- Rows 319864 to 319871. -/
theorem rows047 : run test 319864 8 = true := by decide +kernel
/-- Rows 319872 to 319879. -/
theorem rows048 : run test 319872 8 = true := by decide +kernel
/-- Rows 319880 to 319887. -/
theorem rows049 : run test 319880 8 = true := by decide +kernel
/-- Rows 319888 to 319895. -/
theorem rows050 : run test 319888 8 = true := by decide +kernel
/-- Rows 319896 to 319903. -/
theorem rows051 : run test 319896 8 = true := by decide +kernel
/-- Rows 319904 to 319911. -/
theorem rows052 : run test 319904 8 = true := by decide +kernel
/-- Rows 319912 to 319919. -/
theorem rows053 : run test 319912 8 = true := by decide +kernel
/-- Rows 319920 to 319927. -/
theorem rows054 : run test 319920 8 = true := by decide +kernel
/-- Rows 319928 to 319935. -/
theorem rows055 : run test 319928 8 = true := by decide +kernel
/-- Rows 319936 to 319943. -/
theorem rows056 : run test 319936 8 = true := by decide +kernel
/-- Rows 319944 to 319951. -/
theorem rows057 : run test 319944 8 = true := by decide +kernel
/-- Rows 319952 to 319959. -/
theorem rows058 : run test 319952 8 = true := by decide +kernel
/-- Rows 319960 to 319967. -/
theorem rows059 : run test 319960 8 = true := by decide +kernel
/-- Rows 319968 to 319975. -/
theorem rows060 : run test 319968 8 = true := by decide +kernel
/-- Rows 319976 to 319983. -/
theorem rows061 : run test 319976 8 = true := by decide +kernel
/-- Rows 319984 to 319991. -/
theorem rows062 : run test 319984 8 = true := by decide +kernel
/-- Rows 319992 to 319999. -/
theorem rows063 : run test 319992 8 = true := by decide +kernel
/-- Rows 320000 to 320007. -/
theorem rows064 : run test 320000 8 = true := by decide +kernel
/-- Rows 320008 to 320015. -/
theorem rows065 : run test 320008 8 = true := by decide +kernel
/-- Rows 320016 to 320023. -/
theorem rows066 : run test 320016 8 = true := by decide +kernel
/-- Rows 320024 to 320031. -/
theorem rows067 : run test 320024 8 = true := by decide +kernel
/-- Rows 320032 to 320039. -/
theorem rows068 : run test 320032 8 = true := by decide +kernel
/-- Rows 320040 to 320047. -/
theorem rows069 : run test 320040 8 = true := by decide +kernel
/-- Rows 320048 to 320055. -/
theorem rows070 : run test 320048 8 = true := by decide +kernel
/-- Rows 320056 to 320063. -/
theorem rows071 : run test 320056 8 = true := by decide +kernel
/-- Rows 320064 to 320071. -/
theorem rows072 : run test 320064 8 = true := by decide +kernel
/-- Rows 320072 to 320079. -/
theorem rows073 : run test 320072 8 = true := by decide +kernel
/-- Rows 320080 to 320087. -/
theorem rows074 : run test 320080 8 = true := by decide +kernel
/-- Rows 320088 to 320095. -/
theorem rows075 : run test 320088 8 = true := by decide +kernel
/-- Rows 320096 to 320103. -/
theorem rows076 : run test 320096 8 = true := by decide +kernel
/-- Rows 320104 to 320111. -/
theorem rows077 : run test 320104 8 = true := by decide +kernel
/-- Rows 320112 to 320119. -/
theorem rows078 : run test 320112 8 = true := by decide +kernel
/-- Rows 320120 to 320127. -/
theorem rows079 : run test 320120 8 = true := by decide +kernel
/-- Rows 320128 to 320135. -/
theorem rows080 : run test 320128 8 = true := by decide +kernel
/-- Rows 320136 to 320143. -/
theorem rows081 : run test 320136 8 = true := by decide +kernel
/-- Rows 320144 to 320151. -/
theorem rows082 : run test 320144 8 = true := by decide +kernel
/-- Rows 320152 to 320159. -/
theorem rows083 : run test 320152 8 = true := by decide +kernel
/-- Rows 320160 to 320167. -/
theorem rows084 : run test 320160 8 = true := by decide +kernel
/-- Rows 320168 to 320175. -/
theorem rows085 : run test 320168 8 = true := by decide +kernel
/-- Rows 320176 to 320183. -/
theorem rows086 : run test 320176 8 = true := by decide +kernel
/-- Rows 320184 to 320191. -/
theorem rows087 : run test 320184 8 = true := by decide +kernel
/-- Rows 320192 to 320199. -/
theorem rows088 : run test 320192 8 = true := by decide +kernel
/-- Rows 320200 to 320207. -/
theorem rows089 : run test 320200 8 = true := by decide +kernel
/-- Rows 320208 to 320215. -/
theorem rows090 : run test 320208 8 = true := by decide +kernel
/-- Rows 320216 to 320223. -/
theorem rows091 : run test 320216 8 = true := by decide +kernel
/-- Rows 320224 to 320231. -/
theorem rows092 : run test 320224 8 = true := by decide +kernel
/-- Rows 320232 to 320239. -/
theorem rows093 : run test 320232 8 = true := by decide +kernel
/-- Rows 320240 to 320247. -/
theorem rows094 : run test 320240 8 = true := by decide +kernel
/-- Rows 320248 to 320255. -/
theorem rows095 : run test 320248 8 = true := by decide +kernel
/-- Rows 320256 to 320263. -/
theorem rows096 : run test 320256 8 = true := by decide +kernel
/-- Rows 320264 to 320271. -/
theorem rows097 : run test 320264 8 = true := by decide +kernel
/-- Rows 320272 to 320279. -/
theorem rows098 : run test 320272 8 = true := by decide +kernel
/-- Rows 320280 to 320287. -/
theorem rows099 : run test 320280 8 = true := by decide +kernel
/-- Rows 320288 to 320295. -/
theorem rows100 : run test 320288 8 = true := by decide +kernel
/-- Rows 320296 to 320303. -/
theorem rows101 : run test 320296 8 = true := by decide +kernel
/-- Rows 320304 to 320311. -/
theorem rows102 : run test 320304 8 = true := by decide +kernel
/-- Rows 320312 to 320319. -/
theorem rows103 : run test 320312 8 = true := by decide +kernel
/-- Rows 320320 to 320327. -/
theorem rows104 : run test 320320 8 = true := by decide +kernel
/-- Rows 320328 to 320335. -/
theorem rows105 : run test 320328 8 = true := by decide +kernel
/-- Rows 320336 to 320343. -/
theorem rows106 : run test 320336 8 = true := by decide +kernel
/-- Rows 320344 to 320351. -/
theorem rows107 : run test 320344 8 = true := by decide +kernel
/-- Rows 320352 to 320359. -/
theorem rows108 : run test 320352 8 = true := by decide +kernel
/-- Rows 320360 to 320367. -/
theorem rows109 : run test 320360 8 = true := by decide +kernel
/-- Rows 320368 to 320375. -/
theorem rows110 : run test 320368 8 = true := by decide +kernel
/-- Rows 320376 to 320383. -/
theorem rows111 : run test 320376 8 = true := by decide +kernel
/-- Rows 320384 to 320391. -/
theorem rows112 : run test 320384 8 = true := by decide +kernel
/-- Rows 320392 to 320399. -/
theorem rows113 : run test 320392 8 = true := by decide +kernel
/-- Rows 320400 to 320407. -/
theorem rows114 : run test 320400 8 = true := by decide +kernel
/-- Rows 320408 to 320415. -/
theorem rows115 : run test 320408 8 = true := by decide +kernel
/-- Rows 320416 to 320423. -/
theorem rows116 : run test 320416 8 = true := by decide +kernel
/-- Rows 320424 to 320431. -/
theorem rows117 : run test 320424 8 = true := by decide +kernel
/-- Rows 320432 to 320439. -/
theorem rows118 : run test 320432 8 = true := by decide +kernel
/-- Rows 320440 to 320447. -/
theorem rows119 : run test 320440 8 = true := by decide +kernel
/-- Rows 320448 to 320455. -/
theorem rows120 : run test 320448 8 = true := by decide +kernel
/-- Rows 320456 to 320463. -/
theorem rows121 : run test 320456 8 = true := by decide +kernel
/-- Rows 320464 to 320471. -/
theorem rows122 : run test 320464 8 = true := by decide +kernel
/-- Rows 320472 to 320479. -/
theorem rows123 : run test 320472 8 = true := by decide +kernel
/-- Rows 320480 to 320487. -/
theorem rows124 : run test 320480 8 = true := by decide +kernel
/-- Rows 320488 to 320495. -/
theorem rows125 : run test 320488 8 = true := by decide +kernel
/-- Rows 320496 to 320503. -/
theorem rows126 : run test 320496 8 = true := by decide +kernel
/-- Rows 320504 to 320511. -/
theorem rows127 : run test 320504 8 = true := by decide +kernel

/-- Rows 319488 to 319615 pass. -/
theorem upto0016 : Upto test 319488 128 :=
  Upto.nil (p := test) (a := 319488) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 319488 to 319743 pass. -/
theorem upto0032 : Upto test 319488 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 319488 to 319871 pass. -/
theorem upto0048 : Upto test 319488 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 319488 to 319999 pass. -/
theorem upto0064 : Upto test 319488 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 319488 to 320127 pass. -/
theorem upto0080 : Upto test 319488 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 319488 to 320255 pass. -/
theorem upto0096 : Upto test 319488 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 319488 to 320383 pass. -/
theorem upto0112 : Upto test 319488 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 319488 to 320511 pass. -/
theorem rows : Upto test 319488 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part312
