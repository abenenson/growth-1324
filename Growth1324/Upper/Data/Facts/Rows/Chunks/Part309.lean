import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part042
import Growth1324.Upper.Data.Rows.Outputs.Part043
import Growth1324.Upper.Data.Rows.Outputs.Part044
import Growth1324.Upper.Data.Rows.Outputs.Part045
import Growth1324.Upper.Data.Rows.Outputs.Part046
import Growth1324.Upper.Data.Rows.Outputs.Part170
import Growth1324.Upper.Data.Rows.Outputs.Part184

/-! Rows 316416 to 317439 of the row test, window 309 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part309` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part309
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[301,302,303,304,305,306,307,309,310,312,313,1096,1097,1098,1099,1235,
    1236,1237,1238,1239],[309],[37,38,39,137,154,155],[3345,3346,3348,3366,3367,3377,3378,3387,3388,3396,3397,3418,
    3425,3432,3439,3446,3448,3449,3466,3467,3469,3471,3472,3473,3474,3475,3476,3479,3482,3483,3484,3485,3486,3491,
    3492,3493,3494,3547,3550,3551,3552,3553,3554,3556,3564,3565,3586,3604,3605,3609,3610,13284,13285,13286,13287,
    13288,13289,13290,13291,13292,13294,13295,13296,13297,13298,13299,13300,13301,13302,13303,13304,13305,13307,13308,
    13309,13310,14370,14371,14372,14373,14374,14375,14376,14377,14378,14379,14380,14381,14382,14383,14384,14385,14386,
    14387,14388,14389,14390,14391,14392,14393,14394,14395,14396],[37,38,39,137,154,155],[309,314,316,318,320,321,323,
    324,325,326,327,328,329,330,333,334,336,337,900,901,902,1017],[67],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 312 (.fork 305 (.fork 303 (.fork 302 (.fork 301 (.one 301 Edges.chunk00301) (.one 302
    Edges.chunk00302)) (.one 303 Edges.chunk00303)) (.fork 304 (.one 304 Edges.chunk00304) (.one 305
    Edges.chunk00305))) (.fork 309 (.fork 307 (.fork 306 (.one 306 Edges.chunk00306) (.one 307 Edges.chunk00307))
    (.one 309 Edges.chunk00309)) (.fork 310 (.one 310 Edges.chunk00310) (.one 312 Edges.chunk00312)))) (.fork 1099
    (.fork 1097 (.fork 1096 (.fork 313 (.one 313 Edges.chunk00313) (.one 1096 Edges.chunk01096)) (.one 1097
    Edges.chunk01097)) (.fork 1098 (.one 1098 Edges.chunk01098) (.one 1099 Edges.chunk01099))) (.fork 1237
    (.fork 1236 (.fork 1235 (.one 1235 Edges.chunk01235) (.one 1236 Edges.chunk01236)) (.one 1237 Edges.chunk01237))
    (.fork 1238 (.one 1238 Edges.chunk01238) (.one 1239 Edges.chunk01239)))))
  gauge := ChunkTree.get (.one 309 Gauges.chunk00309)
  start := ChunkTree.get (.fork 39 (.fork 38 (.fork 37 (.one 37 OutputStarts.chunk00037) (.one 38
    OutputStarts.chunk00038)) (.one 39 OutputStarts.chunk00039)) (.fork 154 (.fork 137 (.one 137
    OutputStarts.chunk00137) (.one 154 OutputStarts.chunk00154)) (.one 155 OutputStarts.chunk00155)))
  out := ChunkTree.get (.fork 13284 (.fork 3475 (.fork 3425 (.fork 3378 (.fork 3366 (.fork 3346 (.fork 3345
    (.one 3345 Outputs.chunk03345) (.one 3346 Outputs.chunk03346)) (.fork 3348 (.one 3348 Outputs.chunk03348)
    (.one 3366 Outputs.chunk03366))) (.fork 3377 (.fork 3367 (.one 3367 Outputs.chunk03367) (.one 3377
    Outputs.chunk03377)) (.one 3378 Outputs.chunk03378))) (.fork 3396 (.fork 3388 (.fork 3387 (.one 3387
    Outputs.chunk03387) (.one 3388 Outputs.chunk03388)) (.one 3396 Outputs.chunk03396)) (.fork 3418 (.fork 3397
    (.one 3397 Outputs.chunk03397) (.one 3418 Outputs.chunk03418)) (.one 3425 Outputs.chunk03425)))) (.fork 3467
    (.fork 3448 (.fork 3439 (.fork 3432 (.one 3432 Outputs.chunk03432) (.one 3439 Outputs.chunk03439)) (.fork 3446
    (.one 3446 Outputs.chunk03446) (.one 3448 Outputs.chunk03448))) (.fork 3466 (.fork 3449 (.one 3449
    Outputs.chunk03449) (.one 3466 Outputs.chunk03466)) (.one 3467 Outputs.chunk03467))) (.fork 3472 (.fork 3471
    (.fork 3469 (.one 3469 Outputs.chunk03469) (.one 3471 Outputs.chunk03471)) (.one 3472 Outputs.chunk03472))
    (.fork 3474 (.fork 3473 (.one 3473 Outputs.chunk03473) (.one 3474 Outputs.chunk03474)) (.one 3475
    Outputs.chunk03475))))) (.fork 3550 (.fork 3486 (.fork 3483 (.fork 3479 (.fork 3476 (.one 3476
    Outputs.chunk03476) (.one 3479 Outputs.chunk03479)) (.fork 3482 (.one 3482 Outputs.chunk03482) (.one 3483
    Outputs.chunk03483))) (.fork 3485 (.fork 3484 (.one 3484 Outputs.chunk03484) (.one 3485 Outputs.chunk03485))
    (.one 3486 Outputs.chunk03486))) (.fork 3493 (.fork 3492 (.fork 3491 (.one 3491 Outputs.chunk03491) (.one 3492
    Outputs.chunk03492)) (.one 3493 Outputs.chunk03493)) (.fork 3547 (.fork 3494 (.one 3494 Outputs.chunk03494)
    (.one 3547 Outputs.chunk03547)) (.one 3550 Outputs.chunk03550)))) (.fork 3565 (.fork 3554 (.fork 3552 (.fork 3551
    (.one 3551 Outputs.chunk03551) (.one 3552 Outputs.chunk03552)) (.fork 3553 (.one 3553 Outputs.chunk03553)
    (.one 3554 Outputs.chunk03554))) (.fork 3564 (.fork 3556 (.one 3556 Outputs.chunk03556) (.one 3564
    Outputs.chunk03564)) (.one 3565 Outputs.chunk03565))) (.fork 3605 (.fork 3604 (.fork 3586 (.one 3586
    Outputs.chunk03586) (.one 3604 Outputs.chunk03604)) (.one 3605 Outputs.chunk03605)) (.fork 3610 (.fork 3609
    (.one 3609 Outputs.chunk03609) (.one 3610 Outputs.chunk03610)) (.one 13284 Outputs.chunk13284)))))) (.fork 14371
    (.fork 13298 (.fork 13291 (.fork 13288 (.fork 13286 (.fork 13285 (.one 13285 Outputs.chunk13285) (.one 13286
    Outputs.chunk13286)) (.fork 13287 (.one 13287 Outputs.chunk13287) (.one 13288 Outputs.chunk13288))) (.fork 13290
    (.fork 13289 (.one 13289 Outputs.chunk13289) (.one 13290 Outputs.chunk13290)) (.one 13291 Outputs.chunk13291)))
    (.fork 13295 (.fork 13294 (.fork 13292 (.one 13292 Outputs.chunk13292) (.one 13294 Outputs.chunk13294))
    (.one 13295 Outputs.chunk13295)) (.fork 13297 (.fork 13296 (.one 13296 Outputs.chunk13296) (.one 13297
    Outputs.chunk13297)) (.one 13298 Outputs.chunk13298)))) (.fork 13305 (.fork 13302 (.fork 13300 (.fork 13299
    (.one 13299 Outputs.chunk13299) (.one 13300 Outputs.chunk13300)) (.fork 13301 (.one 13301 Outputs.chunk13301)
    (.one 13302 Outputs.chunk13302))) (.fork 13304 (.fork 13303 (.one 13303 Outputs.chunk13303) (.one 13304
    Outputs.chunk13304)) (.one 13305 Outputs.chunk13305))) (.fork 13309 (.fork 13308 (.fork 13307 (.one 13307
    Outputs.chunk13307) (.one 13308 Outputs.chunk13308)) (.one 13309 Outputs.chunk13309)) (.fork 14370 (.fork 13310
    (.one 13310 Outputs.chunk13310) (.one 14370 Outputs.chunk14370)) (.one 14371 Outputs.chunk14371))))) (.fork 14384
    (.fork 14378 (.fork 14375 (.fork 14373 (.fork 14372 (.one 14372 Outputs.chunk14372) (.one 14373
    Outputs.chunk14373)) (.fork 14374 (.one 14374 Outputs.chunk14374) (.one 14375 Outputs.chunk14375))) (.fork 14377
    (.fork 14376 (.one 14376 Outputs.chunk14376) (.one 14377 Outputs.chunk14377)) (.one 14378 Outputs.chunk14378)))
    (.fork 14381 (.fork 14380 (.fork 14379 (.one 14379 Outputs.chunk14379) (.one 14380 Outputs.chunk14380))
    (.one 14381 Outputs.chunk14381)) (.fork 14383 (.fork 14382 (.one 14382 Outputs.chunk14382) (.one 14383
    Outputs.chunk14383)) (.one 14384 Outputs.chunk14384)))) (.fork 14390 (.fork 14387 (.fork 14386 (.fork 14385
    (.one 14385 Outputs.chunk14385) (.one 14386 Outputs.chunk14386)) (.one 14387 Outputs.chunk14387)) (.fork 14389
    (.fork 14388 (.one 14388 Outputs.chunk14388) (.one 14389 Outputs.chunk14389)) (.one 14390 Outputs.chunk14390)))
    (.fork 14393 (.fork 14392 (.fork 14391 (.one 14391 Outputs.chunk14391) (.one 14392 Outputs.chunk14392))
    (.one 14393 Outputs.chunk14393)) (.fork 14395 (.fork 14394 (.one 14394 Outputs.chunk14394) (.one 14395
    Outputs.chunk14395)) (.one 14396 Outputs.chunk14396)))))))
  cstart := ChunkTree.get (.fork 39 (.fork 38 (.fork 37 (.one 37 CopyStarts.chunk00037) (.one 38
    CopyStarts.chunk00038)) (.one 39 CopyStarts.chunk00039)) (.fork 154 (.fork 137 (.one 137 CopyStarts.chunk00137)
    (.one 154 CopyStarts.chunk00154)) (.one 155 CopyStarts.chunk00155)))
  copy := ChunkTree.get (.fork 327 (.fork 321 (.fork 316 (.fork 314 (.fork 309 (.one 309 Copies.chunk00309) (.one 314
    Copies.chunk00314)) (.one 316 Copies.chunk00316)) (.fork 320 (.fork 318 (.one 318 Copies.chunk00318) (.one 320
    Copies.chunk00320)) (.one 321 Copies.chunk00321))) (.fork 325 (.fork 324 (.fork 323 (.one 323 Copies.chunk00323)
    (.one 324 Copies.chunk00324)) (.one 325 Copies.chunk00325)) (.fork 326 (.one 326 Copies.chunk00326) (.one 327
    Copies.chunk00327)))) (.fork 336 (.fork 330 (.fork 329 (.fork 328 (.one 328 Copies.chunk00328) (.one 329
    Copies.chunk00329)) (.one 330 Copies.chunk00330)) (.fork 334 (.fork 333 (.one 333 Copies.chunk00333) (.one 334
    Copies.chunk00334)) (.one 336 Copies.chunk00336))) (.fork 901 (.fork 900 (.fork 337 (.one 337 Copies.chunk00337)
    (.one 900 Copies.chunk00900)) (.one 901 Copies.chunk00901)) (.fork 902 (.one 902 Copies.chunk00902) (.one 1017
    Copies.chunk01017)))))
  label := ChunkTree.get (.one 67 Labels.chunk00067)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 316416 to 316423. -/
theorem rows000 : run test 316416 8 = true := by decide +kernel
/-- Rows 316424 to 316431. -/
theorem rows001 : run test 316424 8 = true := by decide +kernel
/-- Rows 316432 to 316439. -/
theorem rows002 : run test 316432 8 = true := by decide +kernel
/-- Rows 316440 to 316447. -/
theorem rows003 : run test 316440 8 = true := by decide +kernel
/-- Rows 316448 to 316455. -/
theorem rows004 : run test 316448 8 = true := by decide +kernel
/-- Rows 316456 to 316463. -/
theorem rows005 : run test 316456 8 = true := by decide +kernel
/-- Rows 316464 to 316471. -/
theorem rows006 : run test 316464 8 = true := by decide +kernel
/-- Rows 316472 to 316479. -/
theorem rows007 : run test 316472 8 = true := by decide +kernel
/-- Rows 316480 to 316487. -/
theorem rows008 : run test 316480 8 = true := by decide +kernel
/-- Rows 316488 to 316495. -/
theorem rows009 : run test 316488 8 = true := by decide +kernel
/-- Rows 316496 to 316503. -/
theorem rows010 : run test 316496 8 = true := by decide +kernel
/-- Rows 316504 to 316511. -/
theorem rows011 : run test 316504 8 = true := by decide +kernel
/-- Rows 316512 to 316519. -/
theorem rows012 : run test 316512 8 = true := by decide +kernel
/-- Rows 316520 to 316527. -/
theorem rows013 : run test 316520 8 = true := by decide +kernel
/-- Rows 316528 to 316535. -/
theorem rows014 : run test 316528 8 = true := by decide +kernel
/-- Rows 316536 to 316543. -/
theorem rows015 : run test 316536 8 = true := by decide +kernel
/-- Rows 316544 to 316551. -/
theorem rows016 : run test 316544 8 = true := by decide +kernel
/-- Rows 316552 to 316559. -/
theorem rows017 : run test 316552 8 = true := by decide +kernel
/-- Rows 316560 to 316567. -/
theorem rows018 : run test 316560 8 = true := by decide +kernel
/-- Rows 316568 to 316575. -/
theorem rows019 : run test 316568 8 = true := by decide +kernel
/-- Rows 316576 to 316583. -/
theorem rows020 : run test 316576 8 = true := by decide +kernel
/-- Rows 316584 to 316591. -/
theorem rows021 : run test 316584 8 = true := by decide +kernel
/-- Rows 316592 to 316599. -/
theorem rows022 : run test 316592 8 = true := by decide +kernel
/-- Rows 316600 to 316607. -/
theorem rows023 : run test 316600 8 = true := by decide +kernel
/-- Rows 316608 to 316615. -/
theorem rows024 : run test 316608 8 = true := by decide +kernel
/-- Rows 316616 to 316623. -/
theorem rows025 : run test 316616 8 = true := by decide +kernel
/-- Rows 316624 to 316631. -/
theorem rows026 : run test 316624 8 = true := by decide +kernel
/-- Rows 316632 to 316639. -/
theorem rows027 : run test 316632 8 = true := by decide +kernel
/-- Rows 316640 to 316647. -/
theorem rows028 : run test 316640 8 = true := by decide +kernel
/-- Rows 316648 to 316655. -/
theorem rows029 : run test 316648 8 = true := by decide +kernel
/-- Rows 316656 to 316663. -/
theorem rows030 : run test 316656 8 = true := by decide +kernel
/-- Rows 316664 to 316671. -/
theorem rows031 : run test 316664 8 = true := by decide +kernel
/-- Rows 316672 to 316679. -/
theorem rows032 : run test 316672 8 = true := by decide +kernel
/-- Rows 316680 to 316687. -/
theorem rows033 : run test 316680 8 = true := by decide +kernel
/-- Rows 316688 to 316695. -/
theorem rows034 : run test 316688 8 = true := by decide +kernel
/-- Rows 316696 to 316703. -/
theorem rows035 : run test 316696 8 = true := by decide +kernel
/-- Rows 316704 to 316711. -/
theorem rows036 : run test 316704 8 = true := by decide +kernel
/-- Rows 316712 to 316719. -/
theorem rows037 : run test 316712 8 = true := by decide +kernel
/-- Rows 316720 to 316727. -/
theorem rows038 : run test 316720 8 = true := by decide +kernel
/-- Rows 316728 to 316735. -/
theorem rows039 : run test 316728 8 = true := by decide +kernel
/-- Rows 316736 to 316743. -/
theorem rows040 : run test 316736 8 = true := by decide +kernel
/-- Rows 316744 to 316751. -/
theorem rows041 : run test 316744 8 = true := by decide +kernel
/-- Rows 316752 to 316759. -/
theorem rows042 : run test 316752 8 = true := by decide +kernel
/-- Rows 316760 to 316767. -/
theorem rows043 : run test 316760 8 = true := by decide +kernel
/-- Rows 316768 to 316775. -/
theorem rows044 : run test 316768 8 = true := by decide +kernel
/-- Rows 316776 to 316783. -/
theorem rows045 : run test 316776 8 = true := by decide +kernel
/-- Rows 316784 to 316791. -/
theorem rows046 : run test 316784 8 = true := by decide +kernel
/-- Rows 316792 to 316799. -/
theorem rows047 : run test 316792 8 = true := by decide +kernel
/-- Rows 316800 to 316807. -/
theorem rows048 : run test 316800 8 = true := by decide +kernel
/-- Rows 316808 to 316815. -/
theorem rows049 : run test 316808 8 = true := by decide +kernel
/-- Rows 316816 to 316823. -/
theorem rows050 : run test 316816 8 = true := by decide +kernel
/-- Rows 316824 to 316831. -/
theorem rows051 : run test 316824 8 = true := by decide +kernel
/-- Rows 316832 to 316839. -/
theorem rows052 : run test 316832 8 = true := by decide +kernel
/-- Rows 316840 to 316847. -/
theorem rows053 : run test 316840 8 = true := by decide +kernel
/-- Rows 316848 to 316855. -/
theorem rows054 : run test 316848 8 = true := by decide +kernel
/-- Rows 316856 to 316863. -/
theorem rows055 : run test 316856 8 = true := by decide +kernel
/-- Rows 316864 to 316871. -/
theorem rows056 : run test 316864 8 = true := by decide +kernel
/-- Rows 316872 to 316879. -/
theorem rows057 : run test 316872 8 = true := by decide +kernel
/-- Rows 316880 to 316887. -/
theorem rows058 : run test 316880 8 = true := by decide +kernel
/-- Rows 316888 to 316895. -/
theorem rows059 : run test 316888 8 = true := by decide +kernel
/-- Rows 316896 to 316903. -/
theorem rows060 : run test 316896 8 = true := by decide +kernel
/-- Rows 316904 to 316911. -/
theorem rows061 : run test 316904 8 = true := by decide +kernel
/-- Rows 316912 to 316919. -/
theorem rows062 : run test 316912 8 = true := by decide +kernel
/-- Rows 316920 to 316927. -/
theorem rows063 : run test 316920 8 = true := by decide +kernel
/-- Rows 316928 to 316935. -/
theorem rows064 : run test 316928 8 = true := by decide +kernel
/-- Rows 316936 to 316943. -/
theorem rows065 : run test 316936 8 = true := by decide +kernel
/-- Rows 316944 to 316951. -/
theorem rows066 : run test 316944 8 = true := by decide +kernel
/-- Rows 316952 to 316959. -/
theorem rows067 : run test 316952 8 = true := by decide +kernel
/-- Rows 316960 to 316967. -/
theorem rows068 : run test 316960 8 = true := by decide +kernel
/-- Rows 316968 to 316975. -/
theorem rows069 : run test 316968 8 = true := by decide +kernel
/-- Rows 316976 to 316983. -/
theorem rows070 : run test 316976 8 = true := by decide +kernel
/-- Rows 316984 to 316991. -/
theorem rows071 : run test 316984 8 = true := by decide +kernel
/-- Rows 316992 to 316999. -/
theorem rows072 : run test 316992 8 = true := by decide +kernel
/-- Rows 317000 to 317007. -/
theorem rows073 : run test 317000 8 = true := by decide +kernel
/-- Rows 317008 to 317015. -/
theorem rows074 : run test 317008 8 = true := by decide +kernel
/-- Rows 317016 to 317023. -/
theorem rows075 : run test 317016 8 = true := by decide +kernel
/-- Rows 317024 to 317031. -/
theorem rows076 : run test 317024 8 = true := by decide +kernel
/-- Rows 317032 to 317039. -/
theorem rows077 : run test 317032 8 = true := by decide +kernel
/-- Rows 317040 to 317047. -/
theorem rows078 : run test 317040 8 = true := by decide +kernel
/-- Rows 317048 to 317055. -/
theorem rows079 : run test 317048 8 = true := by decide +kernel
/-- Rows 317056 to 317063. -/
theorem rows080 : run test 317056 8 = true := by decide +kernel
/-- Rows 317064 to 317071. -/
theorem rows081 : run test 317064 8 = true := by decide +kernel
/-- Rows 317072 to 317079. -/
theorem rows082 : run test 317072 8 = true := by decide +kernel
/-- Rows 317080 to 317087. -/
theorem rows083 : run test 317080 8 = true := by decide +kernel
/-- Rows 317088 to 317095. -/
theorem rows084 : run test 317088 8 = true := by decide +kernel
/-- Rows 317096 to 317103. -/
theorem rows085 : run test 317096 8 = true := by decide +kernel
/-- Rows 317104 to 317111. -/
theorem rows086 : run test 317104 8 = true := by decide +kernel
/-- Rows 317112 to 317119. -/
theorem rows087 : run test 317112 8 = true := by decide +kernel
/-- Rows 317120 to 317127. -/
theorem rows088 : run test 317120 8 = true := by decide +kernel
/-- Rows 317128 to 317135. -/
theorem rows089 : run test 317128 8 = true := by decide +kernel
/-- Rows 317136 to 317143. -/
theorem rows090 : run test 317136 8 = true := by decide +kernel
/-- Rows 317144 to 317151. -/
theorem rows091 : run test 317144 8 = true := by decide +kernel
/-- Rows 317152 to 317159. -/
theorem rows092 : run test 317152 8 = true := by decide +kernel
/-- Rows 317160 to 317167. -/
theorem rows093 : run test 317160 8 = true := by decide +kernel
/-- Rows 317168 to 317175. -/
theorem rows094 : run test 317168 8 = true := by decide +kernel
/-- Rows 317176 to 317183. -/
theorem rows095 : run test 317176 8 = true := by decide +kernel
/-- Rows 317184 to 317191. -/
theorem rows096 : run test 317184 8 = true := by decide +kernel
/-- Rows 317192 to 317199. -/
theorem rows097 : run test 317192 8 = true := by decide +kernel
/-- Rows 317200 to 317207. -/
theorem rows098 : run test 317200 8 = true := by decide +kernel
/-- Rows 317208 to 317215. -/
theorem rows099 : run test 317208 8 = true := by decide +kernel
/-- Rows 317216 to 317223. -/
theorem rows100 : run test 317216 8 = true := by decide +kernel
/-- Rows 317224 to 317231. -/
theorem rows101 : run test 317224 8 = true := by decide +kernel
/-- Rows 317232 to 317239. -/
theorem rows102 : run test 317232 8 = true := by decide +kernel
/-- Rows 317240 to 317247. -/
theorem rows103 : run test 317240 8 = true := by decide +kernel
/-- Rows 317248 to 317255. -/
theorem rows104 : run test 317248 8 = true := by decide +kernel
/-- Rows 317256 to 317263. -/
theorem rows105 : run test 317256 8 = true := by decide +kernel
/-- Rows 317264 to 317271. -/
theorem rows106 : run test 317264 8 = true := by decide +kernel
/-- Rows 317272 to 317279. -/
theorem rows107 : run test 317272 8 = true := by decide +kernel
/-- Rows 317280 to 317287. -/
theorem rows108 : run test 317280 8 = true := by decide +kernel
/-- Rows 317288 to 317295. -/
theorem rows109 : run test 317288 8 = true := by decide +kernel
/-- Rows 317296 to 317303. -/
theorem rows110 : run test 317296 8 = true := by decide +kernel
/-- Rows 317304 to 317311. -/
theorem rows111 : run test 317304 8 = true := by decide +kernel
/-- Rows 317312 to 317319. -/
theorem rows112 : run test 317312 8 = true := by decide +kernel
/-- Rows 317320 to 317327. -/
theorem rows113 : run test 317320 8 = true := by decide +kernel
/-- Rows 317328 to 317335. -/
theorem rows114 : run test 317328 8 = true := by decide +kernel
/-- Rows 317336 to 317343. -/
theorem rows115 : run test 317336 8 = true := by decide +kernel
/-- Rows 317344 to 317351. -/
theorem rows116 : run test 317344 8 = true := by decide +kernel
/-- Rows 317352 to 317359. -/
theorem rows117 : run test 317352 8 = true := by decide +kernel
/-- Rows 317360 to 317367. -/
theorem rows118 : run test 317360 8 = true := by decide +kernel
/-- Rows 317368 to 317375. -/
theorem rows119 : run test 317368 8 = true := by decide +kernel
/-- Rows 317376 to 317383. -/
theorem rows120 : run test 317376 8 = true := by decide +kernel
/-- Rows 317384 to 317391. -/
theorem rows121 : run test 317384 8 = true := by decide +kernel
/-- Rows 317392 to 317399. -/
theorem rows122 : run test 317392 8 = true := by decide +kernel
/-- Rows 317400 to 317407. -/
theorem rows123 : run test 317400 8 = true := by decide +kernel
/-- Rows 317408 to 317415. -/
theorem rows124 : run test 317408 8 = true := by decide +kernel
/-- Rows 317416 to 317423. -/
theorem rows125 : run test 317416 8 = true := by decide +kernel
/-- Rows 317424 to 317431. -/
theorem rows126 : run test 317424 8 = true := by decide +kernel
/-- Rows 317432 to 317439. -/
theorem rows127 : run test 317432 8 = true := by decide +kernel

/-- Rows 316416 to 316543 pass. -/
theorem upto0016 : Upto test 316416 128 :=
  Upto.nil (p := test) (a := 316416) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 316416 to 316671 pass. -/
theorem upto0032 : Upto test 316416 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 316416 to 316799 pass. -/
theorem upto0048 : Upto test 316416 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 316416 to 316927 pass. -/
theorem upto0064 : Upto test 316416 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 316416 to 317055 pass. -/
theorem upto0080 : Upto test 316416 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 316416 to 317183 pass. -/
theorem upto0096 : Upto test 316416 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 316416 to 317311 pass. -/
theorem upto0112 : Upto test 316416 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 316416 to 317439 pass. -/
theorem rows : Upto test 316416 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part309
