import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Labels.Values.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part040
import Growth1324.Upper.Data.Rows.Outputs.Part041
import Growth1324.Upper.Data.Rows.Outputs.Part118
import Growth1324.Upper.Data.Rows.Outputs.Part119
import Growth1324.Upper.Data.Rows.Outputs.Part120

/-! Rows 176128 to 177151 of the row test, window 172 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part172` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part172
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[293,294,295,296,676,677,678,679,680,681,682,683,684,685,688,689,690,
    691],[172],[36,37,84,85,86],[3129,3130,3135,3147,3148,3159,3160,3163,3164,3165,3168,3169,3172,3173,3174,3175,3176,
    3177,3178,3179,3180,3195,3196,3201,9266,9267,9268,9269,9270,9271,9272,9273,9274,9275,9277,9278,9279,9281,9283,
    9285,9286,9288,9289,9290,9292,9293,9294,9295,9298,9299,9300,9301,9302,9303,9304,9305,9307,9308,9309,9310,9311,
    9312,9314,9316,9320,9321,9322,9323,9324,9325,9327,9329,9341,9342,9343,9344,9345,9346,9347,9348,9349,9350,9351,
    9352,9353,9354,9355,9356,9357,9358,9359,9360,9361,9362,9363,9364,9365,9366,9367,9368,9369,9370,9371,9372,9373,
    9374,9375,9376,9377,9378,9379,9380,9381,9382,9383,9384,9385,9386,9387,9388,9389,9390,9391,9392,9393,9394,9395,
    9396,9397,9398,9399,9400,9401,9402,9403,9404,9405,9406,9407,9408,9409,9410,9411,9412,9413,9414,9415],[36,37,84,85,
    86],[252,255,256,263,264,267,268,270,271,275,276,278,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,
    636,637,638,639,640,641,642,643,644,645,646,647,648,649],[21,22,34,40,43,56,63,66,72,76,88,95,98,105],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 680 (.fork 676 (.fork 295 (.fork 294 (.fork 293 (.one 293 Edges.chunk00293) (.one 294
    Edges.chunk00294)) (.one 295 Edges.chunk00295)) (.fork 296 (.one 296 Edges.chunk00296) (.one 676
    Edges.chunk00676))) (.fork 678 (.fork 677 (.one 677 Edges.chunk00677) (.one 678 Edges.chunk00678)) (.fork 679
    (.one 679 Edges.chunk00679) (.one 680 Edges.chunk00680)))) (.fork 685 (.fork 683 (.fork 682 (.fork 681 (.one 681
    Edges.chunk00681) (.one 682 Edges.chunk00682)) (.one 683 Edges.chunk00683)) (.fork 684 (.one 684
    Edges.chunk00684) (.one 685 Edges.chunk00685))) (.fork 689 (.fork 688 (.one 688 Edges.chunk00688) (.one 689
    Edges.chunk00689)) (.fork 690 (.one 690 Edges.chunk00690) (.one 691 Edges.chunk00691)))))
  gauge := ChunkTree.get (.one 172 Gauges.chunk00172)
  start := ChunkTree.get (.fork 84 (.fork 37 (.fork 36 (.one 36 OutputStarts.chunk00036) (.one 37
    OutputStarts.chunk00037)) (.one 84 OutputStarts.chunk00084)) (.fork 85 (.one 85 OutputStarts.chunk00085) (.one 86
    OutputStarts.chunk00086)))
  out := ChunkTree.get (.fork 9342 (.fork 9279 (.fork 3178 (.fork 3165 (.fork 3148 (.fork 3135 (.fork 3130
    (.fork 3129 (.one 3129 Outputs.chunk03129) (.one 3130 Outputs.chunk03130)) (.one 3135 Outputs.chunk03135))
    (.fork 3147 (.one 3147 Outputs.chunk03147) (.one 3148 Outputs.chunk03148))) (.fork 3163 (.fork 3160 (.fork 3159
    (.one 3159 Outputs.chunk03159) (.one 3160 Outputs.chunk03160)) (.one 3163 Outputs.chunk03163)) (.fork 3164
    (.one 3164 Outputs.chunk03164) (.one 3165 Outputs.chunk03165)))) (.fork 3174 (.fork 3172 (.fork 3169 (.fork 3168
    (.one 3168 Outputs.chunk03168) (.one 3169 Outputs.chunk03169)) (.one 3172 Outputs.chunk03172)) (.fork 3173
    (.one 3173 Outputs.chunk03173) (.one 3174 Outputs.chunk03174))) (.fork 3176 (.fork 3175 (.one 3175
    Outputs.chunk03175) (.one 3176 Outputs.chunk03176)) (.fork 3177 (.one 3177 Outputs.chunk03177) (.one 3178
    Outputs.chunk03178))))) (.fork 9269 (.fork 3201 (.fork 3195 (.fork 3180 (.fork 3179 (.one 3179
    Outputs.chunk03179) (.one 3180 Outputs.chunk03180)) (.one 3195 Outputs.chunk03195)) (.fork 3196 (.one 3196
    Outputs.chunk03196) (.one 3201 Outputs.chunk03201))) (.fork 9267 (.fork 9266 (.one 9266 Outputs.chunk09266)
    (.one 9267 Outputs.chunk09267)) (.fork 9268 (.one 9268 Outputs.chunk09268) (.one 9269 Outputs.chunk09269))))
    (.fork 9274 (.fork 9272 (.fork 9271 (.fork 9270 (.one 9270 Outputs.chunk09270) (.one 9271 Outputs.chunk09271))
    (.one 9272 Outputs.chunk09272)) (.fork 9273 (.one 9273 Outputs.chunk09273) (.one 9274 Outputs.chunk09274)))
    (.fork 9277 (.fork 9275 (.one 9275 Outputs.chunk09275) (.one 9277 Outputs.chunk09277)) (.fork 9278 (.one 9278
    Outputs.chunk09278) (.one 9279 Outputs.chunk09279)))))) (.fork 9305 (.fork 9294 (.fork 9288 (.fork 9285
    (.fork 9283 (.fork 9281 (.one 9281 Outputs.chunk09281) (.one 9283 Outputs.chunk09283)) (.one 9285
    Outputs.chunk09285)) (.fork 9286 (.one 9286 Outputs.chunk09286) (.one 9288 Outputs.chunk09288))) (.fork 9292
    (.fork 9290 (.fork 9289 (.one 9289 Outputs.chunk09289) (.one 9290 Outputs.chunk09290)) (.one 9292
    Outputs.chunk09292)) (.fork 9293 (.one 9293 Outputs.chunk09293) (.one 9294 Outputs.chunk09294)))) (.fork 9301
    (.fork 9299 (.fork 9298 (.fork 9295 (.one 9295 Outputs.chunk09295) (.one 9298 Outputs.chunk09298)) (.one 9299
    Outputs.chunk09299)) (.fork 9300 (.one 9300 Outputs.chunk09300) (.one 9301 Outputs.chunk09301))) (.fork 9303
    (.fork 9302 (.one 9302 Outputs.chunk09302) (.one 9303 Outputs.chunk09303)) (.fork 9304 (.one 9304
    Outputs.chunk09304) (.one 9305 Outputs.chunk09305))))) (.fork 9320 (.fork 9311 (.fork 9309 (.fork 9308
    (.fork 9307 (.one 9307 Outputs.chunk09307) (.one 9308 Outputs.chunk09308)) (.one 9309 Outputs.chunk09309))
    (.fork 9310 (.one 9310 Outputs.chunk09310) (.one 9311 Outputs.chunk09311))) (.fork 9314 (.fork 9312 (.one 9312
    Outputs.chunk09312) (.one 9314 Outputs.chunk09314)) (.fork 9316 (.one 9316 Outputs.chunk09316) (.one 9320
    Outputs.chunk09320)))) (.fork 9325 (.fork 9323 (.fork 9322 (.fork 9321 (.one 9321 Outputs.chunk09321) (.one 9322
    Outputs.chunk09322)) (.one 9323 Outputs.chunk09323)) (.fork 9324 (.one 9324 Outputs.chunk09324) (.one 9325
    Outputs.chunk09325))) (.fork 9329 (.fork 9327 (.one 9327 Outputs.chunk09327) (.one 9329 Outputs.chunk09329))
    (.fork 9341 (.one 9341 Outputs.chunk09341) (.one 9342 Outputs.chunk09342))))))) (.fork 9379 (.fork 9361
    (.fork 9352 (.fork 9347 (.fork 9345 (.fork 9344 (.fork 9343 (.one 9343 Outputs.chunk09343) (.one 9344
    Outputs.chunk09344)) (.one 9345 Outputs.chunk09345)) (.fork 9346 (.one 9346 Outputs.chunk09346) (.one 9347
    Outputs.chunk09347))) (.fork 9350 (.fork 9349 (.fork 9348 (.one 9348 Outputs.chunk09348) (.one 9349
    Outputs.chunk09349)) (.one 9350 Outputs.chunk09350)) (.fork 9351 (.one 9351 Outputs.chunk09351) (.one 9352
    Outputs.chunk09352)))) (.fork 9357 (.fork 9355 (.fork 9354 (.fork 9353 (.one 9353 Outputs.chunk09353) (.one 9354
    Outputs.chunk09354)) (.one 9355 Outputs.chunk09355)) (.fork 9356 (.one 9356 Outputs.chunk09356) (.one 9357
    Outputs.chunk09357))) (.fork 9359 (.fork 9358 (.one 9358 Outputs.chunk09358) (.one 9359 Outputs.chunk09359))
    (.fork 9360 (.one 9360 Outputs.chunk09360) (.one 9361 Outputs.chunk09361))))) (.fork 9370 (.fork 9366 (.fork 9364
    (.fork 9363 (.fork 9362 (.one 9362 Outputs.chunk09362) (.one 9363 Outputs.chunk09363)) (.one 9364
    Outputs.chunk09364)) (.fork 9365 (.one 9365 Outputs.chunk09365) (.one 9366 Outputs.chunk09366))) (.fork 9368
    (.fork 9367 (.one 9367 Outputs.chunk09367) (.one 9368 Outputs.chunk09368)) (.fork 9369 (.one 9369
    Outputs.chunk09369) (.one 9370 Outputs.chunk09370)))) (.fork 9375 (.fork 9373 (.fork 9372 (.fork 9371 (.one 9371
    Outputs.chunk09371) (.one 9372 Outputs.chunk09372)) (.one 9373 Outputs.chunk09373)) (.fork 9374 (.one 9374
    Outputs.chunk09374) (.one 9375 Outputs.chunk09375))) (.fork 9377 (.fork 9376 (.one 9376 Outputs.chunk09376)
    (.one 9377 Outputs.chunk09377)) (.fork 9378 (.one 9378 Outputs.chunk09378) (.one 9379 Outputs.chunk09379))))))
    (.fork 9397 (.fork 9388 (.fork 9384 (.fork 9382 (.fork 9381 (.fork 9380 (.one 9380 Outputs.chunk09380) (.one 9381
    Outputs.chunk09381)) (.one 9382 Outputs.chunk09382)) (.fork 9383 (.one 9383 Outputs.chunk09383) (.one 9384
    Outputs.chunk09384))) (.fork 9386 (.fork 9385 (.one 9385 Outputs.chunk09385) (.one 9386 Outputs.chunk09386))
    (.fork 9387 (.one 9387 Outputs.chunk09387) (.one 9388 Outputs.chunk09388)))) (.fork 9393 (.fork 9391 (.fork 9390
    (.fork 9389 (.one 9389 Outputs.chunk09389) (.one 9390 Outputs.chunk09390)) (.one 9391 Outputs.chunk09391))
    (.fork 9392 (.one 9392 Outputs.chunk09392) (.one 9393 Outputs.chunk09393))) (.fork 9395 (.fork 9394 (.one 9394
    Outputs.chunk09394) (.one 9395 Outputs.chunk09395)) (.fork 9396 (.one 9396 Outputs.chunk09396) (.one 9397
    Outputs.chunk09397))))) (.fork 9406 (.fork 9402 (.fork 9400 (.fork 9399 (.fork 9398 (.one 9398
    Outputs.chunk09398) (.one 9399 Outputs.chunk09399)) (.one 9400 Outputs.chunk09400)) (.fork 9401 (.one 9401
    Outputs.chunk09401) (.one 9402 Outputs.chunk09402))) (.fork 9404 (.fork 9403 (.one 9403 Outputs.chunk09403)
    (.one 9404 Outputs.chunk09404)) (.fork 9405 (.one 9405 Outputs.chunk09405) (.one 9406 Outputs.chunk09406))))
    (.fork 9411 (.fork 9409 (.fork 9408 (.fork 9407 (.one 9407 Outputs.chunk09407) (.one 9408 Outputs.chunk09408))
    (.one 9409 Outputs.chunk09409)) (.fork 9410 (.one 9410 Outputs.chunk09410) (.one 9411 Outputs.chunk09411)))
    (.fork 9413 (.fork 9412 (.one 9412 Outputs.chunk09412) (.one 9413 Outputs.chunk09413)) (.fork 9414 (.one 9414
    Outputs.chunk09414) (.one 9415 Outputs.chunk09415))))))))
  cstart := ChunkTree.get (.fork 84 (.fork 37 (.fork 36 (.one 36 CopyStarts.chunk00036) (.one 37
    CopyStarts.chunk00037)) (.one 84 CopyStarts.chunk00084)) (.fork 85 (.one 85 CopyStarts.chunk00085) (.one 86
    CopyStarts.chunk00086)))
  copy := ChunkTree.get (.fork 629 (.fork 276 (.fork 267 (.fork 256 (.fork 255 (.fork 252 (.one 252
    Copies.chunk00252) (.one 255 Copies.chunk00255)) (.one 256 Copies.chunk00256)) (.fork 264 (.fork 263 (.one 263
    Copies.chunk00263) (.one 264 Copies.chunk00264)) (.one 267 Copies.chunk00267))) (.fork 271 (.fork 270 (.fork 268
    (.one 268 Copies.chunk00268) (.one 270 Copies.chunk00270)) (.one 271 Copies.chunk00271)) (.fork 275 (.one 275
    Copies.chunk00275) (.one 276 Copies.chunk00276)))) (.fork 624 (.fork 622 (.fork 621 (.fork 278 (.one 278
    Copies.chunk00278) (.one 621 Copies.chunk00621)) (.one 622 Copies.chunk00622)) (.fork 623 (.one 623
    Copies.chunk00623) (.one 624 Copies.chunk00624))) (.fork 627 (.fork 626 (.fork 625 (.one 625 Copies.chunk00625)
    (.one 626 Copies.chunk00626)) (.one 627 Copies.chunk00627)) (.fork 628 (.one 628 Copies.chunk00628) (.one 629
    Copies.chunk00629))))) (.fork 639 (.fork 634 (.fork 632 (.fork 631 (.fork 630 (.one 630 Copies.chunk00630)
    (.one 631 Copies.chunk00631)) (.one 632 Copies.chunk00632)) (.fork 633 (.one 633 Copies.chunk00633) (.one 634
    Copies.chunk00634))) (.fork 637 (.fork 636 (.fork 635 (.one 635 Copies.chunk00635) (.one 636 Copies.chunk00636))
    (.one 637 Copies.chunk00637)) (.fork 638 (.one 638 Copies.chunk00638) (.one 639 Copies.chunk00639)))) (.fork 644
    (.fork 642 (.fork 641 (.fork 640 (.one 640 Copies.chunk00640) (.one 641 Copies.chunk00641)) (.one 642
    Copies.chunk00642)) (.fork 643 (.one 643 Copies.chunk00643) (.one 644 Copies.chunk00644))) (.fork 647 (.fork 646
    (.fork 645 (.one 645 Copies.chunk00645) (.one 646 Copies.chunk00646)) (.one 647 Copies.chunk00647)) (.fork 648
    (.one 648 Copies.chunk00648) (.one 649 Copies.chunk00649))))))
  label := ChunkTree.get (.fork 63 (.fork 40 (.fork 22 (.fork 21 (.one 21 Labels.chunk00021) (.one 22
    Labels.chunk00022)) (.fork 34 (.one 34 Labels.chunk00034) (.one 40 Labels.chunk00040))) (.fork 56 (.fork 43
    (.one 43 Labels.chunk00043) (.one 56 Labels.chunk00056)) (.one 63 Labels.chunk00063))) (.fork 88 (.fork 72
    (.fork 66 (.one 66 Labels.chunk00066) (.one 72 Labels.chunk00072)) (.fork 76 (.one 76 Labels.chunk00076) (.one 88
    Labels.chunk00088))) (.fork 98 (.fork 95 (.one 95 Labels.chunk00095) (.one 98 Labels.chunk00098)) (.one 105
    Labels.chunk00105))))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 176128 to 176135. -/
theorem rows000 : run test 176128 8 = true := by decide +kernel
/-- Rows 176136 to 176143. -/
theorem rows001 : run test 176136 8 = true := by decide +kernel
/-- Rows 176144 to 176151. -/
theorem rows002 : run test 176144 8 = true := by decide +kernel
/-- Rows 176152 to 176159. -/
theorem rows003 : run test 176152 8 = true := by decide +kernel
/-- Rows 176160 to 176167. -/
theorem rows004 : run test 176160 8 = true := by decide +kernel
/-- Rows 176168 to 176175. -/
theorem rows005 : run test 176168 8 = true := by decide +kernel
/-- Rows 176176 to 176183. -/
theorem rows006 : run test 176176 8 = true := by decide +kernel
/-- Rows 176184 to 176191. -/
theorem rows007 : run test 176184 8 = true := by decide +kernel
/-- Rows 176192 to 176199. -/
theorem rows008 : run test 176192 8 = true := by decide +kernel
/-- Rows 176200 to 176207. -/
theorem rows009 : run test 176200 8 = true := by decide +kernel
/-- Rows 176208 to 176215. -/
theorem rows010 : run test 176208 8 = true := by decide +kernel
/-- Rows 176216 to 176223. -/
theorem rows011 : run test 176216 8 = true := by decide +kernel
/-- Rows 176224 to 176231. -/
theorem rows012 : run test 176224 8 = true := by decide +kernel
/-- Rows 176232 to 176239. -/
theorem rows013 : run test 176232 8 = true := by decide +kernel
/-- Rows 176240 to 176247. -/
theorem rows014 : run test 176240 8 = true := by decide +kernel
/-- Rows 176248 to 176255. -/
theorem rows015 : run test 176248 8 = true := by decide +kernel
/-- Rows 176256 to 176263. -/
theorem rows016 : run test 176256 8 = true := by decide +kernel
/-- Rows 176264 to 176271. -/
theorem rows017 : run test 176264 8 = true := by decide +kernel
/-- Rows 176272 to 176279. -/
theorem rows018 : run test 176272 8 = true := by decide +kernel
/-- Rows 176280 to 176287. -/
theorem rows019 : run test 176280 8 = true := by decide +kernel
/-- Rows 176288 to 176295. -/
theorem rows020 : run test 176288 8 = true := by decide +kernel
/-- Rows 176296 to 176303. -/
theorem rows021 : run test 176296 8 = true := by decide +kernel
/-- Rows 176304 to 176311. -/
theorem rows022 : run test 176304 8 = true := by decide +kernel
/-- Rows 176312 to 176319. -/
theorem rows023 : run test 176312 8 = true := by decide +kernel
/-- Rows 176320 to 176327. -/
theorem rows024 : run test 176320 8 = true := by decide +kernel
/-- Rows 176328 to 176335. -/
theorem rows025 : run test 176328 8 = true := by decide +kernel
/-- Rows 176336 to 176343. -/
theorem rows026 : run test 176336 8 = true := by decide +kernel
/-- Rows 176344 to 176351. -/
theorem rows027 : run test 176344 8 = true := by decide +kernel
/-- Rows 176352 to 176359. -/
theorem rows028 : run test 176352 8 = true := by decide +kernel
/-- Rows 176360 to 176367. -/
theorem rows029 : run test 176360 8 = true := by decide +kernel
/-- Rows 176368 to 176375. -/
theorem rows030 : run test 176368 8 = true := by decide +kernel
/-- Rows 176376 to 176383. -/
theorem rows031 : run test 176376 8 = true := by decide +kernel
/-- Rows 176384 to 176391. -/
theorem rows032 : run test 176384 8 = true := by decide +kernel
/-- Rows 176392 to 176399. -/
theorem rows033 : run test 176392 8 = true := by decide +kernel
/-- Rows 176400 to 176407. -/
theorem rows034 : run test 176400 8 = true := by decide +kernel
/-- Rows 176408 to 176415. -/
theorem rows035 : run test 176408 8 = true := by decide +kernel
/-- Rows 176416 to 176423. -/
theorem rows036 : run test 176416 8 = true := by decide +kernel
/-- Rows 176424 to 176431. -/
theorem rows037 : run test 176424 8 = true := by decide +kernel
/-- Rows 176432 to 176439. -/
theorem rows038 : run test 176432 8 = true := by decide +kernel
/-- Rows 176440 to 176447. -/
theorem rows039 : run test 176440 8 = true := by decide +kernel
/-- Rows 176448 to 176455. -/
theorem rows040 : run test 176448 8 = true := by decide +kernel
/-- Rows 176456 to 176463. -/
theorem rows041 : run test 176456 8 = true := by decide +kernel
/-- Rows 176464 to 176471. -/
theorem rows042 : run test 176464 8 = true := by decide +kernel
/-- Rows 176472 to 176479. -/
theorem rows043 : run test 176472 8 = true := by decide +kernel
/-- Rows 176480 to 176487. -/
theorem rows044 : run test 176480 8 = true := by decide +kernel
/-- Rows 176488 to 176495. -/
theorem rows045 : run test 176488 8 = true := by decide +kernel
/-- Rows 176496 to 176503. -/
theorem rows046 : run test 176496 8 = true := by decide +kernel
/-- Rows 176504 to 176511. -/
theorem rows047 : run test 176504 8 = true := by decide +kernel
/-- Rows 176512 to 176519. -/
theorem rows048 : run test 176512 8 = true := by decide +kernel
/-- Rows 176520 to 176527. -/
theorem rows049 : run test 176520 8 = true := by decide +kernel
/-- Rows 176528 to 176535. -/
theorem rows050 : run test 176528 8 = true := by decide +kernel
/-- Rows 176536 to 176543. -/
theorem rows051 : run test 176536 8 = true := by decide +kernel
/-- Rows 176544 to 176551. -/
theorem rows052 : run test 176544 8 = true := by decide +kernel
/-- Rows 176552 to 176559. -/
theorem rows053 : run test 176552 8 = true := by decide +kernel
/-- Rows 176560 to 176567. -/
theorem rows054 : run test 176560 8 = true := by decide +kernel
/-- Rows 176568 to 176575. -/
theorem rows055 : run test 176568 8 = true := by decide +kernel
/-- Rows 176576 to 176583. -/
theorem rows056 : run test 176576 8 = true := by decide +kernel
/-- Rows 176584 to 176591. -/
theorem rows057 : run test 176584 8 = true := by decide +kernel
/-- Rows 176592 to 176599. -/
theorem rows058 : run test 176592 8 = true := by decide +kernel
/-- Rows 176600 to 176607. -/
theorem rows059 : run test 176600 8 = true := by decide +kernel
/-- Rows 176608 to 176615. -/
theorem rows060 : run test 176608 8 = true := by decide +kernel
/-- Rows 176616 to 176623. -/
theorem rows061 : run test 176616 8 = true := by decide +kernel
/-- Rows 176624 to 176631. -/
theorem rows062 : run test 176624 8 = true := by decide +kernel
/-- Rows 176632 to 176639. -/
theorem rows063 : run test 176632 8 = true := by decide +kernel
/-- Rows 176640 to 176647. -/
theorem rows064 : run test 176640 8 = true := by decide +kernel
/-- Rows 176648 to 176655. -/
theorem rows065 : run test 176648 8 = true := by decide +kernel
/-- Rows 176656 to 176663. -/
theorem rows066 : run test 176656 8 = true := by decide +kernel
/-- Rows 176664 to 176671. -/
theorem rows067 : run test 176664 8 = true := by decide +kernel
/-- Rows 176672 to 176679. -/
theorem rows068 : run test 176672 8 = true := by decide +kernel
/-- Rows 176680 to 176687. -/
theorem rows069 : run test 176680 8 = true := by decide +kernel
/-- Rows 176688 to 176695. -/
theorem rows070 : run test 176688 8 = true := by decide +kernel
/-- Rows 176696 to 176703. -/
theorem rows071 : run test 176696 8 = true := by decide +kernel
/-- Rows 176704 to 176711. -/
theorem rows072 : run test 176704 8 = true := by decide +kernel
/-- Rows 176712 to 176719. -/
theorem rows073 : run test 176712 8 = true := by decide +kernel
/-- Rows 176720 to 176727. -/
theorem rows074 : run test 176720 8 = true := by decide +kernel
/-- Rows 176728 to 176735. -/
theorem rows075 : run test 176728 8 = true := by decide +kernel
/-- Rows 176736 to 176743. -/
theorem rows076 : run test 176736 8 = true := by decide +kernel
/-- Rows 176744 to 176751. -/
theorem rows077 : run test 176744 8 = true := by decide +kernel
/-- Rows 176752 to 176759. -/
theorem rows078 : run test 176752 8 = true := by decide +kernel
/-- Rows 176760 to 176767. -/
theorem rows079 : run test 176760 8 = true := by decide +kernel
/-- Rows 176768 to 176775. -/
theorem rows080 : run test 176768 8 = true := by decide +kernel
/-- Rows 176776 to 176783. -/
theorem rows081 : run test 176776 8 = true := by decide +kernel
/-- Rows 176784 to 176791. -/
theorem rows082 : run test 176784 8 = true := by decide +kernel
/-- Rows 176792 to 176799. -/
theorem rows083 : run test 176792 8 = true := by decide +kernel
/-- Rows 176800 to 176807. -/
theorem rows084 : run test 176800 8 = true := by decide +kernel
/-- Rows 176808 to 176815. -/
theorem rows085 : run test 176808 8 = true := by decide +kernel
/-- Rows 176816 to 176823. -/
theorem rows086 : run test 176816 8 = true := by decide +kernel
/-- Rows 176824 to 176831. -/
theorem rows087 : run test 176824 8 = true := by decide +kernel
/-- Rows 176832 to 176839. -/
theorem rows088 : run test 176832 8 = true := by decide +kernel
/-- Rows 176840 to 176847. -/
theorem rows089 : run test 176840 8 = true := by decide +kernel
/-- Rows 176848 to 176855. -/
theorem rows090 : run test 176848 8 = true := by decide +kernel
/-- Rows 176856 to 176863. -/
theorem rows091 : run test 176856 8 = true := by decide +kernel
/-- Rows 176864 to 176871. -/
theorem rows092 : run test 176864 8 = true := by decide +kernel
/-- Rows 176872 to 176879. -/
theorem rows093 : run test 176872 8 = true := by decide +kernel
/-- Rows 176880 to 176887. -/
theorem rows094 : run test 176880 8 = true := by decide +kernel
/-- Rows 176888 to 176895. -/
theorem rows095 : run test 176888 8 = true := by decide +kernel
/-- Rows 176896 to 176903. -/
theorem rows096 : run test 176896 8 = true := by decide +kernel
/-- Rows 176904 to 176911. -/
theorem rows097 : run test 176904 8 = true := by decide +kernel
/-- Rows 176912 to 176919. -/
theorem rows098 : run test 176912 8 = true := by decide +kernel
/-- Rows 176920 to 176927. -/
theorem rows099 : run test 176920 8 = true := by decide +kernel
/-- Rows 176928 to 176935. -/
theorem rows100 : run test 176928 8 = true := by decide +kernel
/-- Rows 176936 to 176943. -/
theorem rows101 : run test 176936 8 = true := by decide +kernel
/-- Rows 176944 to 176951. -/
theorem rows102 : run test 176944 8 = true := by decide +kernel
/-- Rows 176952 to 176959. -/
theorem rows103 : run test 176952 8 = true := by decide +kernel
/-- Rows 176960 to 176967. -/
theorem rows104 : run test 176960 8 = true := by decide +kernel
/-- Rows 176968 to 176975. -/
theorem rows105 : run test 176968 8 = true := by decide +kernel
/-- Rows 176976 to 176983. -/
theorem rows106 : run test 176976 8 = true := by decide +kernel
/-- Rows 176984 to 176991. -/
theorem rows107 : run test 176984 8 = true := by decide +kernel
/-- Rows 176992 to 176999. -/
theorem rows108 : run test 176992 8 = true := by decide +kernel
/-- Rows 177000 to 177007. -/
theorem rows109 : run test 177000 8 = true := by decide +kernel
/-- Rows 177008 to 177015. -/
theorem rows110 : run test 177008 8 = true := by decide +kernel
/-- Rows 177016 to 177023. -/
theorem rows111 : run test 177016 8 = true := by decide +kernel
/-- Rows 177024 to 177031. -/
theorem rows112 : run test 177024 8 = true := by decide +kernel
/-- Rows 177032 to 177039. -/
theorem rows113 : run test 177032 8 = true := by decide +kernel
/-- Rows 177040 to 177047. -/
theorem rows114 : run test 177040 8 = true := by decide +kernel
/-- Rows 177048 to 177055. -/
theorem rows115 : run test 177048 8 = true := by decide +kernel
/-- Rows 177056 to 177063. -/
theorem rows116 : run test 177056 8 = true := by decide +kernel
/-- Rows 177064 to 177071. -/
theorem rows117 : run test 177064 8 = true := by decide +kernel
/-- Rows 177072 to 177079. -/
theorem rows118 : run test 177072 8 = true := by decide +kernel
/-- Rows 177080 to 177087. -/
theorem rows119 : run test 177080 8 = true := by decide +kernel
/-- Rows 177088 to 177095. -/
theorem rows120 : run test 177088 8 = true := by decide +kernel
/-- Rows 177096 to 177103. -/
theorem rows121 : run test 177096 8 = true := by decide +kernel
/-- Rows 177104 to 177111. -/
theorem rows122 : run test 177104 8 = true := by decide +kernel
/-- Rows 177112 to 177119. -/
theorem rows123 : run test 177112 8 = true := by decide +kernel
/-- Rows 177120 to 177127. -/
theorem rows124 : run test 177120 8 = true := by decide +kernel
/-- Rows 177128 to 177135. -/
theorem rows125 : run test 177128 8 = true := by decide +kernel
/-- Rows 177136 to 177143. -/
theorem rows126 : run test 177136 8 = true := by decide +kernel
/-- Rows 177144 to 177151. -/
theorem rows127 : run test 177144 8 = true := by decide +kernel

/-- Rows 176128 to 176255 pass. -/
theorem upto0016 : Upto test 176128 128 :=
  Upto.nil (p := test) (a := 176128) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 176128 to 176383 pass. -/
theorem upto0032 : Upto test 176128 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 176128 to 176511 pass. -/
theorem upto0048 : Upto test 176128 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 176128 to 176639 pass. -/
theorem upto0064 : Upto test 176128 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 176128 to 176767 pass. -/
theorem upto0080 : Upto test 176128 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 176128 to 176895 pass. -/
theorem upto0096 : Upto test 176128 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 176128 to 177023 pass. -/
theorem upto0112 : Upto test 176128 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 176128 to 177151 pass. -/
theorem rows : Upto test 176128 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part172
