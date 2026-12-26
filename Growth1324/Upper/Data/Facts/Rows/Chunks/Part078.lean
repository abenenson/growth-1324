import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part040
import Growth1324.Upper.Data.Rows.Outputs.Part041
import Growth1324.Upper.Data.Rows.Outputs.Part045
import Growth1324.Upper.Data.Rows.Outputs.Part046

/-! Rows 79872 to 80895 of the row test, window 78 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part078` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part078
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[293,294,295,296,308,309,310,311,312,313,314,315],[78],[36,37,38,39],
    [3127,3128,3133,3134,3139,3140,3141,3142,3143,3144,3146,3151,3152,3153,3154,3155,3156,3157,3158,3159,3193,3194,
    3199,3200,3541,3542,3543,3544,3546,3547,3548,3549,3550,3551,3552,3553,3554,3556,3557,3558,3559,3560,3561,3562,
    3563,3564,3565,3566,3567,3568,3569,3570,3571,3572,3573,3574,3575,3576,3577,3578,3579,3580,3581,3582,3583,3584,
    3585,3586,3587,3588,3589,3590,3591,3592,3593,3594,3595,3596,3597,3598,3599,3600,3601,3602,3603,3604,3605,3606,
    3607,3608,3609,3610,3611,3612,3613,3614,3615,3616,3617,3618,3619,3620,3621,3622,3623,3624,3625,3626,3627,3628,
    3629,3630,3631,3632,3633,3634,3635,3636,3637,3638,3639,3640,3641,3642,3643,3644,3645,3646,3647,3648,3649,3650,
    3651,3652,3653,3654,3655,3656,3657,3658,3659,3660,3661],[36,37,38,39],[250,251,262,265,266,267,274,277,327,328,
    329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350],[0,3,75],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 309 (.fork 295 (.fork 294 (.fork 293 (.one 293 Edges.chunk00293) (.one 294
    Edges.chunk00294)) (.one 295 Edges.chunk00295)) (.fork 308 (.fork 296 (.one 296 Edges.chunk00296) (.one 308
    Edges.chunk00308)) (.one 309 Edges.chunk00309))) (.fork 312 (.fork 311 (.fork 310 (.one 310 Edges.chunk00310)
    (.one 311 Edges.chunk00311)) (.one 312 Edges.chunk00312)) (.fork 314 (.fork 313 (.one 313 Edges.chunk00313)
    (.one 314 Edges.chunk00314)) (.one 315 Edges.chunk00315))))
  gauge := ChunkTree.get (.one 78 Gauges.chunk00078)
  start := ChunkTree.get (.fork 37 (.fork 36 (.one 36 OutputStarts.chunk00036) (.one 37 OutputStarts.chunk00037))
    (.fork 38 (.one 38 OutputStarts.chunk00038) (.one 39 OutputStarts.chunk00039)))
  out := ChunkTree.get (.fork 3590 (.fork 3553 (.fork 3157 (.fork 3143 (.fork 3139 (.fork 3133 (.fork 3128
    (.fork 3127 (.one 3127 Outputs.chunk03127) (.one 3128 Outputs.chunk03128)) (.one 3133 Outputs.chunk03133))
    (.fork 3134 (.one 3134 Outputs.chunk03134) (.one 3139 Outputs.chunk03139))) (.fork 3141 (.fork 3140 (.one 3140
    Outputs.chunk03140) (.one 3141 Outputs.chunk03141)) (.fork 3142 (.one 3142 Outputs.chunk03142) (.one 3143
    Outputs.chunk03143)))) (.fork 3153 (.fork 3151 (.fork 3146 (.fork 3144 (.one 3144 Outputs.chunk03144) (.one 3146
    Outputs.chunk03146)) (.one 3151 Outputs.chunk03151)) (.fork 3152 (.one 3152 Outputs.chunk03152) (.one 3153
    Outputs.chunk03153))) (.fork 3155 (.fork 3154 (.one 3154 Outputs.chunk03154) (.one 3155 Outputs.chunk03155))
    (.fork 3156 (.one 3156 Outputs.chunk03156) (.one 3157 Outputs.chunk03157))))) (.fork 3543 (.fork 3199 (.fork 3193
    (.fork 3159 (.fork 3158 (.one 3158 Outputs.chunk03158) (.one 3159 Outputs.chunk03159)) (.one 3193
    Outputs.chunk03193)) (.fork 3194 (.one 3194 Outputs.chunk03194) (.one 3199 Outputs.chunk03199))) (.fork 3541
    (.fork 3200 (.one 3200 Outputs.chunk03200) (.one 3541 Outputs.chunk03541)) (.fork 3542 (.one 3542
    Outputs.chunk03542) (.one 3543 Outputs.chunk03543)))) (.fork 3549 (.fork 3547 (.fork 3546 (.fork 3544 (.one 3544
    Outputs.chunk03544) (.one 3546 Outputs.chunk03546)) (.one 3547 Outputs.chunk03547)) (.fork 3548 (.one 3548
    Outputs.chunk03548) (.one 3549 Outputs.chunk03549))) (.fork 3551 (.fork 3550 (.one 3550 Outputs.chunk03550)
    (.one 3551 Outputs.chunk03551)) (.fork 3552 (.one 3552 Outputs.chunk03552) (.one 3553 Outputs.chunk03553))))))
    (.fork 3572 (.fork 3563 (.fork 3559 (.fork 3557 (.fork 3556 (.fork 3554 (.one 3554 Outputs.chunk03554) (.one 3556
    Outputs.chunk03556)) (.one 3557 Outputs.chunk03557)) (.fork 3558 (.one 3558 Outputs.chunk03558) (.one 3559
    Outputs.chunk03559))) (.fork 3561 (.fork 3560 (.one 3560 Outputs.chunk03560) (.one 3561 Outputs.chunk03561))
    (.fork 3562 (.one 3562 Outputs.chunk03562) (.one 3563 Outputs.chunk03563)))) (.fork 3568 (.fork 3566 (.fork 3565
    (.fork 3564 (.one 3564 Outputs.chunk03564) (.one 3565 Outputs.chunk03565)) (.one 3566 Outputs.chunk03566))
    (.fork 3567 (.one 3567 Outputs.chunk03567) (.one 3568 Outputs.chunk03568))) (.fork 3570 (.fork 3569 (.one 3569
    Outputs.chunk03569) (.one 3570 Outputs.chunk03570)) (.fork 3571 (.one 3571 Outputs.chunk03571) (.one 3572
    Outputs.chunk03572))))) (.fork 3581 (.fork 3577 (.fork 3575 (.fork 3574 (.fork 3573 (.one 3573
    Outputs.chunk03573) (.one 3574 Outputs.chunk03574)) (.one 3575 Outputs.chunk03575)) (.fork 3576 (.one 3576
    Outputs.chunk03576) (.one 3577 Outputs.chunk03577))) (.fork 3579 (.fork 3578 (.one 3578 Outputs.chunk03578)
    (.one 3579 Outputs.chunk03579)) (.fork 3580 (.one 3580 Outputs.chunk03580) (.one 3581 Outputs.chunk03581))))
    (.fork 3586 (.fork 3584 (.fork 3583 (.fork 3582 (.one 3582 Outputs.chunk03582) (.one 3583 Outputs.chunk03583))
    (.one 3584 Outputs.chunk03584)) (.fork 3585 (.one 3585 Outputs.chunk03585) (.one 3586 Outputs.chunk03586)))
    (.fork 3588 (.fork 3587 (.one 3587 Outputs.chunk03587) (.one 3588 Outputs.chunk03588)) (.fork 3589 (.one 3589
    Outputs.chunk03589) (.one 3590 Outputs.chunk03590))))))) (.fork 3626 (.fork 3608 (.fork 3599 (.fork 3595
    (.fork 3593 (.fork 3592 (.fork 3591 (.one 3591 Outputs.chunk03591) (.one 3592 Outputs.chunk03592)) (.one 3593
    Outputs.chunk03593)) (.fork 3594 (.one 3594 Outputs.chunk03594) (.one 3595 Outputs.chunk03595))) (.fork 3597
    (.fork 3596 (.one 3596 Outputs.chunk03596) (.one 3597 Outputs.chunk03597)) (.fork 3598 (.one 3598
    Outputs.chunk03598) (.one 3599 Outputs.chunk03599)))) (.fork 3604 (.fork 3602 (.fork 3601 (.fork 3600 (.one 3600
    Outputs.chunk03600) (.one 3601 Outputs.chunk03601)) (.one 3602 Outputs.chunk03602)) (.fork 3603 (.one 3603
    Outputs.chunk03603) (.one 3604 Outputs.chunk03604))) (.fork 3606 (.fork 3605 (.one 3605 Outputs.chunk03605)
    (.one 3606 Outputs.chunk03606)) (.fork 3607 (.one 3607 Outputs.chunk03607) (.one 3608 Outputs.chunk03608)))))
    (.fork 3617 (.fork 3613 (.fork 3611 (.fork 3610 (.fork 3609 (.one 3609 Outputs.chunk03609) (.one 3610
    Outputs.chunk03610)) (.one 3611 Outputs.chunk03611)) (.fork 3612 (.one 3612 Outputs.chunk03612) (.one 3613
    Outputs.chunk03613))) (.fork 3615 (.fork 3614 (.one 3614 Outputs.chunk03614) (.one 3615 Outputs.chunk03615))
    (.fork 3616 (.one 3616 Outputs.chunk03616) (.one 3617 Outputs.chunk03617)))) (.fork 3622 (.fork 3620 (.fork 3619
    (.fork 3618 (.one 3618 Outputs.chunk03618) (.one 3619 Outputs.chunk03619)) (.one 3620 Outputs.chunk03620))
    (.fork 3621 (.one 3621 Outputs.chunk03621) (.one 3622 Outputs.chunk03622))) (.fork 3624 (.fork 3623 (.one 3623
    Outputs.chunk03623) (.one 3624 Outputs.chunk03624)) (.fork 3625 (.one 3625 Outputs.chunk03625) (.one 3626
    Outputs.chunk03626)))))) (.fork 3644 (.fork 3635 (.fork 3631 (.fork 3629 (.fork 3628 (.fork 3627 (.one 3627
    Outputs.chunk03627) (.one 3628 Outputs.chunk03628)) (.one 3629 Outputs.chunk03629)) (.fork 3630 (.one 3630
    Outputs.chunk03630) (.one 3631 Outputs.chunk03631))) (.fork 3633 (.fork 3632 (.one 3632 Outputs.chunk03632)
    (.one 3633 Outputs.chunk03633)) (.fork 3634 (.one 3634 Outputs.chunk03634) (.one 3635 Outputs.chunk03635))))
    (.fork 3640 (.fork 3638 (.fork 3637 (.fork 3636 (.one 3636 Outputs.chunk03636) (.one 3637 Outputs.chunk03637))
    (.one 3638 Outputs.chunk03638)) (.fork 3639 (.one 3639 Outputs.chunk03639) (.one 3640 Outputs.chunk03640)))
    (.fork 3642 (.fork 3641 (.one 3641 Outputs.chunk03641) (.one 3642 Outputs.chunk03642)) (.fork 3643 (.one 3643
    Outputs.chunk03643) (.one 3644 Outputs.chunk03644))))) (.fork 3653 (.fork 3649 (.fork 3647 (.fork 3646
    (.fork 3645 (.one 3645 Outputs.chunk03645) (.one 3646 Outputs.chunk03646)) (.one 3647 Outputs.chunk03647))
    (.fork 3648 (.one 3648 Outputs.chunk03648) (.one 3649 Outputs.chunk03649))) (.fork 3651 (.fork 3650 (.one 3650
    Outputs.chunk03650) (.one 3651 Outputs.chunk03651)) (.fork 3652 (.one 3652 Outputs.chunk03652) (.one 3653
    Outputs.chunk03653)))) (.fork 3657 (.fork 3655 (.fork 3654 (.one 3654 Outputs.chunk03654) (.one 3655
    Outputs.chunk03655)) (.fork 3656 (.one 3656 Outputs.chunk03656) (.one 3657 Outputs.chunk03657))) (.fork 3659
    (.fork 3658 (.one 3658 Outputs.chunk03658) (.one 3659 Outputs.chunk03659)) (.fork 3660 (.one 3660
    Outputs.chunk03660) (.one 3661 Outputs.chunk03661))))))))
  cstart := ChunkTree.get (.fork 37 (.fork 36 (.one 36 CopyStarts.chunk00036) (.one 37 CopyStarts.chunk00037))
    (.fork 38 (.one 38 CopyStarts.chunk00038) (.one 39 CopyStarts.chunk00039)))
  copy := ChunkTree.get (.fork 334 (.fork 277 (.fork 265 (.fork 251 (.fork 250 (.one 250 Copies.chunk00250) (.one 251
    Copies.chunk00251)) (.fork 262 (.one 262 Copies.chunk00262) (.one 265 Copies.chunk00265))) (.fork 267 (.fork 266
    (.one 266 Copies.chunk00266) (.one 267 Copies.chunk00267)) (.fork 274 (.one 274 Copies.chunk00274) (.one 277
    Copies.chunk00277)))) (.fork 330 (.fork 328 (.fork 327 (.one 327 Copies.chunk00327) (.one 328 Copies.chunk00328))
    (.fork 329 (.one 329 Copies.chunk00329) (.one 330 Copies.chunk00330))) (.fork 332 (.fork 331 (.one 331
    Copies.chunk00331) (.one 332 Copies.chunk00332)) (.fork 333 (.one 333 Copies.chunk00333) (.one 334
    Copies.chunk00334))))) (.fork 342 (.fork 338 (.fork 336 (.fork 335 (.one 335 Copies.chunk00335) (.one 336
    Copies.chunk00336)) (.fork 337 (.one 337 Copies.chunk00337) (.one 338 Copies.chunk00338))) (.fork 340 (.fork 339
    (.one 339 Copies.chunk00339) (.one 340 Copies.chunk00340)) (.fork 341 (.one 341 Copies.chunk00341) (.one 342
    Copies.chunk00342)))) (.fork 346 (.fork 344 (.fork 343 (.one 343 Copies.chunk00343) (.one 344 Copies.chunk00344))
    (.fork 345 (.one 345 Copies.chunk00345) (.one 346 Copies.chunk00346))) (.fork 348 (.fork 347 (.one 347
    Copies.chunk00347) (.one 348 Copies.chunk00348)) (.fork 349 (.one 349 Copies.chunk00349) (.one 350
    Copies.chunk00350))))))
  label := ChunkTree.get (.fork 3 (.fork 0 (.one 0 Labels.chunk00000) (.one 3 Labels.chunk00003)) (.one 75
    Labels.chunk00075))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 79872 to 79879. -/
theorem rows000 : run test 79872 8 = true := by decide +kernel
/-- Rows 79880 to 79887. -/
theorem rows001 : run test 79880 8 = true := by decide +kernel
/-- Rows 79888 to 79895. -/
theorem rows002 : run test 79888 8 = true := by decide +kernel
/-- Rows 79896 to 79903. -/
theorem rows003 : run test 79896 8 = true := by decide +kernel
/-- Rows 79904 to 79911. -/
theorem rows004 : run test 79904 8 = true := by decide +kernel
/-- Rows 79912 to 79919. -/
theorem rows005 : run test 79912 8 = true := by decide +kernel
/-- Rows 79920 to 79927. -/
theorem rows006 : run test 79920 8 = true := by decide +kernel
/-- Rows 79928 to 79935. -/
theorem rows007 : run test 79928 8 = true := by decide +kernel
/-- Rows 79936 to 79943. -/
theorem rows008 : run test 79936 8 = true := by decide +kernel
/-- Rows 79944 to 79951. -/
theorem rows009 : run test 79944 8 = true := by decide +kernel
/-- Rows 79952 to 79959. -/
theorem rows010 : run test 79952 8 = true := by decide +kernel
/-- Rows 79960 to 79967. -/
theorem rows011 : run test 79960 8 = true := by decide +kernel
/-- Rows 79968 to 79975. -/
theorem rows012 : run test 79968 8 = true := by decide +kernel
/-- Rows 79976 to 79983. -/
theorem rows013 : run test 79976 8 = true := by decide +kernel
/-- Rows 79984 to 79991. -/
theorem rows014 : run test 79984 8 = true := by decide +kernel
/-- Rows 79992 to 79999. -/
theorem rows015 : run test 79992 8 = true := by decide +kernel
/-- Rows 80000 to 80007. -/
theorem rows016 : run test 80000 8 = true := by decide +kernel
/-- Rows 80008 to 80015. -/
theorem rows017 : run test 80008 8 = true := by decide +kernel
/-- Rows 80016 to 80023. -/
theorem rows018 : run test 80016 8 = true := by decide +kernel
/-- Rows 80024 to 80031. -/
theorem rows019 : run test 80024 8 = true := by decide +kernel
/-- Rows 80032 to 80039. -/
theorem rows020 : run test 80032 8 = true := by decide +kernel
/-- Rows 80040 to 80047. -/
theorem rows021 : run test 80040 8 = true := by decide +kernel
/-- Rows 80048 to 80055. -/
theorem rows022 : run test 80048 8 = true := by decide +kernel
/-- Rows 80056 to 80063. -/
theorem rows023 : run test 80056 8 = true := by decide +kernel
/-- Rows 80064 to 80071. -/
theorem rows024 : run test 80064 8 = true := by decide +kernel
/-- Rows 80072 to 80079. -/
theorem rows025 : run test 80072 8 = true := by decide +kernel
/-- Rows 80080 to 80087. -/
theorem rows026 : run test 80080 8 = true := by decide +kernel
/-- Rows 80088 to 80095. -/
theorem rows027 : run test 80088 8 = true := by decide +kernel
/-- Rows 80096 to 80103. -/
theorem rows028 : run test 80096 8 = true := by decide +kernel
/-- Rows 80104 to 80111. -/
theorem rows029 : run test 80104 8 = true := by decide +kernel
/-- Rows 80112 to 80119. -/
theorem rows030 : run test 80112 8 = true := by decide +kernel
/-- Rows 80120 to 80127. -/
theorem rows031 : run test 80120 8 = true := by decide +kernel
/-- Rows 80128 to 80135. -/
theorem rows032 : run test 80128 8 = true := by decide +kernel
/-- Rows 80136 to 80143. -/
theorem rows033 : run test 80136 8 = true := by decide +kernel
/-- Rows 80144 to 80151. -/
theorem rows034 : run test 80144 8 = true := by decide +kernel
/-- Rows 80152 to 80159. -/
theorem rows035 : run test 80152 8 = true := by decide +kernel
/-- Rows 80160 to 80167. -/
theorem rows036 : run test 80160 8 = true := by decide +kernel
/-- Rows 80168 to 80175. -/
theorem rows037 : run test 80168 8 = true := by decide +kernel
/-- Rows 80176 to 80183. -/
theorem rows038 : run test 80176 8 = true := by decide +kernel
/-- Rows 80184 to 80191. -/
theorem rows039 : run test 80184 8 = true := by decide +kernel
/-- Rows 80192 to 80199. -/
theorem rows040 : run test 80192 8 = true := by decide +kernel
/-- Rows 80200 to 80207. -/
theorem rows041 : run test 80200 8 = true := by decide +kernel
/-- Rows 80208 to 80215. -/
theorem rows042 : run test 80208 8 = true := by decide +kernel
/-- Rows 80216 to 80223. -/
theorem rows043 : run test 80216 8 = true := by decide +kernel
/-- Rows 80224 to 80231. -/
theorem rows044 : run test 80224 8 = true := by decide +kernel
/-- Rows 80232 to 80239. -/
theorem rows045 : run test 80232 8 = true := by decide +kernel
/-- Rows 80240 to 80247. -/
theorem rows046 : run test 80240 8 = true := by decide +kernel
/-- Rows 80248 to 80255. -/
theorem rows047 : run test 80248 8 = true := by decide +kernel
/-- Rows 80256 to 80263. -/
theorem rows048 : run test 80256 8 = true := by decide +kernel
/-- Rows 80264 to 80271. -/
theorem rows049 : run test 80264 8 = true := by decide +kernel
/-- Rows 80272 to 80279. -/
theorem rows050 : run test 80272 8 = true := by decide +kernel
/-- Rows 80280 to 80287. -/
theorem rows051 : run test 80280 8 = true := by decide +kernel
/-- Rows 80288 to 80295. -/
theorem rows052 : run test 80288 8 = true := by decide +kernel
/-- Rows 80296 to 80303. -/
theorem rows053 : run test 80296 8 = true := by decide +kernel
/-- Rows 80304 to 80311. -/
theorem rows054 : run test 80304 8 = true := by decide +kernel
/-- Rows 80312 to 80319. -/
theorem rows055 : run test 80312 8 = true := by decide +kernel
/-- Rows 80320 to 80327. -/
theorem rows056 : run test 80320 8 = true := by decide +kernel
/-- Rows 80328 to 80335. -/
theorem rows057 : run test 80328 8 = true := by decide +kernel
/-- Rows 80336 to 80343. -/
theorem rows058 : run test 80336 8 = true := by decide +kernel
/-- Rows 80344 to 80351. -/
theorem rows059 : run test 80344 8 = true := by decide +kernel
/-- Rows 80352 to 80359. -/
theorem rows060 : run test 80352 8 = true := by decide +kernel
/-- Rows 80360 to 80367. -/
theorem rows061 : run test 80360 8 = true := by decide +kernel
/-- Rows 80368 to 80375. -/
theorem rows062 : run test 80368 8 = true := by decide +kernel
/-- Rows 80376 to 80383. -/
theorem rows063 : run test 80376 8 = true := by decide +kernel
/-- Rows 80384 to 80391. -/
theorem rows064 : run test 80384 8 = true := by decide +kernel
/-- Rows 80392 to 80399. -/
theorem rows065 : run test 80392 8 = true := by decide +kernel
/-- Rows 80400 to 80407. -/
theorem rows066 : run test 80400 8 = true := by decide +kernel
/-- Rows 80408 to 80415. -/
theorem rows067 : run test 80408 8 = true := by decide +kernel
/-- Rows 80416 to 80423. -/
theorem rows068 : run test 80416 8 = true := by decide +kernel
/-- Rows 80424 to 80431. -/
theorem rows069 : run test 80424 8 = true := by decide +kernel
/-- Rows 80432 to 80439. -/
theorem rows070 : run test 80432 8 = true := by decide +kernel
/-- Rows 80440 to 80447. -/
theorem rows071 : run test 80440 8 = true := by decide +kernel
/-- Rows 80448 to 80455. -/
theorem rows072 : run test 80448 8 = true := by decide +kernel
/-- Rows 80456 to 80463. -/
theorem rows073 : run test 80456 8 = true := by decide +kernel
/-- Rows 80464 to 80471. -/
theorem rows074 : run test 80464 8 = true := by decide +kernel
/-- Rows 80472 to 80479. -/
theorem rows075 : run test 80472 8 = true := by decide +kernel
/-- Rows 80480 to 80487. -/
theorem rows076 : run test 80480 8 = true := by decide +kernel
/-- Rows 80488 to 80495. -/
theorem rows077 : run test 80488 8 = true := by decide +kernel
/-- Rows 80496 to 80503. -/
theorem rows078 : run test 80496 8 = true := by decide +kernel
/-- Rows 80504 to 80511. -/
theorem rows079 : run test 80504 8 = true := by decide +kernel
/-- Rows 80512 to 80519. -/
theorem rows080 : run test 80512 8 = true := by decide +kernel
/-- Rows 80520 to 80527. -/
theorem rows081 : run test 80520 8 = true := by decide +kernel
/-- Rows 80528 to 80535. -/
theorem rows082 : run test 80528 8 = true := by decide +kernel
/-- Rows 80536 to 80543. -/
theorem rows083 : run test 80536 8 = true := by decide +kernel
/-- Rows 80544 to 80551. -/
theorem rows084 : run test 80544 8 = true := by decide +kernel
/-- Rows 80552 to 80559. -/
theorem rows085 : run test 80552 8 = true := by decide +kernel
/-- Rows 80560 to 80567. -/
theorem rows086 : run test 80560 8 = true := by decide +kernel
/-- Rows 80568 to 80575. -/
theorem rows087 : run test 80568 8 = true := by decide +kernel
/-- Rows 80576 to 80583. -/
theorem rows088 : run test 80576 8 = true := by decide +kernel
/-- Rows 80584 to 80591. -/
theorem rows089 : run test 80584 8 = true := by decide +kernel
/-- Rows 80592 to 80599. -/
theorem rows090 : run test 80592 8 = true := by decide +kernel
/-- Rows 80600 to 80607. -/
theorem rows091 : run test 80600 8 = true := by decide +kernel
/-- Rows 80608 to 80615. -/
theorem rows092 : run test 80608 8 = true := by decide +kernel
/-- Rows 80616 to 80623. -/
theorem rows093 : run test 80616 8 = true := by decide +kernel
/-- Rows 80624 to 80631. -/
theorem rows094 : run test 80624 8 = true := by decide +kernel
/-- Rows 80632 to 80639. -/
theorem rows095 : run test 80632 8 = true := by decide +kernel
/-- Rows 80640 to 80647. -/
theorem rows096 : run test 80640 8 = true := by decide +kernel
/-- Rows 80648 to 80655. -/
theorem rows097 : run test 80648 8 = true := by decide +kernel
/-- Rows 80656 to 80663. -/
theorem rows098 : run test 80656 8 = true := by decide +kernel
/-- Rows 80664 to 80671. -/
theorem rows099 : run test 80664 8 = true := by decide +kernel
/-- Rows 80672 to 80679. -/
theorem rows100 : run test 80672 8 = true := by decide +kernel
/-- Rows 80680 to 80687. -/
theorem rows101 : run test 80680 8 = true := by decide +kernel
/-- Rows 80688 to 80695. -/
theorem rows102 : run test 80688 8 = true := by decide +kernel
/-- Rows 80696 to 80703. -/
theorem rows103 : run test 80696 8 = true := by decide +kernel
/-- Rows 80704 to 80711. -/
theorem rows104 : run test 80704 8 = true := by decide +kernel
/-- Rows 80712 to 80719. -/
theorem rows105 : run test 80712 8 = true := by decide +kernel
/-- Rows 80720 to 80727. -/
theorem rows106 : run test 80720 8 = true := by decide +kernel
/-- Rows 80728 to 80735. -/
theorem rows107 : run test 80728 8 = true := by decide +kernel
/-- Rows 80736 to 80743. -/
theorem rows108 : run test 80736 8 = true := by decide +kernel
/-- Rows 80744 to 80751. -/
theorem rows109 : run test 80744 8 = true := by decide +kernel
/-- Rows 80752 to 80759. -/
theorem rows110 : run test 80752 8 = true := by decide +kernel
/-- Rows 80760 to 80767. -/
theorem rows111 : run test 80760 8 = true := by decide +kernel
/-- Rows 80768 to 80775. -/
theorem rows112 : run test 80768 8 = true := by decide +kernel
/-- Rows 80776 to 80783. -/
theorem rows113 : run test 80776 8 = true := by decide +kernel
/-- Rows 80784 to 80791. -/
theorem rows114 : run test 80784 8 = true := by decide +kernel
/-- Rows 80792 to 80799. -/
theorem rows115 : run test 80792 8 = true := by decide +kernel
/-- Rows 80800 to 80807. -/
theorem rows116 : run test 80800 8 = true := by decide +kernel
/-- Rows 80808 to 80815. -/
theorem rows117 : run test 80808 8 = true := by decide +kernel
/-- Rows 80816 to 80823. -/
theorem rows118 : run test 80816 8 = true := by decide +kernel
/-- Rows 80824 to 80831. -/
theorem rows119 : run test 80824 8 = true := by decide +kernel
/-- Rows 80832 to 80839. -/
theorem rows120 : run test 80832 8 = true := by decide +kernel
/-- Rows 80840 to 80847. -/
theorem rows121 : run test 80840 8 = true := by decide +kernel
/-- Rows 80848 to 80855. -/
theorem rows122 : run test 80848 8 = true := by decide +kernel
/-- Rows 80856 to 80863. -/
theorem rows123 : run test 80856 8 = true := by decide +kernel
/-- Rows 80864 to 80871. -/
theorem rows124 : run test 80864 8 = true := by decide +kernel
/-- Rows 80872 to 80879. -/
theorem rows125 : run test 80872 8 = true := by decide +kernel
/-- Rows 80880 to 80887. -/
theorem rows126 : run test 80880 8 = true := by decide +kernel
/-- Rows 80888 to 80895. -/
theorem rows127 : run test 80888 8 = true := by decide +kernel

/-- Rows 79872 to 79999 pass. -/
theorem upto0016 : Upto test 79872 128 :=
  Upto.nil (p := test) (a := 79872) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 79872 to 80127 pass. -/
theorem upto0032 : Upto test 79872 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 79872 to 80255 pass. -/
theorem upto0048 : Upto test 79872 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 79872 to 80383 pass. -/
theorem upto0064 : Upto test 79872 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 79872 to 80511 pass. -/
theorem upto0080 : Upto test 79872 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 79872 to 80639 pass. -/
theorem upto0096 : Upto test 79872 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 79872 to 80767 pass. -/
theorem upto0112 : Upto test 79872 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 79872 to 80895 pass. -/
theorem rows : Upto test 79872 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part078
