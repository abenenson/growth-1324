import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part041
import Growth1324.Upper.Data.Rows.Outputs.Part042
import Growth1324.Upper.Data.Rows.Outputs.Part046
import Growth1324.Upper.Data.Rows.Outputs.Part047
import Growth1324.Upper.Data.Rows.Outputs.Part048

/-! Rows 80896 to 81919 of the row test, window 79 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part079` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part079
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[296,297,298,299,300,301,315,316,317,318,319],[79],[37,39,40],[3204,
    3205,3209,3210,3211,3212,3213,3214,3215,3216,3217,3250,3251,3256,3257,3258,3259,3260,3261,3262,3263,3264,3267,
    3268,3269,3270,3271,3272,3273,3274,3275,3279,3280,3281,3282,3283,3284,3285,3286,3287,3288,3289,3290,3291,3292,
    3293,3294,3295,3296,3297,3298,3299,3300,3301,3302,3303,3304,3305,3306,3307,3308,3309,3310,3311,3312,3313,3314,
    3315,3316,3317,3318,3319,3320,3321,3322,3323,3324,3325,3326,3327,3659,3660,3661,3662,3663,3664,3665,3666,3667,
    3668,3669,3670,3671,3672,3673,3674,3675,3676,3677,3678,3679,3680,3681,3682,3683,3684,3685,3686,3687,3688,3689,
    3690,3691,3692,3693,3694,3695,3696,3697,3698,3699,3700,3701,3702,3703,3704,3705,3706,3707,3708,3709,3710,3711,
    3712,3713,3714,3715,3716,3717,3718,3719,3720,3721,3722,3723,3724,3725,3726,3727,3728,3729,3730,3731,3732,3733,
    3734,3735,3736,3737,3738,3739,3740,3741,3742,3743,3744,3745,3746,3747,3748,3749,3750,3751,3752,3753,3754,3755,
    3756,3757,3758,3759,3760,3761,3762,3763,3764,3765,3766,3767,3768,3769,3770,3771],[37,39,40],[280,284,285,295,296,
    297,300,301,302,304,305,306,350,351,352,353,354,355,356,357,358,359,361,362,363,364],[4],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 301 (.fork 298 (.fork 297 (.fork 296 (.one 296 Edges.chunk00296) (.one 297
    Edges.chunk00297)) (.one 298 Edges.chunk00298)) (.fork 300 (.fork 299 (.one 299 Edges.chunk00299) (.one 300
    Edges.chunk00300)) (.one 301 Edges.chunk00301))) (.fork 317 (.fork 316 (.fork 315 (.one 315 Edges.chunk00315)
    (.one 316 Edges.chunk00316)) (.one 317 Edges.chunk00317)) (.fork 318 (.one 318 Edges.chunk00318) (.one 319
    Edges.chunk00319))))
  gauge := ChunkTree.get (.one 79 Gauges.chunk00079)
  start := ChunkTree.get (.fork 39 (.fork 37 (.one 37 OutputStarts.chunk00037) (.one 39 OutputStarts.chunk00039))
    (.one 40 OutputStarts.chunk00040))
  out := ChunkTree.get (.fork 3675 (.fork 3296 (.fork 3269 (.fork 3251 (.fork 3213 (.fork 3210 (.fork 3205
    (.fork 3204 (.one 3204 Outputs.chunk03204) (.one 3205 Outputs.chunk03205)) (.fork 3209 (.one 3209
    Outputs.chunk03209) (.one 3210 Outputs.chunk03210))) (.fork 3212 (.fork 3211 (.one 3211 Outputs.chunk03211)
    (.one 3212 Outputs.chunk03212)) (.one 3213 Outputs.chunk03213))) (.fork 3216 (.fork 3215 (.fork 3214 (.one 3214
    Outputs.chunk03214) (.one 3215 Outputs.chunk03215)) (.one 3216 Outputs.chunk03216)) (.fork 3250 (.fork 3217
    (.one 3217 Outputs.chunk03217) (.one 3250 Outputs.chunk03250)) (.one 3251 Outputs.chunk03251)))) (.fork 3261
    (.fork 3258 (.fork 3257 (.fork 3256 (.one 3256 Outputs.chunk03256) (.one 3257 Outputs.chunk03257)) (.one 3258
    Outputs.chunk03258)) (.fork 3260 (.fork 3259 (.one 3259 Outputs.chunk03259) (.one 3260 Outputs.chunk03260))
    (.one 3261 Outputs.chunk03261))) (.fork 3264 (.fork 3263 (.fork 3262 (.one 3262 Outputs.chunk03262) (.one 3263
    Outputs.chunk03263)) (.one 3264 Outputs.chunk03264)) (.fork 3268 (.fork 3267 (.one 3267 Outputs.chunk03267)
    (.one 3268 Outputs.chunk03268)) (.one 3269 Outputs.chunk03269))))) (.fork 3284 (.fork 3275 (.fork 3272
    (.fork 3271 (.fork 3270 (.one 3270 Outputs.chunk03270) (.one 3271 Outputs.chunk03271)) (.one 3272
    Outputs.chunk03272)) (.fork 3274 (.fork 3273 (.one 3273 Outputs.chunk03273) (.one 3274 Outputs.chunk03274))
    (.one 3275 Outputs.chunk03275))) (.fork 3281 (.fork 3280 (.fork 3279 (.one 3279 Outputs.chunk03279) (.one 3280
    Outputs.chunk03280)) (.one 3281 Outputs.chunk03281)) (.fork 3283 (.fork 3282 (.one 3282 Outputs.chunk03282)
    (.one 3283 Outputs.chunk03283)) (.one 3284 Outputs.chunk03284)))) (.fork 3290 (.fork 3287 (.fork 3286 (.fork 3285
    (.one 3285 Outputs.chunk03285) (.one 3286 Outputs.chunk03286)) (.one 3287 Outputs.chunk03287)) (.fork 3289
    (.fork 3288 (.one 3288 Outputs.chunk03288) (.one 3289 Outputs.chunk03289)) (.one 3290 Outputs.chunk03290)))
    (.fork 3293 (.fork 3292 (.fork 3291 (.one 3291 Outputs.chunk03291) (.one 3292 Outputs.chunk03292)) (.one 3293
    Outputs.chunk03293)) (.fork 3295 (.fork 3294 (.one 3294 Outputs.chunk03294) (.one 3295 Outputs.chunk03295))
    (.one 3296 Outputs.chunk03296)))))) (.fork 3320 (.fork 3308 (.fork 3302 (.fork 3299 (.fork 3298 (.fork 3297
    (.one 3297 Outputs.chunk03297) (.one 3298 Outputs.chunk03298)) (.one 3299 Outputs.chunk03299)) (.fork 3301
    (.fork 3300 (.one 3300 Outputs.chunk03300) (.one 3301 Outputs.chunk03301)) (.one 3302 Outputs.chunk03302)))
    (.fork 3305 (.fork 3304 (.fork 3303 (.one 3303 Outputs.chunk03303) (.one 3304 Outputs.chunk03304)) (.one 3305
    Outputs.chunk03305)) (.fork 3307 (.fork 3306 (.one 3306 Outputs.chunk03306) (.one 3307 Outputs.chunk03307))
    (.one 3308 Outputs.chunk03308)))) (.fork 3314 (.fork 3311 (.fork 3310 (.fork 3309 (.one 3309 Outputs.chunk03309)
    (.one 3310 Outputs.chunk03310)) (.one 3311 Outputs.chunk03311)) (.fork 3313 (.fork 3312 (.one 3312
    Outputs.chunk03312) (.one 3313 Outputs.chunk03313)) (.one 3314 Outputs.chunk03314))) (.fork 3317 (.fork 3316
    (.fork 3315 (.one 3315 Outputs.chunk03315) (.one 3316 Outputs.chunk03316)) (.one 3317 Outputs.chunk03317))
    (.fork 3319 (.fork 3318 (.one 3318 Outputs.chunk03318) (.one 3319 Outputs.chunk03319)) (.one 3320
    Outputs.chunk03320))))) (.fork 3663 (.fork 3326 (.fork 3323 (.fork 3322 (.fork 3321 (.one 3321
    Outputs.chunk03321) (.one 3322 Outputs.chunk03322)) (.one 3323 Outputs.chunk03323)) (.fork 3325 (.fork 3324
    (.one 3324 Outputs.chunk03324) (.one 3325 Outputs.chunk03325)) (.one 3326 Outputs.chunk03326))) (.fork 3660
    (.fork 3659 (.fork 3327 (.one 3327 Outputs.chunk03327) (.one 3659 Outputs.chunk03659)) (.one 3660
    Outputs.chunk03660)) (.fork 3662 (.fork 3661 (.one 3661 Outputs.chunk03661) (.one 3662 Outputs.chunk03662))
    (.one 3663 Outputs.chunk03663)))) (.fork 3669 (.fork 3666 (.fork 3665 (.fork 3664 (.one 3664 Outputs.chunk03664)
    (.one 3665 Outputs.chunk03665)) (.one 3666 Outputs.chunk03666)) (.fork 3668 (.fork 3667 (.one 3667
    Outputs.chunk03667) (.one 3668 Outputs.chunk03668)) (.one 3669 Outputs.chunk03669))) (.fork 3672 (.fork 3671
    (.fork 3670 (.one 3670 Outputs.chunk03670) (.one 3671 Outputs.chunk03671)) (.one 3672 Outputs.chunk03672))
    (.fork 3674 (.fork 3673 (.one 3673 Outputs.chunk03673) (.one 3674 Outputs.chunk03674)) (.one 3675
    Outputs.chunk03675))))))) (.fork 3723 (.fork 3699 (.fork 3687 (.fork 3681 (.fork 3678 (.fork 3677 (.fork 3676
    (.one 3676 Outputs.chunk03676) (.one 3677 Outputs.chunk03677)) (.one 3678 Outputs.chunk03678)) (.fork 3680
    (.fork 3679 (.one 3679 Outputs.chunk03679) (.one 3680 Outputs.chunk03680)) (.one 3681 Outputs.chunk03681)))
    (.fork 3684 (.fork 3683 (.fork 3682 (.one 3682 Outputs.chunk03682) (.one 3683 Outputs.chunk03683)) (.one 3684
    Outputs.chunk03684)) (.fork 3686 (.fork 3685 (.one 3685 Outputs.chunk03685) (.one 3686 Outputs.chunk03686))
    (.one 3687 Outputs.chunk03687)))) (.fork 3693 (.fork 3690 (.fork 3689 (.fork 3688 (.one 3688 Outputs.chunk03688)
    (.one 3689 Outputs.chunk03689)) (.one 3690 Outputs.chunk03690)) (.fork 3692 (.fork 3691 (.one 3691
    Outputs.chunk03691) (.one 3692 Outputs.chunk03692)) (.one 3693 Outputs.chunk03693))) (.fork 3696 (.fork 3695
    (.fork 3694 (.one 3694 Outputs.chunk03694) (.one 3695 Outputs.chunk03695)) (.one 3696 Outputs.chunk03696))
    (.fork 3698 (.fork 3697 (.one 3697 Outputs.chunk03697) (.one 3698 Outputs.chunk03698)) (.one 3699
    Outputs.chunk03699))))) (.fork 3711 (.fork 3705 (.fork 3702 (.fork 3701 (.fork 3700 (.one 3700
    Outputs.chunk03700) (.one 3701 Outputs.chunk03701)) (.one 3702 Outputs.chunk03702)) (.fork 3704 (.fork 3703
    (.one 3703 Outputs.chunk03703) (.one 3704 Outputs.chunk03704)) (.one 3705 Outputs.chunk03705))) (.fork 3708
    (.fork 3707 (.fork 3706 (.one 3706 Outputs.chunk03706) (.one 3707 Outputs.chunk03707)) (.one 3708
    Outputs.chunk03708)) (.fork 3710 (.fork 3709 (.one 3709 Outputs.chunk03709) (.one 3710 Outputs.chunk03710))
    (.one 3711 Outputs.chunk03711)))) (.fork 3717 (.fork 3714 (.fork 3713 (.fork 3712 (.one 3712 Outputs.chunk03712)
    (.one 3713 Outputs.chunk03713)) (.one 3714 Outputs.chunk03714)) (.fork 3716 (.fork 3715 (.one 3715
    Outputs.chunk03715) (.one 3716 Outputs.chunk03716)) (.one 3717 Outputs.chunk03717))) (.fork 3720 (.fork 3719
    (.fork 3718 (.one 3718 Outputs.chunk03718) (.one 3719 Outputs.chunk03719)) (.one 3720 Outputs.chunk03720))
    (.fork 3722 (.fork 3721 (.one 3721 Outputs.chunk03721) (.one 3722 Outputs.chunk03722)) (.one 3723
    Outputs.chunk03723)))))) (.fork 3747 (.fork 3735 (.fork 3729 (.fork 3726 (.fork 3725 (.fork 3724 (.one 3724
    Outputs.chunk03724) (.one 3725 Outputs.chunk03725)) (.one 3726 Outputs.chunk03726)) (.fork 3728 (.fork 3727
    (.one 3727 Outputs.chunk03727) (.one 3728 Outputs.chunk03728)) (.one 3729 Outputs.chunk03729))) (.fork 3732
    (.fork 3731 (.fork 3730 (.one 3730 Outputs.chunk03730) (.one 3731 Outputs.chunk03731)) (.one 3732
    Outputs.chunk03732)) (.fork 3734 (.fork 3733 (.one 3733 Outputs.chunk03733) (.one 3734 Outputs.chunk03734))
    (.one 3735 Outputs.chunk03735)))) (.fork 3741 (.fork 3738 (.fork 3737 (.fork 3736 (.one 3736 Outputs.chunk03736)
    (.one 3737 Outputs.chunk03737)) (.one 3738 Outputs.chunk03738)) (.fork 3740 (.fork 3739 (.one 3739
    Outputs.chunk03739) (.one 3740 Outputs.chunk03740)) (.one 3741 Outputs.chunk03741))) (.fork 3744 (.fork 3743
    (.fork 3742 (.one 3742 Outputs.chunk03742) (.one 3743 Outputs.chunk03743)) (.one 3744 Outputs.chunk03744))
    (.fork 3746 (.fork 3745 (.one 3745 Outputs.chunk03745) (.one 3746 Outputs.chunk03746)) (.one 3747
    Outputs.chunk03747))))) (.fork 3759 (.fork 3753 (.fork 3750 (.fork 3749 (.fork 3748 (.one 3748
    Outputs.chunk03748) (.one 3749 Outputs.chunk03749)) (.one 3750 Outputs.chunk03750)) (.fork 3752 (.fork 3751
    (.one 3751 Outputs.chunk03751) (.one 3752 Outputs.chunk03752)) (.one 3753 Outputs.chunk03753))) (.fork 3756
    (.fork 3755 (.fork 3754 (.one 3754 Outputs.chunk03754) (.one 3755 Outputs.chunk03755)) (.one 3756
    Outputs.chunk03756)) (.fork 3758 (.fork 3757 (.one 3757 Outputs.chunk03757) (.one 3758 Outputs.chunk03758))
    (.one 3759 Outputs.chunk03759)))) (.fork 3765 (.fork 3762 (.fork 3761 (.fork 3760 (.one 3760 Outputs.chunk03760)
    (.one 3761 Outputs.chunk03761)) (.one 3762 Outputs.chunk03762)) (.fork 3764 (.fork 3763 (.one 3763
    Outputs.chunk03763) (.one 3764 Outputs.chunk03764)) (.one 3765 Outputs.chunk03765))) (.fork 3768 (.fork 3767
    (.fork 3766 (.one 3766 Outputs.chunk03766) (.one 3767 Outputs.chunk03767)) (.one 3768 Outputs.chunk03768))
    (.fork 3770 (.fork 3769 (.one 3769 Outputs.chunk03769) (.one 3770 Outputs.chunk03770)) (.one 3771
    Outputs.chunk03771))))))))
  cstart := ChunkTree.get (.fork 39 (.fork 37 (.one 37 CopyStarts.chunk00037) (.one 39 CopyStarts.chunk00039))
    (.one 40 CopyStarts.chunk00040))
  copy := ChunkTree.get (.fork 350 (.fork 300 (.fork 295 (.fork 284 (.fork 280 (.one 280 Copies.chunk00280) (.one 284
    Copies.chunk00284)) (.fork 285 (.one 285 Copies.chunk00285) (.one 295 Copies.chunk00295))) (.fork 297 (.fork 296
    (.one 296 Copies.chunk00296) (.one 297 Copies.chunk00297)) (.one 300 Copies.chunk00300))) (.fork 304 (.fork 302
    (.fork 301 (.one 301 Copies.chunk00301) (.one 302 Copies.chunk00302)) (.one 304 Copies.chunk00304)) (.fork 306
    (.fork 305 (.one 305 Copies.chunk00305) (.one 306 Copies.chunk00306)) (.one 350 Copies.chunk00350)))) (.fork 357
    (.fork 354 (.fork 352 (.fork 351 (.one 351 Copies.chunk00351) (.one 352 Copies.chunk00352)) (.fork 353 (.one 353
    Copies.chunk00353) (.one 354 Copies.chunk00354))) (.fork 356 (.fork 355 (.one 355 Copies.chunk00355) (.one 356
    Copies.chunk00356)) (.one 357 Copies.chunk00357))) (.fork 361 (.fork 359 (.fork 358 (.one 358 Copies.chunk00358)
    (.one 359 Copies.chunk00359)) (.one 361 Copies.chunk00361)) (.fork 363 (.fork 362 (.one 362 Copies.chunk00362)
    (.one 363 Copies.chunk00363)) (.one 364 Copies.chunk00364)))))
  label := ChunkTree.get (.one 4 Labels.chunk00004)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 80896 to 80903. -/
theorem rows000 : run test 80896 8 = true := by decide +kernel
/-- Rows 80904 to 80911. -/
theorem rows001 : run test 80904 8 = true := by decide +kernel
/-- Rows 80912 to 80919. -/
theorem rows002 : run test 80912 8 = true := by decide +kernel
/-- Rows 80920 to 80927. -/
theorem rows003 : run test 80920 8 = true := by decide +kernel
/-- Rows 80928 to 80935. -/
theorem rows004 : run test 80928 8 = true := by decide +kernel
/-- Rows 80936 to 80943. -/
theorem rows005 : run test 80936 8 = true := by decide +kernel
/-- Rows 80944 to 80951. -/
theorem rows006 : run test 80944 8 = true := by decide +kernel
/-- Rows 80952 to 80959. -/
theorem rows007 : run test 80952 8 = true := by decide +kernel
/-- Rows 80960 to 80967. -/
theorem rows008 : run test 80960 8 = true := by decide +kernel
/-- Rows 80968 to 80975. -/
theorem rows009 : run test 80968 8 = true := by decide +kernel
/-- Rows 80976 to 80983. -/
theorem rows010 : run test 80976 8 = true := by decide +kernel
/-- Rows 80984 to 80991. -/
theorem rows011 : run test 80984 8 = true := by decide +kernel
/-- Rows 80992 to 80999. -/
theorem rows012 : run test 80992 8 = true := by decide +kernel
/-- Rows 81000 to 81007. -/
theorem rows013 : run test 81000 8 = true := by decide +kernel
/-- Rows 81008 to 81015. -/
theorem rows014 : run test 81008 8 = true := by decide +kernel
/-- Rows 81016 to 81023. -/
theorem rows015 : run test 81016 8 = true := by decide +kernel
/-- Rows 81024 to 81031. -/
theorem rows016 : run test 81024 8 = true := by decide +kernel
/-- Rows 81032 to 81039. -/
theorem rows017 : run test 81032 8 = true := by decide +kernel
/-- Rows 81040 to 81047. -/
theorem rows018 : run test 81040 8 = true := by decide +kernel
/-- Rows 81048 to 81055. -/
theorem rows019 : run test 81048 8 = true := by decide +kernel
/-- Rows 81056 to 81063. -/
theorem rows020 : run test 81056 8 = true := by decide +kernel
/-- Rows 81064 to 81071. -/
theorem rows021 : run test 81064 8 = true := by decide +kernel
/-- Rows 81072 to 81079. -/
theorem rows022 : run test 81072 8 = true := by decide +kernel
/-- Rows 81080 to 81087. -/
theorem rows023 : run test 81080 8 = true := by decide +kernel
/-- Rows 81088 to 81095. -/
theorem rows024 : run test 81088 8 = true := by decide +kernel
/-- Rows 81096 to 81103. -/
theorem rows025 : run test 81096 8 = true := by decide +kernel
/-- Rows 81104 to 81111. -/
theorem rows026 : run test 81104 8 = true := by decide +kernel
/-- Rows 81112 to 81119. -/
theorem rows027 : run test 81112 8 = true := by decide +kernel
/-- Rows 81120 to 81127. -/
theorem rows028 : run test 81120 8 = true := by decide +kernel
/-- Rows 81128 to 81135. -/
theorem rows029 : run test 81128 8 = true := by decide +kernel
/-- Rows 81136 to 81143. -/
theorem rows030 : run test 81136 8 = true := by decide +kernel
/-- Rows 81144 to 81151. -/
theorem rows031 : run test 81144 8 = true := by decide +kernel
/-- Rows 81152 to 81159. -/
theorem rows032 : run test 81152 8 = true := by decide +kernel
/-- Rows 81160 to 81167. -/
theorem rows033 : run test 81160 8 = true := by decide +kernel
/-- Rows 81168 to 81175. -/
theorem rows034 : run test 81168 8 = true := by decide +kernel
/-- Rows 81176 to 81183. -/
theorem rows035 : run test 81176 8 = true := by decide +kernel
/-- Rows 81184 to 81191. -/
theorem rows036 : run test 81184 8 = true := by decide +kernel
/-- Rows 81192 to 81199. -/
theorem rows037 : run test 81192 8 = true := by decide +kernel
/-- Rows 81200 to 81207. -/
theorem rows038 : run test 81200 8 = true := by decide +kernel
/-- Rows 81208 to 81215. -/
theorem rows039 : run test 81208 8 = true := by decide +kernel
/-- Rows 81216 to 81223. -/
theorem rows040 : run test 81216 8 = true := by decide +kernel
/-- Rows 81224 to 81231. -/
theorem rows041 : run test 81224 8 = true := by decide +kernel
/-- Rows 81232 to 81239. -/
theorem rows042 : run test 81232 8 = true := by decide +kernel
/-- Rows 81240 to 81247. -/
theorem rows043 : run test 81240 8 = true := by decide +kernel
/-- Rows 81248 to 81255. -/
theorem rows044 : run test 81248 8 = true := by decide +kernel
/-- Rows 81256 to 81263. -/
theorem rows045 : run test 81256 8 = true := by decide +kernel
/-- Rows 81264 to 81271. -/
theorem rows046 : run test 81264 8 = true := by decide +kernel
/-- Rows 81272 to 81279. -/
theorem rows047 : run test 81272 8 = true := by decide +kernel
/-- Rows 81280 to 81287. -/
theorem rows048 : run test 81280 8 = true := by decide +kernel
/-- Rows 81288 to 81295. -/
theorem rows049 : run test 81288 8 = true := by decide +kernel
/-- Rows 81296 to 81303. -/
theorem rows050 : run test 81296 8 = true := by decide +kernel
/-- Rows 81304 to 81311. -/
theorem rows051 : run test 81304 8 = true := by decide +kernel
/-- Rows 81312 to 81319. -/
theorem rows052 : run test 81312 8 = true := by decide +kernel
/-- Rows 81320 to 81327. -/
theorem rows053 : run test 81320 8 = true := by decide +kernel
/-- Rows 81328 to 81335. -/
theorem rows054 : run test 81328 8 = true := by decide +kernel
/-- Rows 81336 to 81343. -/
theorem rows055 : run test 81336 8 = true := by decide +kernel
/-- Rows 81344 to 81351. -/
theorem rows056 : run test 81344 8 = true := by decide +kernel
/-- Rows 81352 to 81359. -/
theorem rows057 : run test 81352 8 = true := by decide +kernel
/-- Rows 81360 to 81367. -/
theorem rows058 : run test 81360 8 = true := by decide +kernel
/-- Rows 81368 to 81375. -/
theorem rows059 : run test 81368 8 = true := by decide +kernel
/-- Rows 81376 to 81383. -/
theorem rows060 : run test 81376 8 = true := by decide +kernel
/-- Rows 81384 to 81391. -/
theorem rows061 : run test 81384 8 = true := by decide +kernel
/-- Rows 81392 to 81399. -/
theorem rows062 : run test 81392 8 = true := by decide +kernel
/-- Rows 81400 to 81407. -/
theorem rows063 : run test 81400 8 = true := by decide +kernel
/-- Rows 81408 to 81415. -/
theorem rows064 : run test 81408 8 = true := by decide +kernel
/-- Rows 81416 to 81423. -/
theorem rows065 : run test 81416 8 = true := by decide +kernel
/-- Rows 81424 to 81431. -/
theorem rows066 : run test 81424 8 = true := by decide +kernel
/-- Rows 81432 to 81439. -/
theorem rows067 : run test 81432 8 = true := by decide +kernel
/-- Rows 81440 to 81447. -/
theorem rows068 : run test 81440 8 = true := by decide +kernel
/-- Rows 81448 to 81455. -/
theorem rows069 : run test 81448 8 = true := by decide +kernel
/-- Rows 81456 to 81463. -/
theorem rows070 : run test 81456 8 = true := by decide +kernel
/-- Rows 81464 to 81471. -/
theorem rows071 : run test 81464 8 = true := by decide +kernel
/-- Rows 81472 to 81479. -/
theorem rows072 : run test 81472 8 = true := by decide +kernel
/-- Rows 81480 to 81487. -/
theorem rows073 : run test 81480 8 = true := by decide +kernel
/-- Rows 81488 to 81495. -/
theorem rows074 : run test 81488 8 = true := by decide +kernel
/-- Rows 81496 to 81503. -/
theorem rows075 : run test 81496 8 = true := by decide +kernel
/-- Rows 81504 to 81511. -/
theorem rows076 : run test 81504 8 = true := by decide +kernel
/-- Rows 81512 to 81519. -/
theorem rows077 : run test 81512 8 = true := by decide +kernel
/-- Rows 81520 to 81527. -/
theorem rows078 : run test 81520 8 = true := by decide +kernel
/-- Rows 81528 to 81535. -/
theorem rows079 : run test 81528 8 = true := by decide +kernel
/-- Rows 81536 to 81543. -/
theorem rows080 : run test 81536 8 = true := by decide +kernel
/-- Rows 81544 to 81551. -/
theorem rows081 : run test 81544 8 = true := by decide +kernel
/-- Rows 81552 to 81559. -/
theorem rows082 : run test 81552 8 = true := by decide +kernel
/-- Rows 81560 to 81567. -/
theorem rows083 : run test 81560 8 = true := by decide +kernel
/-- Rows 81568 to 81575. -/
theorem rows084 : run test 81568 8 = true := by decide +kernel
/-- Rows 81576 to 81583. -/
theorem rows085 : run test 81576 8 = true := by decide +kernel
/-- Rows 81584 to 81591. -/
theorem rows086 : run test 81584 8 = true := by decide +kernel
/-- Rows 81592 to 81599. -/
theorem rows087 : run test 81592 8 = true := by decide +kernel
/-- Rows 81600 to 81607. -/
theorem rows088 : run test 81600 8 = true := by decide +kernel
/-- Rows 81608 to 81615. -/
theorem rows089 : run test 81608 8 = true := by decide +kernel
/-- Rows 81616 to 81623. -/
theorem rows090 : run test 81616 8 = true := by decide +kernel
/-- Rows 81624 to 81631. -/
theorem rows091 : run test 81624 8 = true := by decide +kernel
/-- Rows 81632 to 81639. -/
theorem rows092 : run test 81632 8 = true := by decide +kernel
/-- Rows 81640 to 81647. -/
theorem rows093 : run test 81640 8 = true := by decide +kernel
/-- Rows 81648 to 81655. -/
theorem rows094 : run test 81648 8 = true := by decide +kernel
/-- Rows 81656 to 81663. -/
theorem rows095 : run test 81656 8 = true := by decide +kernel
/-- Rows 81664 to 81671. -/
theorem rows096 : run test 81664 8 = true := by decide +kernel
/-- Rows 81672 to 81679. -/
theorem rows097 : run test 81672 8 = true := by decide +kernel
/-- Rows 81680 to 81687. -/
theorem rows098 : run test 81680 8 = true := by decide +kernel
/-- Rows 81688 to 81695. -/
theorem rows099 : run test 81688 8 = true := by decide +kernel
/-- Rows 81696 to 81703. -/
theorem rows100 : run test 81696 8 = true := by decide +kernel
/-- Rows 81704 to 81711. -/
theorem rows101 : run test 81704 8 = true := by decide +kernel
/-- Rows 81712 to 81719. -/
theorem rows102 : run test 81712 8 = true := by decide +kernel
/-- Rows 81720 to 81727. -/
theorem rows103 : run test 81720 8 = true := by decide +kernel
/-- Rows 81728 to 81735. -/
theorem rows104 : run test 81728 8 = true := by decide +kernel
/-- Rows 81736 to 81743. -/
theorem rows105 : run test 81736 8 = true := by decide +kernel
/-- Rows 81744 to 81751. -/
theorem rows106 : run test 81744 8 = true := by decide +kernel
/-- Rows 81752 to 81759. -/
theorem rows107 : run test 81752 8 = true := by decide +kernel
/-- Rows 81760 to 81767. -/
theorem rows108 : run test 81760 8 = true := by decide +kernel
/-- Rows 81768 to 81775. -/
theorem rows109 : run test 81768 8 = true := by decide +kernel
/-- Rows 81776 to 81783. -/
theorem rows110 : run test 81776 8 = true := by decide +kernel
/-- Rows 81784 to 81791. -/
theorem rows111 : run test 81784 8 = true := by decide +kernel
/-- Rows 81792 to 81799. -/
theorem rows112 : run test 81792 8 = true := by decide +kernel
/-- Rows 81800 to 81807. -/
theorem rows113 : run test 81800 8 = true := by decide +kernel
/-- Rows 81808 to 81815. -/
theorem rows114 : run test 81808 8 = true := by decide +kernel
/-- Rows 81816 to 81823. -/
theorem rows115 : run test 81816 8 = true := by decide +kernel
/-- Rows 81824 to 81831. -/
theorem rows116 : run test 81824 8 = true := by decide +kernel
/-- Rows 81832 to 81839. -/
theorem rows117 : run test 81832 8 = true := by decide +kernel
/-- Rows 81840 to 81847. -/
theorem rows118 : run test 81840 8 = true := by decide +kernel
/-- Rows 81848 to 81855. -/
theorem rows119 : run test 81848 8 = true := by decide +kernel
/-- Rows 81856 to 81863. -/
theorem rows120 : run test 81856 8 = true := by decide +kernel
/-- Rows 81864 to 81871. -/
theorem rows121 : run test 81864 8 = true := by decide +kernel
/-- Rows 81872 to 81879. -/
theorem rows122 : run test 81872 8 = true := by decide +kernel
/-- Rows 81880 to 81887. -/
theorem rows123 : run test 81880 8 = true := by decide +kernel
/-- Rows 81888 to 81895. -/
theorem rows124 : run test 81888 8 = true := by decide +kernel
/-- Rows 81896 to 81903. -/
theorem rows125 : run test 81896 8 = true := by decide +kernel
/-- Rows 81904 to 81911. -/
theorem rows126 : run test 81904 8 = true := by decide +kernel
/-- Rows 81912 to 81919. -/
theorem rows127 : run test 81912 8 = true := by decide +kernel

/-- Rows 80896 to 81023 pass. -/
theorem upto0016 : Upto test 80896 128 :=
  Upto.nil (p := test) (a := 80896) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 80896 to 81151 pass. -/
theorem upto0032 : Upto test 80896 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 80896 to 81279 pass. -/
theorem upto0048 : Upto test 80896 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 80896 to 81407 pass. -/
theorem upto0064 : Upto test 80896 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 80896 to 81535 pass. -/
theorem upto0080 : Upto test 80896 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 80896 to 81663 pass. -/
theorem upto0096 : Upto test 80896 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 80896 to 81791 pass. -/
theorem upto0112 : Upto test 80896 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 80896 to 81919 pass. -/
theorem rows : Upto test 80896 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part079
