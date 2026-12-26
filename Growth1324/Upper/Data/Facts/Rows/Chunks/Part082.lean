import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part040
import Growth1324.Upper.Data.Rows.Outputs.Part046
import Growth1324.Upper.Data.Rows.Outputs.Part050
import Growth1324.Upper.Data.Rows.Outputs.Part051

/-! Rows 83968 to 84991 of the row test, window 82 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part082` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part082
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[293,294,295,313,314,325,327,328,329,330,331],[82],[36,39,40,41],
    [3127,3133,3139,3140,3141,3151,3152,3153,3154,3155,3156,3157,3158,3159,3601,3602,3606,3607,3612,3613,3616,3617,
    3620,3621,3625,3626,3627,3628,3629,3630,3631,3632,3633,3910,3911,3912,3927,3928,3929,3930,3931,3932,3933,3934,
    3935,3936,3937,3938,3939,3940,3941,3942,3943,3944,3945,3946,3947,3948,3949,3950,3951,3952,3953,3954,3955,3956,
    3957,3958,3959,3960,3961,3962,3963,3964,3965,3966,3967,3968,3969,3970,3971,3972,3973,3974,3975,3976,3977,3978,
    3979,3980,3981,3982,3983,3984,3985,3986,3987,3988,3989,3990,3991,3992,3993,3994,3995,3996,3997,3998,3999,4000,
    4001,4002,4003,4004,4005,4006,4007,4008,4009,4010,4011,4012,4013,4014,4015,4016,4017,4018,4019,4020,4021,4022,
    4023,4024,4025,4026,4027,4028,4029,4030,4031,4032,4033,4034,4035,4036,4037,4038,4039,4040,4041,4042],[36,39,40,
    41],[250,251,254,259,260,261,262,264,265,266,267,337,340,342,344,345,376,377,378,379,380,381,382,383,385,386,387,
    388,389,390],[5],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 325 (.fork 295 (.fork 294 (.fork 293 (.one 293 Edges.chunk00293) (.one 294
    Edges.chunk00294)) (.one 295 Edges.chunk00295)) (.fork 314 (.fork 313 (.one 313 Edges.chunk00313) (.one 314
    Edges.chunk00314)) (.one 325 Edges.chunk00325))) (.fork 329 (.fork 328 (.fork 327 (.one 327 Edges.chunk00327)
    (.one 328 Edges.chunk00328)) (.one 329 Edges.chunk00329)) (.fork 330 (.one 330 Edges.chunk00330) (.one 331
    Edges.chunk00331))))
  gauge := ChunkTree.get (.one 82 Gauges.chunk00082)
  start := ChunkTree.get (.fork 39 (.fork 36 (.one 36 OutputStarts.chunk00036) (.one 39 OutputStarts.chunk00039))
    (.fork 40 (.one 40 OutputStarts.chunk00040) (.one 41 OutputStarts.chunk00041)))
  out := ChunkTree.get (.fork 3966 (.fork 3928 (.fork 3612 (.fork 3155 (.fork 3141 (.fork 3139 (.fork 3133
    (.fork 3127 (.one 3127 Outputs.chunk03127) (.one 3133 Outputs.chunk03133)) (.one 3139 Outputs.chunk03139))
    (.fork 3140 (.one 3140 Outputs.chunk03140) (.one 3141 Outputs.chunk03141))) (.fork 3153 (.fork 3152 (.fork 3151
    (.one 3151 Outputs.chunk03151) (.one 3152 Outputs.chunk03152)) (.one 3153 Outputs.chunk03153)) (.fork 3154
    (.one 3154 Outputs.chunk03154) (.one 3155 Outputs.chunk03155)))) (.fork 3601 (.fork 3158 (.fork 3157 (.fork 3156
    (.one 3156 Outputs.chunk03156) (.one 3157 Outputs.chunk03157)) (.one 3158 Outputs.chunk03158)) (.fork 3159
    (.one 3159 Outputs.chunk03159) (.one 3601 Outputs.chunk03601))) (.fork 3606 (.fork 3602 (.one 3602
    Outputs.chunk03602) (.one 3606 Outputs.chunk03606)) (.fork 3607 (.one 3607 Outputs.chunk03607) (.one 3612
    Outputs.chunk03612))))) (.fork 3629 (.fork 3621 (.fork 3617 (.fork 3616 (.fork 3613 (.one 3613
    Outputs.chunk03613) (.one 3616 Outputs.chunk03616)) (.one 3617 Outputs.chunk03617)) (.fork 3620 (.one 3620
    Outputs.chunk03620) (.one 3621 Outputs.chunk03621))) (.fork 3627 (.fork 3626 (.fork 3625 (.one 3625
    Outputs.chunk03625) (.one 3626 Outputs.chunk03626)) (.one 3627 Outputs.chunk03627)) (.fork 3628 (.one 3628
    Outputs.chunk03628) (.one 3629 Outputs.chunk03629)))) (.fork 3910 (.fork 3632 (.fork 3631 (.fork 3630 (.one 3630
    Outputs.chunk03630) (.one 3631 Outputs.chunk03631)) (.one 3632 Outputs.chunk03632)) (.fork 3633 (.one 3633
    Outputs.chunk03633) (.one 3910 Outputs.chunk03910))) (.fork 3912 (.fork 3911 (.one 3911 Outputs.chunk03911)
    (.one 3912 Outputs.chunk03912)) (.fork 3927 (.one 3927 Outputs.chunk03927) (.one 3928 Outputs.chunk03928))))))
    (.fork 3947 (.fork 3938 (.fork 3933 (.fork 3931 (.fork 3930 (.fork 3929 (.one 3929 Outputs.chunk03929) (.one 3930
    Outputs.chunk03930)) (.one 3931 Outputs.chunk03931)) (.fork 3932 (.one 3932 Outputs.chunk03932) (.one 3933
    Outputs.chunk03933))) (.fork 3936 (.fork 3935 (.fork 3934 (.one 3934 Outputs.chunk03934) (.one 3935
    Outputs.chunk03935)) (.one 3936 Outputs.chunk03936)) (.fork 3937 (.one 3937 Outputs.chunk03937) (.one 3938
    Outputs.chunk03938)))) (.fork 3943 (.fork 3941 (.fork 3940 (.fork 3939 (.one 3939 Outputs.chunk03939) (.one 3940
    Outputs.chunk03940)) (.one 3941 Outputs.chunk03941)) (.fork 3942 (.one 3942 Outputs.chunk03942) (.one 3943
    Outputs.chunk03943))) (.fork 3945 (.fork 3944 (.one 3944 Outputs.chunk03944) (.one 3945 Outputs.chunk03945))
    (.fork 3946 (.one 3946 Outputs.chunk03946) (.one 3947 Outputs.chunk03947))))) (.fork 3957 (.fork 3952 (.fork 3950
    (.fork 3949 (.fork 3948 (.one 3948 Outputs.chunk03948) (.one 3949 Outputs.chunk03949)) (.one 3950
    Outputs.chunk03950)) (.fork 3951 (.one 3951 Outputs.chunk03951) (.one 3952 Outputs.chunk03952))) (.fork 3955
    (.fork 3954 (.fork 3953 (.one 3953 Outputs.chunk03953) (.one 3954 Outputs.chunk03954)) (.one 3955
    Outputs.chunk03955)) (.fork 3956 (.one 3956 Outputs.chunk03956) (.one 3957 Outputs.chunk03957)))) (.fork 3962
    (.fork 3960 (.fork 3959 (.fork 3958 (.one 3958 Outputs.chunk03958) (.one 3959 Outputs.chunk03959)) (.one 3960
    Outputs.chunk03960)) (.fork 3961 (.one 3961 Outputs.chunk03961) (.one 3962 Outputs.chunk03962))) (.fork 3964
    (.fork 3963 (.one 3963 Outputs.chunk03963) (.one 3964 Outputs.chunk03964)) (.fork 3965 (.one 3965
    Outputs.chunk03965) (.one 3966 Outputs.chunk03966))))))) (.fork 4004 (.fork 3985 (.fork 3976 (.fork 3971
    (.fork 3969 (.fork 3968 (.fork 3967 (.one 3967 Outputs.chunk03967) (.one 3968 Outputs.chunk03968)) (.one 3969
    Outputs.chunk03969)) (.fork 3970 (.one 3970 Outputs.chunk03970) (.one 3971 Outputs.chunk03971))) (.fork 3974
    (.fork 3973 (.fork 3972 (.one 3972 Outputs.chunk03972) (.one 3973 Outputs.chunk03973)) (.one 3974
    Outputs.chunk03974)) (.fork 3975 (.one 3975 Outputs.chunk03975) (.one 3976 Outputs.chunk03976)))) (.fork 3981
    (.fork 3979 (.fork 3978 (.fork 3977 (.one 3977 Outputs.chunk03977) (.one 3978 Outputs.chunk03978)) (.one 3979
    Outputs.chunk03979)) (.fork 3980 (.one 3980 Outputs.chunk03980) (.one 3981 Outputs.chunk03981))) (.fork 3983
    (.fork 3982 (.one 3982 Outputs.chunk03982) (.one 3983 Outputs.chunk03983)) (.fork 3984 (.one 3984
    Outputs.chunk03984) (.one 3985 Outputs.chunk03985))))) (.fork 3995 (.fork 3990 (.fork 3988 (.fork 3987
    (.fork 3986 (.one 3986 Outputs.chunk03986) (.one 3987 Outputs.chunk03987)) (.one 3988 Outputs.chunk03988))
    (.fork 3989 (.one 3989 Outputs.chunk03989) (.one 3990 Outputs.chunk03990))) (.fork 3993 (.fork 3992 (.fork 3991
    (.one 3991 Outputs.chunk03991) (.one 3992 Outputs.chunk03992)) (.one 3993 Outputs.chunk03993)) (.fork 3994
    (.one 3994 Outputs.chunk03994) (.one 3995 Outputs.chunk03995)))) (.fork 4000 (.fork 3998 (.fork 3997 (.fork 3996
    (.one 3996 Outputs.chunk03996) (.one 3997 Outputs.chunk03997)) (.one 3998 Outputs.chunk03998)) (.fork 3999
    (.one 3999 Outputs.chunk03999) (.one 4000 Outputs.chunk04000))) (.fork 4002 (.fork 4001 (.one 4001
    Outputs.chunk04001) (.one 4002 Outputs.chunk04002)) (.fork 4003 (.one 4003 Outputs.chunk04003) (.one 4004
    Outputs.chunk04004)))))) (.fork 4023 (.fork 4014 (.fork 4009 (.fork 4007 (.fork 4006 (.fork 4005 (.one 4005
    Outputs.chunk04005) (.one 4006 Outputs.chunk04006)) (.one 4007 Outputs.chunk04007)) (.fork 4008 (.one 4008
    Outputs.chunk04008) (.one 4009 Outputs.chunk04009))) (.fork 4012 (.fork 4011 (.fork 4010 (.one 4010
    Outputs.chunk04010) (.one 4011 Outputs.chunk04011)) (.one 4012 Outputs.chunk04012)) (.fork 4013 (.one 4013
    Outputs.chunk04013) (.one 4014 Outputs.chunk04014)))) (.fork 4019 (.fork 4017 (.fork 4016 (.fork 4015 (.one 4015
    Outputs.chunk04015) (.one 4016 Outputs.chunk04016)) (.one 4017 Outputs.chunk04017)) (.fork 4018 (.one 4018
    Outputs.chunk04018) (.one 4019 Outputs.chunk04019))) (.fork 4021 (.fork 4020 (.one 4020 Outputs.chunk04020)
    (.one 4021 Outputs.chunk04021)) (.fork 4022 (.one 4022 Outputs.chunk04022) (.one 4023 Outputs.chunk04023)))))
    (.fork 4033 (.fork 4028 (.fork 4026 (.fork 4025 (.fork 4024 (.one 4024 Outputs.chunk04024) (.one 4025
    Outputs.chunk04025)) (.one 4026 Outputs.chunk04026)) (.fork 4027 (.one 4027 Outputs.chunk04027) (.one 4028
    Outputs.chunk04028))) (.fork 4031 (.fork 4030 (.fork 4029 (.one 4029 Outputs.chunk04029) (.one 4030
    Outputs.chunk04030)) (.one 4031 Outputs.chunk04031)) (.fork 4032 (.one 4032 Outputs.chunk04032) (.one 4033
    Outputs.chunk04033)))) (.fork 4038 (.fork 4036 (.fork 4035 (.fork 4034 (.one 4034 Outputs.chunk04034) (.one 4035
    Outputs.chunk04035)) (.one 4036 Outputs.chunk04036)) (.fork 4037 (.one 4037 Outputs.chunk04037) (.one 4038
    Outputs.chunk04038))) (.fork 4040 (.fork 4039 (.one 4039 Outputs.chunk04039) (.one 4040 Outputs.chunk04040))
    (.fork 4041 (.one 4041 Outputs.chunk04041) (.one 4042 Outputs.chunk04042))))))))
  cstart := ChunkTree.get (.fork 39 (.fork 36 (.one 36 CopyStarts.chunk00036) (.one 39 CopyStarts.chunk00039))
    (.fork 40 (.one 40 CopyStarts.chunk00040) (.one 41 CopyStarts.chunk00041)))
  copy := ChunkTree.get (.fork 344 (.fork 264 (.fork 259 (.fork 251 (.fork 250 (.one 250 Copies.chunk00250) (.one 251
    Copies.chunk00251)) (.fork 254 (.one 254 Copies.chunk00254) (.one 259 Copies.chunk00259))) (.fork 261 (.fork 260
    (.one 260 Copies.chunk00260) (.one 261 Copies.chunk00261)) (.fork 262 (.one 262 Copies.chunk00262) (.one 264
    Copies.chunk00264)))) (.fork 337 (.fork 266 (.fork 265 (.one 265 Copies.chunk00265) (.one 266 Copies.chunk00266))
    (.fork 267 (.one 267 Copies.chunk00267) (.one 337 Copies.chunk00337))) (.fork 342 (.fork 340 (.one 340
    Copies.chunk00340) (.one 342 Copies.chunk00342)) (.one 344 Copies.chunk00344)))) (.fork 382 (.fork 378 (.fork 376
    (.fork 345 (.one 345 Copies.chunk00345) (.one 376 Copies.chunk00376)) (.fork 377 (.one 377 Copies.chunk00377)
    (.one 378 Copies.chunk00378))) (.fork 380 (.fork 379 (.one 379 Copies.chunk00379) (.one 380 Copies.chunk00380))
    (.fork 381 (.one 381 Copies.chunk00381) (.one 382 Copies.chunk00382)))) (.fork 387 (.fork 385 (.fork 383
    (.one 383 Copies.chunk00383) (.one 385 Copies.chunk00385)) (.fork 386 (.one 386 Copies.chunk00386) (.one 387
    Copies.chunk00387))) (.fork 389 (.fork 388 (.one 388 Copies.chunk00388) (.one 389 Copies.chunk00389)) (.one 390
    Copies.chunk00390)))))
  label := ChunkTree.get (.one 5 Labels.chunk00005)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 83968 to 83975. -/
theorem rows000 : run test 83968 8 = true := by decide +kernel
/-- Rows 83976 to 83983. -/
theorem rows001 : run test 83976 8 = true := by decide +kernel
/-- Rows 83984 to 83991. -/
theorem rows002 : run test 83984 8 = true := by decide +kernel
/-- Rows 83992 to 83999. -/
theorem rows003 : run test 83992 8 = true := by decide +kernel
/-- Rows 84000 to 84007. -/
theorem rows004 : run test 84000 8 = true := by decide +kernel
/-- Rows 84008 to 84015. -/
theorem rows005 : run test 84008 8 = true := by decide +kernel
/-- Rows 84016 to 84023. -/
theorem rows006 : run test 84016 8 = true := by decide +kernel
/-- Rows 84024 to 84031. -/
theorem rows007 : run test 84024 8 = true := by decide +kernel
/-- Rows 84032 to 84039. -/
theorem rows008 : run test 84032 8 = true := by decide +kernel
/-- Rows 84040 to 84047. -/
theorem rows009 : run test 84040 8 = true := by decide +kernel
/-- Rows 84048 to 84055. -/
theorem rows010 : run test 84048 8 = true := by decide +kernel
/-- Rows 84056 to 84063. -/
theorem rows011 : run test 84056 8 = true := by decide +kernel
/-- Rows 84064 to 84071. -/
theorem rows012 : run test 84064 8 = true := by decide +kernel
/-- Rows 84072 to 84079. -/
theorem rows013 : run test 84072 8 = true := by decide +kernel
/-- Rows 84080 to 84087. -/
theorem rows014 : run test 84080 8 = true := by decide +kernel
/-- Rows 84088 to 84095. -/
theorem rows015 : run test 84088 8 = true := by decide +kernel
/-- Rows 84096 to 84103. -/
theorem rows016 : run test 84096 8 = true := by decide +kernel
/-- Rows 84104 to 84111. -/
theorem rows017 : run test 84104 8 = true := by decide +kernel
/-- Rows 84112 to 84119. -/
theorem rows018 : run test 84112 8 = true := by decide +kernel
/-- Rows 84120 to 84127. -/
theorem rows019 : run test 84120 8 = true := by decide +kernel
/-- Rows 84128 to 84135. -/
theorem rows020 : run test 84128 8 = true := by decide +kernel
/-- Rows 84136 to 84143. -/
theorem rows021 : run test 84136 8 = true := by decide +kernel
/-- Rows 84144 to 84151. -/
theorem rows022 : run test 84144 8 = true := by decide +kernel
/-- Rows 84152 to 84159. -/
theorem rows023 : run test 84152 8 = true := by decide +kernel
/-- Rows 84160 to 84167. -/
theorem rows024 : run test 84160 8 = true := by decide +kernel
/-- Rows 84168 to 84175. -/
theorem rows025 : run test 84168 8 = true := by decide +kernel
/-- Rows 84176 to 84183. -/
theorem rows026 : run test 84176 8 = true := by decide +kernel
/-- Rows 84184 to 84191. -/
theorem rows027 : run test 84184 8 = true := by decide +kernel
/-- Rows 84192 to 84199. -/
theorem rows028 : run test 84192 8 = true := by decide +kernel
/-- Rows 84200 to 84207. -/
theorem rows029 : run test 84200 8 = true := by decide +kernel
/-- Rows 84208 to 84215. -/
theorem rows030 : run test 84208 8 = true := by decide +kernel
/-- Rows 84216 to 84223. -/
theorem rows031 : run test 84216 8 = true := by decide +kernel
/-- Rows 84224 to 84231. -/
theorem rows032 : run test 84224 8 = true := by decide +kernel
/-- Rows 84232 to 84239. -/
theorem rows033 : run test 84232 8 = true := by decide +kernel
/-- Rows 84240 to 84247. -/
theorem rows034 : run test 84240 8 = true := by decide +kernel
/-- Rows 84248 to 84255. -/
theorem rows035 : run test 84248 8 = true := by decide +kernel
/-- Rows 84256 to 84263. -/
theorem rows036 : run test 84256 8 = true := by decide +kernel
/-- Rows 84264 to 84271. -/
theorem rows037 : run test 84264 8 = true := by decide +kernel
/-- Rows 84272 to 84279. -/
theorem rows038 : run test 84272 8 = true := by decide +kernel
/-- Rows 84280 to 84287. -/
theorem rows039 : run test 84280 8 = true := by decide +kernel
/-- Rows 84288 to 84295. -/
theorem rows040 : run test 84288 8 = true := by decide +kernel
/-- Rows 84296 to 84303. -/
theorem rows041 : run test 84296 8 = true := by decide +kernel
/-- Rows 84304 to 84311. -/
theorem rows042 : run test 84304 8 = true := by decide +kernel
/-- Rows 84312 to 84319. -/
theorem rows043 : run test 84312 8 = true := by decide +kernel
/-- Rows 84320 to 84327. -/
theorem rows044 : run test 84320 8 = true := by decide +kernel
/-- Rows 84328 to 84335. -/
theorem rows045 : run test 84328 8 = true := by decide +kernel
/-- Rows 84336 to 84343. -/
theorem rows046 : run test 84336 8 = true := by decide +kernel
/-- Rows 84344 to 84351. -/
theorem rows047 : run test 84344 8 = true := by decide +kernel
/-- Rows 84352 to 84359. -/
theorem rows048 : run test 84352 8 = true := by decide +kernel
/-- Rows 84360 to 84367. -/
theorem rows049 : run test 84360 8 = true := by decide +kernel
/-- Rows 84368 to 84375. -/
theorem rows050 : run test 84368 8 = true := by decide +kernel
/-- Rows 84376 to 84383. -/
theorem rows051 : run test 84376 8 = true := by decide +kernel
/-- Rows 84384 to 84391. -/
theorem rows052 : run test 84384 8 = true := by decide +kernel
/-- Rows 84392 to 84399. -/
theorem rows053 : run test 84392 8 = true := by decide +kernel
/-- Rows 84400 to 84407. -/
theorem rows054 : run test 84400 8 = true := by decide +kernel
/-- Rows 84408 to 84415. -/
theorem rows055 : run test 84408 8 = true := by decide +kernel
/-- Rows 84416 to 84423. -/
theorem rows056 : run test 84416 8 = true := by decide +kernel
/-- Rows 84424 to 84431. -/
theorem rows057 : run test 84424 8 = true := by decide +kernel
/-- Rows 84432 to 84439. -/
theorem rows058 : run test 84432 8 = true := by decide +kernel
/-- Rows 84440 to 84447. -/
theorem rows059 : run test 84440 8 = true := by decide +kernel
/-- Rows 84448 to 84455. -/
theorem rows060 : run test 84448 8 = true := by decide +kernel
/-- Rows 84456 to 84463. -/
theorem rows061 : run test 84456 8 = true := by decide +kernel
/-- Rows 84464 to 84471. -/
theorem rows062 : run test 84464 8 = true := by decide +kernel
/-- Rows 84472 to 84479. -/
theorem rows063 : run test 84472 8 = true := by decide +kernel
/-- Rows 84480 to 84487. -/
theorem rows064 : run test 84480 8 = true := by decide +kernel
/-- Rows 84488 to 84495. -/
theorem rows065 : run test 84488 8 = true := by decide +kernel
/-- Rows 84496 to 84503. -/
theorem rows066 : run test 84496 8 = true := by decide +kernel
/-- Rows 84504 to 84511. -/
theorem rows067 : run test 84504 8 = true := by decide +kernel
/-- Rows 84512 to 84519. -/
theorem rows068 : run test 84512 8 = true := by decide +kernel
/-- Rows 84520 to 84527. -/
theorem rows069 : run test 84520 8 = true := by decide +kernel
/-- Rows 84528 to 84535. -/
theorem rows070 : run test 84528 8 = true := by decide +kernel
/-- Rows 84536 to 84543. -/
theorem rows071 : run test 84536 8 = true := by decide +kernel
/-- Rows 84544 to 84551. -/
theorem rows072 : run test 84544 8 = true := by decide +kernel
/-- Rows 84552 to 84559. -/
theorem rows073 : run test 84552 8 = true := by decide +kernel
/-- Rows 84560 to 84567. -/
theorem rows074 : run test 84560 8 = true := by decide +kernel
/-- Rows 84568 to 84575. -/
theorem rows075 : run test 84568 8 = true := by decide +kernel
/-- Rows 84576 to 84583. -/
theorem rows076 : run test 84576 8 = true := by decide +kernel
/-- Rows 84584 to 84591. -/
theorem rows077 : run test 84584 8 = true := by decide +kernel
/-- Rows 84592 to 84599. -/
theorem rows078 : run test 84592 8 = true := by decide +kernel
/-- Rows 84600 to 84607. -/
theorem rows079 : run test 84600 8 = true := by decide +kernel
/-- Rows 84608 to 84615. -/
theorem rows080 : run test 84608 8 = true := by decide +kernel
/-- Rows 84616 to 84623. -/
theorem rows081 : run test 84616 8 = true := by decide +kernel
/-- Rows 84624 to 84631. -/
theorem rows082 : run test 84624 8 = true := by decide +kernel
/-- Rows 84632 to 84639. -/
theorem rows083 : run test 84632 8 = true := by decide +kernel
/-- Rows 84640 to 84647. -/
theorem rows084 : run test 84640 8 = true := by decide +kernel
/-- Rows 84648 to 84655. -/
theorem rows085 : run test 84648 8 = true := by decide +kernel
/-- Rows 84656 to 84663. -/
theorem rows086 : run test 84656 8 = true := by decide +kernel
/-- Rows 84664 to 84671. -/
theorem rows087 : run test 84664 8 = true := by decide +kernel
/-- Rows 84672 to 84679. -/
theorem rows088 : run test 84672 8 = true := by decide +kernel
/-- Rows 84680 to 84687. -/
theorem rows089 : run test 84680 8 = true := by decide +kernel
/-- Rows 84688 to 84695. -/
theorem rows090 : run test 84688 8 = true := by decide +kernel
/-- Rows 84696 to 84703. -/
theorem rows091 : run test 84696 8 = true := by decide +kernel
/-- Rows 84704 to 84711. -/
theorem rows092 : run test 84704 8 = true := by decide +kernel
/-- Rows 84712 to 84719. -/
theorem rows093 : run test 84712 8 = true := by decide +kernel
/-- Rows 84720 to 84727. -/
theorem rows094 : run test 84720 8 = true := by decide +kernel
/-- Rows 84728 to 84735. -/
theorem rows095 : run test 84728 8 = true := by decide +kernel
/-- Rows 84736 to 84743. -/
theorem rows096 : run test 84736 8 = true := by decide +kernel
/-- Rows 84744 to 84751. -/
theorem rows097 : run test 84744 8 = true := by decide +kernel
/-- Rows 84752 to 84759. -/
theorem rows098 : run test 84752 8 = true := by decide +kernel
/-- Rows 84760 to 84767. -/
theorem rows099 : run test 84760 8 = true := by decide +kernel
/-- Rows 84768 to 84775. -/
theorem rows100 : run test 84768 8 = true := by decide +kernel
/-- Rows 84776 to 84783. -/
theorem rows101 : run test 84776 8 = true := by decide +kernel
/-- Rows 84784 to 84791. -/
theorem rows102 : run test 84784 8 = true := by decide +kernel
/-- Rows 84792 to 84799. -/
theorem rows103 : run test 84792 8 = true := by decide +kernel
/-- Rows 84800 to 84807. -/
theorem rows104 : run test 84800 8 = true := by decide +kernel
/-- Rows 84808 to 84815. -/
theorem rows105 : run test 84808 8 = true := by decide +kernel
/-- Rows 84816 to 84823. -/
theorem rows106 : run test 84816 8 = true := by decide +kernel
/-- Rows 84824 to 84831. -/
theorem rows107 : run test 84824 8 = true := by decide +kernel
/-- Rows 84832 to 84839. -/
theorem rows108 : run test 84832 8 = true := by decide +kernel
/-- Rows 84840 to 84847. -/
theorem rows109 : run test 84840 8 = true := by decide +kernel
/-- Rows 84848 to 84855. -/
theorem rows110 : run test 84848 8 = true := by decide +kernel
/-- Rows 84856 to 84863. -/
theorem rows111 : run test 84856 8 = true := by decide +kernel
/-- Rows 84864 to 84871. -/
theorem rows112 : run test 84864 8 = true := by decide +kernel
/-- Rows 84872 to 84879. -/
theorem rows113 : run test 84872 8 = true := by decide +kernel
/-- Rows 84880 to 84887. -/
theorem rows114 : run test 84880 8 = true := by decide +kernel
/-- Rows 84888 to 84895. -/
theorem rows115 : run test 84888 8 = true := by decide +kernel
/-- Rows 84896 to 84903. -/
theorem rows116 : run test 84896 8 = true := by decide +kernel
/-- Rows 84904 to 84911. -/
theorem rows117 : run test 84904 8 = true := by decide +kernel
/-- Rows 84912 to 84919. -/
theorem rows118 : run test 84912 8 = true := by decide +kernel
/-- Rows 84920 to 84927. -/
theorem rows119 : run test 84920 8 = true := by decide +kernel
/-- Rows 84928 to 84935. -/
theorem rows120 : run test 84928 8 = true := by decide +kernel
/-- Rows 84936 to 84943. -/
theorem rows121 : run test 84936 8 = true := by decide +kernel
/-- Rows 84944 to 84951. -/
theorem rows122 : run test 84944 8 = true := by decide +kernel
/-- Rows 84952 to 84959. -/
theorem rows123 : run test 84952 8 = true := by decide +kernel
/-- Rows 84960 to 84967. -/
theorem rows124 : run test 84960 8 = true := by decide +kernel
/-- Rows 84968 to 84975. -/
theorem rows125 : run test 84968 8 = true := by decide +kernel
/-- Rows 84976 to 84983. -/
theorem rows126 : run test 84976 8 = true := by decide +kernel
/-- Rows 84984 to 84991. -/
theorem rows127 : run test 84984 8 = true := by decide +kernel

/-- Rows 83968 to 84095 pass. -/
theorem upto0016 : Upto test 83968 128 :=
  Upto.nil (p := test) (a := 83968) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 83968 to 84223 pass. -/
theorem upto0032 : Upto test 83968 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 83968 to 84351 pass. -/
theorem upto0048 : Upto test 83968 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 83968 to 84479 pass. -/
theorem upto0064 : Upto test 83968 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 83968 to 84607 pass. -/
theorem upto0080 : Upto test 83968 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 83968 to 84735 pass. -/
theorem upto0096 : Upto test 83968 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 83968 to 84863 pass. -/
theorem upto0112 : Upto test 83968 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 83968 to 84991 pass. -/
theorem rows : Upto test 83968 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part082
