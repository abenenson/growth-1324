import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part001
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part002
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part006
import Growth1324.Upper.Data.Rows.Outputs.Part025
import Growth1324.Upper.Data.Rows.Outputs.Part026
import Growth1324.Upper.Data.Rows.Outputs.Part027
import Growth1324.Upper.Data.Rows.Outputs.Part037

/-! Rows 62464 to 63487 of the row test, window 61 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part061` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part061
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[15,62,63,66,67,243,244,245,246,247],[61],[1,7,8,30,31],[483,484,485,
    486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,2010,2011,2012,2013,2014,2015,2016,2017,2018,2019,
    2020,2021,2022,2023,2024,2025,2026,2027,2028,2142,2143,2145,2146,2147,2148,2150,2151,2152,2153,2154,2155,2156,
    2159,2925,2926,2927,2928,2929,2930,2931,2932,2933,2934,2935,2936,2937,2938,2939,2940,2941],[1,7,8,30,31],[141,142,
    143,144,145,146,147,148,149,150,213,214,232,233,234],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 67 (.fork 63 (.fork 62 (.fork 15 (.one 15 Edges.chunk00015) (.one 62
    Edges.chunk00062)) (.one 63 Edges.chunk00063)) (.fork 66 (.one 66 Edges.chunk00066) (.one 67 Edges.chunk00067)))
    (.fork 245 (.fork 244 (.fork 243 (.one 243 Edges.chunk00243) (.one 244 Edges.chunk00244)) (.one 245
    Edges.chunk00245)) (.fork 246 (.one 246 Edges.chunk00246) (.one 247 Edges.chunk00247))))
  gauge := ChunkTree.get (.one 61 Gauges.chunk00061)
  start := ChunkTree.get (.fork 8 (.fork 7 (.fork 1 (.one 1 OutputStarts.chunk00001) (.one 7
    OutputStarts.chunk00007)) (.one 8 OutputStarts.chunk00008)) (.fork 30 (.one 30 OutputStarts.chunk00030) (.one 31
    OutputStarts.chunk00031)))
  out := ChunkTree.get (.fork 2025 (.fork 500 (.fork 491 (.fork 487 (.fork 485 (.fork 484 (.fork 483 (.one 483
    Outputs.chunk00483) (.one 484 Outputs.chunk00484)) (.one 485 Outputs.chunk00485)) (.fork 486 (.one 486
    Outputs.chunk00486) (.one 487 Outputs.chunk00487))) (.fork 489 (.fork 488 (.one 488 Outputs.chunk00488) (.one 489
    Outputs.chunk00489)) (.fork 490 (.one 490 Outputs.chunk00490) (.one 491 Outputs.chunk00491)))) (.fork 496
    (.fork 494 (.fork 493 (.fork 492 (.one 492 Outputs.chunk00492) (.one 493 Outputs.chunk00493)) (.one 494
    Outputs.chunk00494)) (.fork 495 (.one 495 Outputs.chunk00495) (.one 496 Outputs.chunk00496))) (.fork 498
    (.fork 497 (.one 497 Outputs.chunk00497) (.one 498 Outputs.chunk00498)) (.fork 499 (.one 499 Outputs.chunk00499)
    (.one 500 Outputs.chunk00500))))) (.fork 2017 (.fork 2013 (.fork 2011 (.fork 2010 (.fork 501 (.one 501
    Outputs.chunk00501) (.one 2010 Outputs.chunk02010)) (.one 2011 Outputs.chunk02011)) (.fork 2012 (.one 2012
    Outputs.chunk02012) (.one 2013 Outputs.chunk02013))) (.fork 2015 (.fork 2014 (.one 2014 Outputs.chunk02014)
    (.one 2015 Outputs.chunk02015)) (.fork 2016 (.one 2016 Outputs.chunk02016) (.one 2017 Outputs.chunk02017))))
    (.fork 2021 (.fork 2019 (.fork 2018 (.one 2018 Outputs.chunk02018) (.one 2019 Outputs.chunk02019)) (.fork 2020
    (.one 2020 Outputs.chunk02020) (.one 2021 Outputs.chunk02021))) (.fork 2023 (.fork 2022 (.one 2022
    Outputs.chunk02022) (.one 2023 Outputs.chunk02023)) (.fork 2024 (.one 2024 Outputs.chunk02024) (.one 2025
    Outputs.chunk02025)))))) (.fork 2159 (.fork 2148 (.fork 2143 (.fork 2028 (.fork 2027 (.fork 2026 (.one 2026
    Outputs.chunk02026) (.one 2027 Outputs.chunk02027)) (.one 2028 Outputs.chunk02028)) (.fork 2142 (.one 2142
    Outputs.chunk02142) (.one 2143 Outputs.chunk02143))) (.fork 2146 (.fork 2145 (.one 2145 Outputs.chunk02145)
    (.one 2146 Outputs.chunk02146)) (.fork 2147 (.one 2147 Outputs.chunk02147) (.one 2148 Outputs.chunk02148))))
    (.fork 2153 (.fork 2151 (.fork 2150 (.one 2150 Outputs.chunk02150) (.one 2151 Outputs.chunk02151)) (.fork 2152
    (.one 2152 Outputs.chunk02152) (.one 2153 Outputs.chunk02153))) (.fork 2155 (.fork 2154 (.one 2154
    Outputs.chunk02154) (.one 2155 Outputs.chunk02155)) (.fork 2156 (.one 2156 Outputs.chunk02156) (.one 2159
    Outputs.chunk02159))))) (.fork 2933 (.fork 2929 (.fork 2927 (.fork 2926 (.fork 2925 (.one 2925
    Outputs.chunk02925) (.one 2926 Outputs.chunk02926)) (.one 2927 Outputs.chunk02927)) (.fork 2928 (.one 2928
    Outputs.chunk02928) (.one 2929 Outputs.chunk02929))) (.fork 2931 (.fork 2930 (.one 2930 Outputs.chunk02930)
    (.one 2931 Outputs.chunk02931)) (.fork 2932 (.one 2932 Outputs.chunk02932) (.one 2933 Outputs.chunk02933))))
    (.fork 2937 (.fork 2935 (.fork 2934 (.one 2934 Outputs.chunk02934) (.one 2935 Outputs.chunk02935)) (.fork 2936
    (.one 2936 Outputs.chunk02936) (.one 2937 Outputs.chunk02937))) (.fork 2939 (.fork 2938 (.one 2938
    Outputs.chunk02938) (.one 2939 Outputs.chunk02939)) (.fork 2940 (.one 2940 Outputs.chunk02940) (.one 2941
    Outputs.chunk02941)))))))
  cstart := ChunkTree.get (.fork 8 (.fork 7 (.fork 1 (.one 1 CopyStarts.chunk00001) (.one 7 CopyStarts.chunk00007))
    (.one 8 CopyStarts.chunk00008)) (.fork 30 (.one 30 CopyStarts.chunk00030) (.one 31 CopyStarts.chunk00031)))
  copy := ChunkTree.get (.fork 148 (.fork 144 (.fork 142 (.fork 141 (.one 141 Copies.chunk00141) (.one 142
    Copies.chunk00142)) (.fork 143 (.one 143 Copies.chunk00143) (.one 144 Copies.chunk00144))) (.fork 146 (.fork 145
    (.one 145 Copies.chunk00145) (.one 146 Copies.chunk00146)) (.fork 147 (.one 147 Copies.chunk00147) (.one 148
    Copies.chunk00148)))) (.fork 214 (.fork 150 (.fork 149 (.one 149 Copies.chunk00149) (.one 150 Copies.chunk00150))
    (.fork 213 (.one 213 Copies.chunk00213) (.one 214 Copies.chunk00214))) (.fork 233 (.fork 232 (.one 232
    Copies.chunk00232) (.one 233 Copies.chunk00233)) (.one 234 Copies.chunk00234))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 62464 to 62471. -/
theorem rows000 : run test 62464 8 = true := by decide +kernel
/-- Rows 62472 to 62479. -/
theorem rows001 : run test 62472 8 = true := by decide +kernel
/-- Rows 62480 to 62487. -/
theorem rows002 : run test 62480 8 = true := by decide +kernel
/-- Rows 62488 to 62495. -/
theorem rows003 : run test 62488 8 = true := by decide +kernel
/-- Rows 62496 to 62503. -/
theorem rows004 : run test 62496 8 = true := by decide +kernel
/-- Rows 62504 to 62511. -/
theorem rows005 : run test 62504 8 = true := by decide +kernel
/-- Rows 62512 to 62519. -/
theorem rows006 : run test 62512 8 = true := by decide +kernel
/-- Rows 62520 to 62527. -/
theorem rows007 : run test 62520 8 = true := by decide +kernel
/-- Rows 62528 to 62535. -/
theorem rows008 : run test 62528 8 = true := by decide +kernel
/-- Rows 62536 to 62543. -/
theorem rows009 : run test 62536 8 = true := by decide +kernel
/-- Rows 62544 to 62551. -/
theorem rows010 : run test 62544 8 = true := by decide +kernel
/-- Rows 62552 to 62559. -/
theorem rows011 : run test 62552 8 = true := by decide +kernel
/-- Rows 62560 to 62567. -/
theorem rows012 : run test 62560 8 = true := by decide +kernel
/-- Rows 62568 to 62575. -/
theorem rows013 : run test 62568 8 = true := by decide +kernel
/-- Rows 62576 to 62583. -/
theorem rows014 : run test 62576 8 = true := by decide +kernel
/-- Rows 62584 to 62591. -/
theorem rows015 : run test 62584 8 = true := by decide +kernel
/-- Rows 62592 to 62599. -/
theorem rows016 : run test 62592 8 = true := by decide +kernel
/-- Rows 62600 to 62607. -/
theorem rows017 : run test 62600 8 = true := by decide +kernel
/-- Rows 62608 to 62615. -/
theorem rows018 : run test 62608 8 = true := by decide +kernel
/-- Rows 62616 to 62623. -/
theorem rows019 : run test 62616 8 = true := by decide +kernel
/-- Rows 62624 to 62631. -/
theorem rows020 : run test 62624 8 = true := by decide +kernel
/-- Rows 62632 to 62639. -/
theorem rows021 : run test 62632 8 = true := by decide +kernel
/-- Rows 62640 to 62647. -/
theorem rows022 : run test 62640 8 = true := by decide +kernel
/-- Rows 62648 to 62655. -/
theorem rows023 : run test 62648 8 = true := by decide +kernel
/-- Rows 62656 to 62663. -/
theorem rows024 : run test 62656 8 = true := by decide +kernel
/-- Rows 62664 to 62671. -/
theorem rows025 : run test 62664 8 = true := by decide +kernel
/-- Rows 62672 to 62679. -/
theorem rows026 : run test 62672 8 = true := by decide +kernel
/-- Rows 62680 to 62687. -/
theorem rows027 : run test 62680 8 = true := by decide +kernel
/-- Rows 62688 to 62695. -/
theorem rows028 : run test 62688 8 = true := by decide +kernel
/-- Rows 62696 to 62703. -/
theorem rows029 : run test 62696 8 = true := by decide +kernel
/-- Rows 62704 to 62711. -/
theorem rows030 : run test 62704 8 = true := by decide +kernel
/-- Rows 62712 to 62719. -/
theorem rows031 : run test 62712 8 = true := by decide +kernel
/-- Rows 62720 to 62727. -/
theorem rows032 : run test 62720 8 = true := by decide +kernel
/-- Rows 62728 to 62735. -/
theorem rows033 : run test 62728 8 = true := by decide +kernel
/-- Rows 62736 to 62743. -/
theorem rows034 : run test 62736 8 = true := by decide +kernel
/-- Rows 62744 to 62751. -/
theorem rows035 : run test 62744 8 = true := by decide +kernel
/-- Rows 62752 to 62759. -/
theorem rows036 : run test 62752 8 = true := by decide +kernel
/-- Rows 62760 to 62767. -/
theorem rows037 : run test 62760 8 = true := by decide +kernel
/-- Rows 62768 to 62775. -/
theorem rows038 : run test 62768 8 = true := by decide +kernel
/-- Rows 62776 to 62783. -/
theorem rows039 : run test 62776 8 = true := by decide +kernel
/-- Rows 62784 to 62791. -/
theorem rows040 : run test 62784 8 = true := by decide +kernel
/-- Rows 62792 to 62799. -/
theorem rows041 : run test 62792 8 = true := by decide +kernel
/-- Rows 62800 to 62807. -/
theorem rows042 : run test 62800 8 = true := by decide +kernel
/-- Rows 62808 to 62815. -/
theorem rows043 : run test 62808 8 = true := by decide +kernel
/-- Rows 62816 to 62823. -/
theorem rows044 : run test 62816 8 = true := by decide +kernel
/-- Rows 62824 to 62831. -/
theorem rows045 : run test 62824 8 = true := by decide +kernel
/-- Rows 62832 to 62839. -/
theorem rows046 : run test 62832 8 = true := by decide +kernel
/-- Rows 62840 to 62847. -/
theorem rows047 : run test 62840 8 = true := by decide +kernel
/-- Rows 62848 to 62855. -/
theorem rows048 : run test 62848 8 = true := by decide +kernel
/-- Rows 62856 to 62863. -/
theorem rows049 : run test 62856 8 = true := by decide +kernel
/-- Rows 62864 to 62871. -/
theorem rows050 : run test 62864 8 = true := by decide +kernel
/-- Rows 62872 to 62879. -/
theorem rows051 : run test 62872 8 = true := by decide +kernel
/-- Rows 62880 to 62887. -/
theorem rows052 : run test 62880 8 = true := by decide +kernel
/-- Rows 62888 to 62895. -/
theorem rows053 : run test 62888 8 = true := by decide +kernel
/-- Rows 62896 to 62903. -/
theorem rows054 : run test 62896 8 = true := by decide +kernel
/-- Rows 62904 to 62911. -/
theorem rows055 : run test 62904 8 = true := by decide +kernel
/-- Rows 62912 to 62919. -/
theorem rows056 : run test 62912 8 = true := by decide +kernel
/-- Rows 62920 to 62927. -/
theorem rows057 : run test 62920 8 = true := by decide +kernel
/-- Rows 62928 to 62935. -/
theorem rows058 : run test 62928 8 = true := by decide +kernel
/-- Rows 62936 to 62943. -/
theorem rows059 : run test 62936 8 = true := by decide +kernel
/-- Rows 62944 to 62951. -/
theorem rows060 : run test 62944 8 = true := by decide +kernel
/-- Rows 62952 to 62959. -/
theorem rows061 : run test 62952 8 = true := by decide +kernel
/-- Rows 62960 to 62967. -/
theorem rows062 : run test 62960 8 = true := by decide +kernel
/-- Rows 62968 to 62975. -/
theorem rows063 : run test 62968 8 = true := by decide +kernel
/-- Rows 62976 to 62983. -/
theorem rows064 : run test 62976 8 = true := by decide +kernel
/-- Rows 62984 to 62991. -/
theorem rows065 : run test 62984 8 = true := by decide +kernel
/-- Rows 62992 to 62999. -/
theorem rows066 : run test 62992 8 = true := by decide +kernel
/-- Rows 63000 to 63007. -/
theorem rows067 : run test 63000 8 = true := by decide +kernel
/-- Rows 63008 to 63015. -/
theorem rows068 : run test 63008 8 = true := by decide +kernel
/-- Rows 63016 to 63023. -/
theorem rows069 : run test 63016 8 = true := by decide +kernel
/-- Rows 63024 to 63031. -/
theorem rows070 : run test 63024 8 = true := by decide +kernel
/-- Rows 63032 to 63039. -/
theorem rows071 : run test 63032 8 = true := by decide +kernel
/-- Rows 63040 to 63047. -/
theorem rows072 : run test 63040 8 = true := by decide +kernel
/-- Rows 63048 to 63055. -/
theorem rows073 : run test 63048 8 = true := by decide +kernel
/-- Rows 63056 to 63063. -/
theorem rows074 : run test 63056 8 = true := by decide +kernel
/-- Rows 63064 to 63071. -/
theorem rows075 : run test 63064 8 = true := by decide +kernel
/-- Rows 63072 to 63079. -/
theorem rows076 : run test 63072 8 = true := by decide +kernel
/-- Rows 63080 to 63087. -/
theorem rows077 : run test 63080 8 = true := by decide +kernel
/-- Rows 63088 to 63095. -/
theorem rows078 : run test 63088 8 = true := by decide +kernel
/-- Rows 63096 to 63103. -/
theorem rows079 : run test 63096 8 = true := by decide +kernel
/-- Rows 63104 to 63111. -/
theorem rows080 : run test 63104 8 = true := by decide +kernel
/-- Rows 63112 to 63119. -/
theorem rows081 : run test 63112 8 = true := by decide +kernel
/-- Rows 63120 to 63127. -/
theorem rows082 : run test 63120 8 = true := by decide +kernel
/-- Rows 63128 to 63135. -/
theorem rows083 : run test 63128 8 = true := by decide +kernel
/-- Rows 63136 to 63143. -/
theorem rows084 : run test 63136 8 = true := by decide +kernel
/-- Rows 63144 to 63151. -/
theorem rows085 : run test 63144 8 = true := by decide +kernel
/-- Rows 63152 to 63159. -/
theorem rows086 : run test 63152 8 = true := by decide +kernel
/-- Rows 63160 to 63167. -/
theorem rows087 : run test 63160 8 = true := by decide +kernel
/-- Rows 63168 to 63175. -/
theorem rows088 : run test 63168 8 = true := by decide +kernel
/-- Rows 63176 to 63183. -/
theorem rows089 : run test 63176 8 = true := by decide +kernel
/-- Rows 63184 to 63191. -/
theorem rows090 : run test 63184 8 = true := by decide +kernel
/-- Rows 63192 to 63199. -/
theorem rows091 : run test 63192 8 = true := by decide +kernel
/-- Rows 63200 to 63207. -/
theorem rows092 : run test 63200 8 = true := by decide +kernel
/-- Rows 63208 to 63215. -/
theorem rows093 : run test 63208 8 = true := by decide +kernel
/-- Rows 63216 to 63223. -/
theorem rows094 : run test 63216 8 = true := by decide +kernel
/-- Rows 63224 to 63231. -/
theorem rows095 : run test 63224 8 = true := by decide +kernel
/-- Rows 63232 to 63239. -/
theorem rows096 : run test 63232 8 = true := by decide +kernel
/-- Rows 63240 to 63247. -/
theorem rows097 : run test 63240 8 = true := by decide +kernel
/-- Rows 63248 to 63255. -/
theorem rows098 : run test 63248 8 = true := by decide +kernel
/-- Rows 63256 to 63263. -/
theorem rows099 : run test 63256 8 = true := by decide +kernel
/-- Rows 63264 to 63271. -/
theorem rows100 : run test 63264 8 = true := by decide +kernel
/-- Rows 63272 to 63279. -/
theorem rows101 : run test 63272 8 = true := by decide +kernel
/-- Rows 63280 to 63287. -/
theorem rows102 : run test 63280 8 = true := by decide +kernel
/-- Rows 63288 to 63295. -/
theorem rows103 : run test 63288 8 = true := by decide +kernel
/-- Rows 63296 to 63303. -/
theorem rows104 : run test 63296 8 = true := by decide +kernel
/-- Rows 63304 to 63311. -/
theorem rows105 : run test 63304 8 = true := by decide +kernel
/-- Rows 63312 to 63319. -/
theorem rows106 : run test 63312 8 = true := by decide +kernel
/-- Rows 63320 to 63327. -/
theorem rows107 : run test 63320 8 = true := by decide +kernel
/-- Rows 63328 to 63335. -/
theorem rows108 : run test 63328 8 = true := by decide +kernel
/-- Rows 63336 to 63343. -/
theorem rows109 : run test 63336 8 = true := by decide +kernel
/-- Rows 63344 to 63351. -/
theorem rows110 : run test 63344 8 = true := by decide +kernel
/-- Rows 63352 to 63359. -/
theorem rows111 : run test 63352 8 = true := by decide +kernel
/-- Rows 63360 to 63367. -/
theorem rows112 : run test 63360 8 = true := by decide +kernel
/-- Rows 63368 to 63375. -/
theorem rows113 : run test 63368 8 = true := by decide +kernel
/-- Rows 63376 to 63383. -/
theorem rows114 : run test 63376 8 = true := by decide +kernel
/-- Rows 63384 to 63391. -/
theorem rows115 : run test 63384 8 = true := by decide +kernel
/-- Rows 63392 to 63399. -/
theorem rows116 : run test 63392 8 = true := by decide +kernel
/-- Rows 63400 to 63407. -/
theorem rows117 : run test 63400 8 = true := by decide +kernel
/-- Rows 63408 to 63415. -/
theorem rows118 : run test 63408 8 = true := by decide +kernel
/-- Rows 63416 to 63423. -/
theorem rows119 : run test 63416 8 = true := by decide +kernel
/-- Rows 63424 to 63431. -/
theorem rows120 : run test 63424 8 = true := by decide +kernel
/-- Rows 63432 to 63439. -/
theorem rows121 : run test 63432 8 = true := by decide +kernel
/-- Rows 63440 to 63447. -/
theorem rows122 : run test 63440 8 = true := by decide +kernel
/-- Rows 63448 to 63455. -/
theorem rows123 : run test 63448 8 = true := by decide +kernel
/-- Rows 63456 to 63463. -/
theorem rows124 : run test 63456 8 = true := by decide +kernel
/-- Rows 63464 to 63471. -/
theorem rows125 : run test 63464 8 = true := by decide +kernel
/-- Rows 63472 to 63479. -/
theorem rows126 : run test 63472 8 = true := by decide +kernel
/-- Rows 63480 to 63487. -/
theorem rows127 : run test 63480 8 = true := by decide +kernel

/-- Rows 62464 to 62591 pass. -/
theorem upto0016 : Upto test 62464 128 :=
  Upto.nil (p := test) (a := 62464) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 62464 to 62719 pass. -/
theorem upto0032 : Upto test 62464 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 62464 to 62847 pass. -/
theorem upto0048 : Upto test 62464 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 62464 to 62975 pass. -/
theorem upto0064 : Upto test 62464 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 62464 to 63103 pass. -/
theorem upto0080 : Upto test 62464 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 62464 to 63231 pass. -/
theorem upto0096 : Upto test 62464 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 62464 to 63359 pass. -/
theorem upto0112 : Upto test 62464 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 62464 to 63487 pass. -/
theorem rows : Upto test 62464 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part061
