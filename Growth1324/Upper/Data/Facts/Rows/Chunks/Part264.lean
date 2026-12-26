import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part144
import Growth1324.Upper.Data.Rows.Outputs.Part145
import Growth1324.Upper.Data.Rows.Outputs.Part146
import Growth1324.Upper.Data.Rows.Outputs.Part166

/-! Rows 270336 to 271359 of the row test, window 264 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part264` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part264
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[853,854,856,857,858,859,860,861,862,866,867,1055,1056,1057,1058,
    1059],[264],[106,107,108,131,132],[11253,11254,11255,11256,11257,11258,11259,11260,11261,11262,11263,11264,11265,
    11266,11267,11268,11269,11270,11271,11272,11273,11274,11275,11276,11277,11278,11279,11280,11281,11282,11283,11290,
    11291,11292,11293,11294,11295,11296,11297,11298,11299,11300,11301,11302,11303,11304,11305,11306,11307,11308,11309,
    11310,11311,11312,11313,11314,11315,11316,11317,11318,11319,11320,11321,11322,11328,11329,11330,11331,11332,11333,
    11334,11335,11336,11337,11338,11339,11340,11341,11342,11343,11350,11351,11352,11353,11354,11355,11356,11357,11363,
    11364,11365,11366,11367,11368,11369,11370,11383,11384,11385,11386,11387,11388,11389,11390,11391,11392,11393,11394,
    11395,11396,11397,11398,11399,11400,11401,11402,11403,11404,11405,11406,11407,11408,11409,11410,11411,11412,11413,
    11414,11415,11416,11417,11418,12964,12965,12966,12967,12968,12969,12970,12971,12972,12973,12974,12975,12976,12977,
    12978,12979,12980,12981,12982,12983,12984,12985,12986,12987,12988,12989,12990],[106,107,108,132],[785,786,787,788,
    789,790,791,792,793],[42],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 861 (.fork 857 (.fork 854 (.fork 853 (.one 853 Edges.chunk00853) (.one 854
    Edges.chunk00854)) (.fork 856 (.one 856 Edges.chunk00856) (.one 857 Edges.chunk00857))) (.fork 859 (.fork 858
    (.one 858 Edges.chunk00858) (.one 859 Edges.chunk00859)) (.fork 860 (.one 860 Edges.chunk00860) (.one 861
    Edges.chunk00861)))) (.fork 1055 (.fork 866 (.fork 862 (.one 862 Edges.chunk00862) (.one 866 Edges.chunk00866))
    (.fork 867 (.one 867 Edges.chunk00867) (.one 1055 Edges.chunk01055))) (.fork 1057 (.fork 1056 (.one 1056
    Edges.chunk01056) (.one 1057 Edges.chunk01057)) (.fork 1058 (.one 1058 Edges.chunk01058) (.one 1059
    Edges.chunk01059)))))
  gauge := ChunkTree.get (.one 264 Gauges.chunk00264)
  start := ChunkTree.get (.fork 108 (.fork 107 (.fork 106 (.one 106 OutputStarts.chunk00106) (.one 107
    OutputStarts.chunk00107)) (.one 108 OutputStarts.chunk00108)) (.fork 131 (.one 131 OutputStarts.chunk00131)
    (.one 132 OutputStarts.chunk00132)))
  out := ChunkTree.get (.fork 11343 (.fork 11298 (.fork 11272 (.fork 11262 (.fork 11257 (.fork 11255 (.fork 11254
    (.fork 11253 (.one 11253 Outputs.chunk11253) (.one 11254 Outputs.chunk11254)) (.one 11255 Outputs.chunk11255))
    (.fork 11256 (.one 11256 Outputs.chunk11256) (.one 11257 Outputs.chunk11257))) (.fork 11260 (.fork 11259
    (.fork 11258 (.one 11258 Outputs.chunk11258) (.one 11259 Outputs.chunk11259)) (.one 11260 Outputs.chunk11260))
    (.fork 11261 (.one 11261 Outputs.chunk11261) (.one 11262 Outputs.chunk11262)))) (.fork 11267 (.fork 11265
    (.fork 11264 (.fork 11263 (.one 11263 Outputs.chunk11263) (.one 11264 Outputs.chunk11264)) (.one 11265
    Outputs.chunk11265)) (.fork 11266 (.one 11266 Outputs.chunk11266) (.one 11267 Outputs.chunk11267))) (.fork 11270
    (.fork 11269 (.fork 11268 (.one 11268 Outputs.chunk11268) (.one 11269 Outputs.chunk11269)) (.one 11270
    Outputs.chunk11270)) (.fork 11271 (.one 11271 Outputs.chunk11271) (.one 11272 Outputs.chunk11272)))))
    (.fork 11282 (.fork 11277 (.fork 11275 (.fork 11274 (.fork 11273 (.one 11273 Outputs.chunk11273) (.one 11274
    Outputs.chunk11274)) (.one 11275 Outputs.chunk11275)) (.fork 11276 (.one 11276 Outputs.chunk11276) (.one 11277
    Outputs.chunk11277))) (.fork 11280 (.fork 11279 (.fork 11278 (.one 11278 Outputs.chunk11278) (.one 11279
    Outputs.chunk11279)) (.one 11280 Outputs.chunk11280)) (.fork 11281 (.one 11281 Outputs.chunk11281) (.one 11282
    Outputs.chunk11282)))) (.fork 11293 (.fork 11291 (.fork 11290 (.fork 11283 (.one 11283 Outputs.chunk11283)
    (.one 11290 Outputs.chunk11290)) (.one 11291 Outputs.chunk11291)) (.fork 11292 (.one 11292 Outputs.chunk11292)
    (.one 11293 Outputs.chunk11293))) (.fork 11296 (.fork 11295 (.fork 11294 (.one 11294 Outputs.chunk11294)
    (.one 11295 Outputs.chunk11295)) (.one 11296 Outputs.chunk11296)) (.fork 11297 (.one 11297 Outputs.chunk11297)
    (.one 11298 Outputs.chunk11298)))))) (.fork 11318 (.fork 11308 (.fork 11303 (.fork 11301 (.fork 11300
    (.fork 11299 (.one 11299 Outputs.chunk11299) (.one 11300 Outputs.chunk11300)) (.one 11301 Outputs.chunk11301))
    (.fork 11302 (.one 11302 Outputs.chunk11302) (.one 11303 Outputs.chunk11303))) (.fork 11306 (.fork 11305
    (.fork 11304 (.one 11304 Outputs.chunk11304) (.one 11305 Outputs.chunk11305)) (.one 11306 Outputs.chunk11306))
    (.fork 11307 (.one 11307 Outputs.chunk11307) (.one 11308 Outputs.chunk11308)))) (.fork 11313 (.fork 11311
    (.fork 11310 (.fork 11309 (.one 11309 Outputs.chunk11309) (.one 11310 Outputs.chunk11310)) (.one 11311
    Outputs.chunk11311)) (.fork 11312 (.one 11312 Outputs.chunk11312) (.one 11313 Outputs.chunk11313))) (.fork 11316
    (.fork 11315 (.fork 11314 (.one 11314 Outputs.chunk11314) (.one 11315 Outputs.chunk11315)) (.one 11316
    Outputs.chunk11316)) (.fork 11317 (.one 11317 Outputs.chunk11317) (.one 11318 Outputs.chunk11318)))))
    (.fork 11333 (.fork 11328 (.fork 11321 (.fork 11320 (.fork 11319 (.one 11319 Outputs.chunk11319) (.one 11320
    Outputs.chunk11320)) (.one 11321 Outputs.chunk11321)) (.fork 11322 (.one 11322 Outputs.chunk11322) (.one 11328
    Outputs.chunk11328))) (.fork 11331 (.fork 11330 (.fork 11329 (.one 11329 Outputs.chunk11329) (.one 11330
    Outputs.chunk11330)) (.one 11331 Outputs.chunk11331)) (.fork 11332 (.one 11332 Outputs.chunk11332) (.one 11333
    Outputs.chunk11333)))) (.fork 11338 (.fork 11336 (.fork 11335 (.fork 11334 (.one 11334 Outputs.chunk11334)
    (.one 11335 Outputs.chunk11335)) (.one 11336 Outputs.chunk11336)) (.fork 11337 (.one 11337 Outputs.chunk11337)
    (.one 11338 Outputs.chunk11338))) (.fork 11341 (.fork 11340 (.fork 11339 (.one 11339 Outputs.chunk11339)
    (.one 11340 Outputs.chunk11340)) (.one 11341 Outputs.chunk11341)) (.fork 11342 (.one 11342 Outputs.chunk11342)
    (.one 11343 Outputs.chunk11343))))))) (.fork 11406 (.fork 11386 (.fork 11364 (.fork 11354 (.fork 11352
    (.fork 11351 (.fork 11350 (.one 11350 Outputs.chunk11350) (.one 11351 Outputs.chunk11351)) (.one 11352
    Outputs.chunk11352)) (.fork 11353 (.one 11353 Outputs.chunk11353) (.one 11354 Outputs.chunk11354))) (.fork 11357
    (.fork 11356 (.fork 11355 (.one 11355 Outputs.chunk11355) (.one 11356 Outputs.chunk11356)) (.one 11357
    Outputs.chunk11357)) (.fork 11363 (.one 11363 Outputs.chunk11363) (.one 11364 Outputs.chunk11364)))) (.fork 11369
    (.fork 11367 (.fork 11366 (.fork 11365 (.one 11365 Outputs.chunk11365) (.one 11366 Outputs.chunk11366))
    (.one 11367 Outputs.chunk11367)) (.fork 11368 (.one 11368 Outputs.chunk11368) (.one 11369 Outputs.chunk11369)))
    (.fork 11384 (.fork 11383 (.fork 11370 (.one 11370 Outputs.chunk11370) (.one 11383 Outputs.chunk11383))
    (.one 11384 Outputs.chunk11384)) (.fork 11385 (.one 11385 Outputs.chunk11385) (.one 11386 Outputs.chunk11386)))))
    (.fork 11396 (.fork 11391 (.fork 11389 (.fork 11388 (.fork 11387 (.one 11387 Outputs.chunk11387) (.one 11388
    Outputs.chunk11388)) (.one 11389 Outputs.chunk11389)) (.fork 11390 (.one 11390 Outputs.chunk11390) (.one 11391
    Outputs.chunk11391))) (.fork 11394 (.fork 11393 (.fork 11392 (.one 11392 Outputs.chunk11392) (.one 11393
    Outputs.chunk11393)) (.one 11394 Outputs.chunk11394)) (.fork 11395 (.one 11395 Outputs.chunk11395) (.one 11396
    Outputs.chunk11396)))) (.fork 11401 (.fork 11399 (.fork 11398 (.fork 11397 (.one 11397 Outputs.chunk11397)
    (.one 11398 Outputs.chunk11398)) (.one 11399 Outputs.chunk11399)) (.fork 11400 (.one 11400 Outputs.chunk11400)
    (.one 11401 Outputs.chunk11401))) (.fork 11404 (.fork 11403 (.fork 11402 (.one 11402 Outputs.chunk11402)
    (.one 11403 Outputs.chunk11403)) (.one 11404 Outputs.chunk11404)) (.fork 11405 (.one 11405 Outputs.chunk11405)
    (.one 11406 Outputs.chunk11406)))))) (.fork 12971 (.fork 11416 (.fork 11411 (.fork 11409 (.fork 11408
    (.fork 11407 (.one 11407 Outputs.chunk11407) (.one 11408 Outputs.chunk11408)) (.one 11409 Outputs.chunk11409))
    (.fork 11410 (.one 11410 Outputs.chunk11410) (.one 11411 Outputs.chunk11411))) (.fork 11414 (.fork 11413
    (.fork 11412 (.one 11412 Outputs.chunk11412) (.one 11413 Outputs.chunk11413)) (.one 11414 Outputs.chunk11414))
    (.fork 11415 (.one 11415 Outputs.chunk11415) (.one 11416 Outputs.chunk11416)))) (.fork 12966 (.fork 12964
    (.fork 11418 (.fork 11417 (.one 11417 Outputs.chunk11417) (.one 11418 Outputs.chunk11418)) (.one 12964
    Outputs.chunk12964)) (.fork 12965 (.one 12965 Outputs.chunk12965) (.one 12966 Outputs.chunk12966))) (.fork 12969
    (.fork 12968 (.fork 12967 (.one 12967 Outputs.chunk12967) (.one 12968 Outputs.chunk12968)) (.one 12969
    Outputs.chunk12969)) (.fork 12970 (.one 12970 Outputs.chunk12970) (.one 12971 Outputs.chunk12971)))))
    (.fork 12981 (.fork 12976 (.fork 12974 (.fork 12973 (.fork 12972 (.one 12972 Outputs.chunk12972) (.one 12973
    Outputs.chunk12973)) (.one 12974 Outputs.chunk12974)) (.fork 12975 (.one 12975 Outputs.chunk12975) (.one 12976
    Outputs.chunk12976))) (.fork 12979 (.fork 12978 (.fork 12977 (.one 12977 Outputs.chunk12977) (.one 12978
    Outputs.chunk12978)) (.one 12979 Outputs.chunk12979)) (.fork 12980 (.one 12980 Outputs.chunk12980) (.one 12981
    Outputs.chunk12981)))) (.fork 12986 (.fork 12984 (.fork 12983 (.fork 12982 (.one 12982 Outputs.chunk12982)
    (.one 12983 Outputs.chunk12983)) (.one 12984 Outputs.chunk12984)) (.fork 12985 (.one 12985 Outputs.chunk12985)
    (.one 12986 Outputs.chunk12986))) (.fork 12988 (.fork 12987 (.one 12987 Outputs.chunk12987) (.one 12988
    Outputs.chunk12988)) (.fork 12989 (.one 12989 Outputs.chunk12989) (.one 12990 Outputs.chunk12990))))))))
  cstart := ChunkTree.get (.fork 107 (.fork 106 (.one 106 CopyStarts.chunk00106) (.one 107 CopyStarts.chunk00107))
    (.fork 108 (.one 108 CopyStarts.chunk00108) (.one 132 CopyStarts.chunk00132)))
  copy := ChunkTree.get (.fork 789 (.fork 787 (.fork 786 (.fork 785 (.one 785 Copies.chunk00785) (.one 786
    Copies.chunk00786)) (.one 787 Copies.chunk00787)) (.fork 788 (.one 788 Copies.chunk00788) (.one 789
    Copies.chunk00789))) (.fork 791 (.fork 790 (.one 790 Copies.chunk00790) (.one 791 Copies.chunk00791)) (.fork 792
    (.one 792 Copies.chunk00792) (.one 793 Copies.chunk00793))))
  label := ChunkTree.get (.one 42 Labels.chunk00042)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 270336 to 270343. -/
theorem rows000 : run test 270336 8 = true := by decide +kernel
/-- Rows 270344 to 270351. -/
theorem rows001 : run test 270344 8 = true := by decide +kernel
/-- Rows 270352 to 270359. -/
theorem rows002 : run test 270352 8 = true := by decide +kernel
/-- Rows 270360 to 270367. -/
theorem rows003 : run test 270360 8 = true := by decide +kernel
/-- Rows 270368 to 270375. -/
theorem rows004 : run test 270368 8 = true := by decide +kernel
/-- Rows 270376 to 270383. -/
theorem rows005 : run test 270376 8 = true := by decide +kernel
/-- Rows 270384 to 270391. -/
theorem rows006 : run test 270384 8 = true := by decide +kernel
/-- Rows 270392 to 270399. -/
theorem rows007 : run test 270392 8 = true := by decide +kernel
/-- Rows 270400 to 270407. -/
theorem rows008 : run test 270400 8 = true := by decide +kernel
/-- Rows 270408 to 270415. -/
theorem rows009 : run test 270408 8 = true := by decide +kernel
/-- Rows 270416 to 270423. -/
theorem rows010 : run test 270416 8 = true := by decide +kernel
/-- Rows 270424 to 270431. -/
theorem rows011 : run test 270424 8 = true := by decide +kernel
/-- Rows 270432 to 270439. -/
theorem rows012 : run test 270432 8 = true := by decide +kernel
/-- Rows 270440 to 270447. -/
theorem rows013 : run test 270440 8 = true := by decide +kernel
/-- Rows 270448 to 270455. -/
theorem rows014 : run test 270448 8 = true := by decide +kernel
/-- Rows 270456 to 270463. -/
theorem rows015 : run test 270456 8 = true := by decide +kernel
/-- Rows 270464 to 270471. -/
theorem rows016 : run test 270464 8 = true := by decide +kernel
/-- Rows 270472 to 270479. -/
theorem rows017 : run test 270472 8 = true := by decide +kernel
/-- Rows 270480 to 270487. -/
theorem rows018 : run test 270480 8 = true := by decide +kernel
/-- Rows 270488 to 270495. -/
theorem rows019 : run test 270488 8 = true := by decide +kernel
/-- Rows 270496 to 270503. -/
theorem rows020 : run test 270496 8 = true := by decide +kernel
/-- Rows 270504 to 270511. -/
theorem rows021 : run test 270504 8 = true := by decide +kernel
/-- Rows 270512 to 270519. -/
theorem rows022 : run test 270512 8 = true := by decide +kernel
/-- Rows 270520 to 270527. -/
theorem rows023 : run test 270520 8 = true := by decide +kernel
/-- Rows 270528 to 270535. -/
theorem rows024 : run test 270528 8 = true := by decide +kernel
/-- Rows 270536 to 270543. -/
theorem rows025 : run test 270536 8 = true := by decide +kernel
/-- Rows 270544 to 270551. -/
theorem rows026 : run test 270544 8 = true := by decide +kernel
/-- Rows 270552 to 270559. -/
theorem rows027 : run test 270552 8 = true := by decide +kernel
/-- Rows 270560 to 270567. -/
theorem rows028 : run test 270560 8 = true := by decide +kernel
/-- Rows 270568 to 270575. -/
theorem rows029 : run test 270568 8 = true := by decide +kernel
/-- Rows 270576 to 270583. -/
theorem rows030 : run test 270576 8 = true := by decide +kernel
/-- Rows 270584 to 270591. -/
theorem rows031 : run test 270584 8 = true := by decide +kernel
/-- Rows 270592 to 270599. -/
theorem rows032 : run test 270592 8 = true := by decide +kernel
/-- Rows 270600 to 270607. -/
theorem rows033 : run test 270600 8 = true := by decide +kernel
/-- Rows 270608 to 270615. -/
theorem rows034 : run test 270608 8 = true := by decide +kernel
/-- Rows 270616 to 270623. -/
theorem rows035 : run test 270616 8 = true := by decide +kernel
/-- Rows 270624 to 270631. -/
theorem rows036 : run test 270624 8 = true := by decide +kernel
/-- Rows 270632 to 270639. -/
theorem rows037 : run test 270632 8 = true := by decide +kernel
/-- Rows 270640 to 270647. -/
theorem rows038 : run test 270640 8 = true := by decide +kernel
/-- Rows 270648 to 270655. -/
theorem rows039 : run test 270648 8 = true := by decide +kernel
/-- Rows 270656 to 270663. -/
theorem rows040 : run test 270656 8 = true := by decide +kernel
/-- Rows 270664 to 270671. -/
theorem rows041 : run test 270664 8 = true := by decide +kernel
/-- Rows 270672 to 270679. -/
theorem rows042 : run test 270672 8 = true := by decide +kernel
/-- Rows 270680 to 270687. -/
theorem rows043 : run test 270680 8 = true := by decide +kernel
/-- Rows 270688 to 270695. -/
theorem rows044 : run test 270688 8 = true := by decide +kernel
/-- Rows 270696 to 270703. -/
theorem rows045 : run test 270696 8 = true := by decide +kernel
/-- Rows 270704 to 270711. -/
theorem rows046 : run test 270704 8 = true := by decide +kernel
/-- Rows 270712 to 270719. -/
theorem rows047 : run test 270712 8 = true := by decide +kernel
/-- Rows 270720 to 270727. -/
theorem rows048 : run test 270720 8 = true := by decide +kernel
/-- Rows 270728 to 270735. -/
theorem rows049 : run test 270728 8 = true := by decide +kernel
/-- Rows 270736 to 270743. -/
theorem rows050 : run test 270736 8 = true := by decide +kernel
/-- Rows 270744 to 270751. -/
theorem rows051 : run test 270744 8 = true := by decide +kernel
/-- Rows 270752 to 270759. -/
theorem rows052 : run test 270752 8 = true := by decide +kernel
/-- Rows 270760 to 270767. -/
theorem rows053 : run test 270760 8 = true := by decide +kernel
/-- Rows 270768 to 270775. -/
theorem rows054 : run test 270768 8 = true := by decide +kernel
/-- Rows 270776 to 270783. -/
theorem rows055 : run test 270776 8 = true := by decide +kernel
/-- Rows 270784 to 270791. -/
theorem rows056 : run test 270784 8 = true := by decide +kernel
/-- Rows 270792 to 270799. -/
theorem rows057 : run test 270792 8 = true := by decide +kernel
/-- Rows 270800 to 270807. -/
theorem rows058 : run test 270800 8 = true := by decide +kernel
/-- Rows 270808 to 270815. -/
theorem rows059 : run test 270808 8 = true := by decide +kernel
/-- Rows 270816 to 270823. -/
theorem rows060 : run test 270816 8 = true := by decide +kernel
/-- Rows 270824 to 270831. -/
theorem rows061 : run test 270824 8 = true := by decide +kernel
/-- Rows 270832 to 270839. -/
theorem rows062 : run test 270832 8 = true := by decide +kernel
/-- Rows 270840 to 270847. -/
theorem rows063 : run test 270840 8 = true := by decide +kernel
/-- Rows 270848 to 270855. -/
theorem rows064 : run test 270848 8 = true := by decide +kernel
/-- Rows 270856 to 270863. -/
theorem rows065 : run test 270856 8 = true := by decide +kernel
/-- Rows 270864 to 270871. -/
theorem rows066 : run test 270864 8 = true := by decide +kernel
/-- Rows 270872 to 270879. -/
theorem rows067 : run test 270872 8 = true := by decide +kernel
/-- Rows 270880 to 270887. -/
theorem rows068 : run test 270880 8 = true := by decide +kernel
/-- Rows 270888 to 270895. -/
theorem rows069 : run test 270888 8 = true := by decide +kernel
/-- Rows 270896 to 270903. -/
theorem rows070 : run test 270896 8 = true := by decide +kernel
/-- Rows 270904 to 270911. -/
theorem rows071 : run test 270904 8 = true := by decide +kernel
/-- Rows 270912 to 270919. -/
theorem rows072 : run test 270912 8 = true := by decide +kernel
/-- Rows 270920 to 270927. -/
theorem rows073 : run test 270920 8 = true := by decide +kernel
/-- Rows 270928 to 270935. -/
theorem rows074 : run test 270928 8 = true := by decide +kernel
/-- Rows 270936 to 270943. -/
theorem rows075 : run test 270936 8 = true := by decide +kernel
/-- Rows 270944 to 270951. -/
theorem rows076 : run test 270944 8 = true := by decide +kernel
/-- Rows 270952 to 270959. -/
theorem rows077 : run test 270952 8 = true := by decide +kernel
/-- Rows 270960 to 270967. -/
theorem rows078 : run test 270960 8 = true := by decide +kernel
/-- Rows 270968 to 270975. -/
theorem rows079 : run test 270968 8 = true := by decide +kernel
/-- Rows 270976 to 270983. -/
theorem rows080 : run test 270976 8 = true := by decide +kernel
/-- Rows 270984 to 270991. -/
theorem rows081 : run test 270984 8 = true := by decide +kernel
/-- Rows 270992 to 270999. -/
theorem rows082 : run test 270992 8 = true := by decide +kernel
/-- Rows 271000 to 271007. -/
theorem rows083 : run test 271000 8 = true := by decide +kernel
/-- Rows 271008 to 271015. -/
theorem rows084 : run test 271008 8 = true := by decide +kernel
/-- Rows 271016 to 271023. -/
theorem rows085 : run test 271016 8 = true := by decide +kernel
/-- Rows 271024 to 271031. -/
theorem rows086 : run test 271024 8 = true := by decide +kernel
/-- Rows 271032 to 271039. -/
theorem rows087 : run test 271032 8 = true := by decide +kernel
/-- Rows 271040 to 271047. -/
theorem rows088 : run test 271040 8 = true := by decide +kernel
/-- Rows 271048 to 271055. -/
theorem rows089 : run test 271048 8 = true := by decide +kernel
/-- Rows 271056 to 271063. -/
theorem rows090 : run test 271056 8 = true := by decide +kernel
/-- Rows 271064 to 271071. -/
theorem rows091 : run test 271064 8 = true := by decide +kernel
/-- Rows 271072 to 271079. -/
theorem rows092 : run test 271072 8 = true := by decide +kernel
/-- Rows 271080 to 271087. -/
theorem rows093 : run test 271080 8 = true := by decide +kernel
/-- Rows 271088 to 271095. -/
theorem rows094 : run test 271088 8 = true := by decide +kernel
/-- Rows 271096 to 271103. -/
theorem rows095 : run test 271096 8 = true := by decide +kernel
/-- Rows 271104 to 271111. -/
theorem rows096 : run test 271104 8 = true := by decide +kernel
/-- Rows 271112 to 271119. -/
theorem rows097 : run test 271112 8 = true := by decide +kernel
/-- Rows 271120 to 271127. -/
theorem rows098 : run test 271120 8 = true := by decide +kernel
/-- Rows 271128 to 271135. -/
theorem rows099 : run test 271128 8 = true := by decide +kernel
/-- Rows 271136 to 271143. -/
theorem rows100 : run test 271136 8 = true := by decide +kernel
/-- Rows 271144 to 271151. -/
theorem rows101 : run test 271144 8 = true := by decide +kernel
/-- Rows 271152 to 271159. -/
theorem rows102 : run test 271152 8 = true := by decide +kernel
/-- Rows 271160 to 271167. -/
theorem rows103 : run test 271160 8 = true := by decide +kernel
/-- Rows 271168 to 271175. -/
theorem rows104 : run test 271168 8 = true := by decide +kernel
/-- Rows 271176 to 271183. -/
theorem rows105 : run test 271176 8 = true := by decide +kernel
/-- Rows 271184 to 271191. -/
theorem rows106 : run test 271184 8 = true := by decide +kernel
/-- Rows 271192 to 271199. -/
theorem rows107 : run test 271192 8 = true := by decide +kernel
/-- Rows 271200 to 271207. -/
theorem rows108 : run test 271200 8 = true := by decide +kernel
/-- Rows 271208 to 271215. -/
theorem rows109 : run test 271208 8 = true := by decide +kernel
/-- Rows 271216 to 271223. -/
theorem rows110 : run test 271216 8 = true := by decide +kernel
/-- Rows 271224 to 271231. -/
theorem rows111 : run test 271224 8 = true := by decide +kernel
/-- Rows 271232 to 271239. -/
theorem rows112 : run test 271232 8 = true := by decide +kernel
/-- Rows 271240 to 271247. -/
theorem rows113 : run test 271240 8 = true := by decide +kernel
/-- Rows 271248 to 271255. -/
theorem rows114 : run test 271248 8 = true := by decide +kernel
/-- Rows 271256 to 271263. -/
theorem rows115 : run test 271256 8 = true := by decide +kernel
/-- Rows 271264 to 271271. -/
theorem rows116 : run test 271264 8 = true := by decide +kernel
/-- Rows 271272 to 271279. -/
theorem rows117 : run test 271272 8 = true := by decide +kernel
/-- Rows 271280 to 271287. -/
theorem rows118 : run test 271280 8 = true := by decide +kernel
/-- Rows 271288 to 271295. -/
theorem rows119 : run test 271288 8 = true := by decide +kernel
/-- Rows 271296 to 271303. -/
theorem rows120 : run test 271296 8 = true := by decide +kernel
/-- Rows 271304 to 271311. -/
theorem rows121 : run test 271304 8 = true := by decide +kernel
/-- Rows 271312 to 271319. -/
theorem rows122 : run test 271312 8 = true := by decide +kernel
/-- Rows 271320 to 271327. -/
theorem rows123 : run test 271320 8 = true := by decide +kernel
/-- Rows 271328 to 271335. -/
theorem rows124 : run test 271328 8 = true := by decide +kernel
/-- Rows 271336 to 271343. -/
theorem rows125 : run test 271336 8 = true := by decide +kernel
/-- Rows 271344 to 271351. -/
theorem rows126 : run test 271344 8 = true := by decide +kernel
/-- Rows 271352 to 271359. -/
theorem rows127 : run test 271352 8 = true := by decide +kernel

/-- Rows 270336 to 270463 pass. -/
theorem upto0016 : Upto test 270336 128 :=
  Upto.nil (p := test) (a := 270336) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 270336 to 270591 pass. -/
theorem upto0032 : Upto test 270336 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 270336 to 270719 pass. -/
theorem upto0048 : Upto test 270336 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 270336 to 270847 pass. -/
theorem upto0064 : Upto test 270336 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 270336 to 270975 pass. -/
theorem upto0080 : Upto test 270336 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 270336 to 271103 pass. -/
theorem upto0096 : Upto test 270336 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 270336 to 271231 pass. -/
theorem upto0112 : Upto test 270336 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 270336 to 271359 pass. -/
theorem rows : Upto test 270336 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part264
