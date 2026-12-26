import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part157
import Growth1324.Upper.Data.Rows.Outputs.Part158
import Growth1324.Upper.Data.Rows.Outputs.Part159
import Growth1324.Upper.Data.Rows.Outputs.Part160
import Growth1324.Upper.Data.Rows.Outputs.Part164
import Growth1324.Upper.Data.Rows.Outputs.Part165
import Growth1324.Upper.Data.Rows.Outputs.Part167
import Growth1324.Upper.Data.Rows.Outputs.Part168

/-! Rows 276480 to 277503 of the row test, window 270 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part270` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part270
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[963,964,965,966,968,971,972,973,975,977,980,987,989,1044,1045,1046,
    1066,1067,1068,1069,1070,1079,1080,1081,1082,1083],[270],[120,121,122,123,130,133,134,135],[12307,12308,12309,
    12316,12317,12318,12319,12320,12321,12322,12323,12329,12330,12331,12332,12333,12334,12335,12336,12342,12343,12344,
    12345,12346,12347,12348,12349,12362,12363,12364,12365,12366,12367,12368,12369,12376,12377,12378,12379,12380,12381,
    12382,12389,12390,12391,12392,12393,12394,12395,12396,12402,12403,12404,12405,12406,12407,12408,12409,12422,12423,
    12424,12425,12426,12427,12468,12469,12470,12471,12472,12473,12474,12475,12482,12483,12484,12485,12486,12487,12488,
    12489,12847,12848,12849,12850,12851,12852,12853,12854,12855,12856,12857,12858,12859,12860,12861,12862,12863,12864,
    12865,12866,12867,12868,12869,12870,12871,12872,12873,12874,12875,12876,12877,12878,12879,12880,12881,12882,12883,
    12884,12885,12886,12887,12888,12889,12890,12891,12892,12893,12894,12895,12896,12897,12898,12899,12900,12901,12902,
    12903,12904,12905,13027,13029,13031,13033,13036,13037,13039,13041,13051,13053,13110,13111,13112,13113,13114,13115,
    13116,13117,13118,13119,13120,13121,13122,13123,13124,13125,13126,13127,13128,13129,13130,13131,13132],[120,121,
    122,123,130,135],[834,835,836,845,846,847,848,849,850],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 989 (.fork 972 (.fork 966 (.fork 964 (.fork 963 (.one 963 Edges.chunk00963) (.one 964
    Edges.chunk00964)) (.fork 965 (.one 965 Edges.chunk00965) (.one 966 Edges.chunk00966))) (.fork 971 (.fork 968
    (.one 968 Edges.chunk00968) (.one 971 Edges.chunk00971)) (.one 972 Edges.chunk00972))) (.fork 977 (.fork 975
    (.fork 973 (.one 973 Edges.chunk00973) (.one 975 Edges.chunk00975)) (.one 977 Edges.chunk00977)) (.fork 987
    (.fork 980 (.one 980 Edges.chunk00980) (.one 987 Edges.chunk00987)) (.one 989 Edges.chunk00989)))) (.fork 1069
    (.fork 1066 (.fork 1045 (.fork 1044 (.one 1044 Edges.chunk01044) (.one 1045 Edges.chunk01045)) (.fork 1046
    (.one 1046 Edges.chunk01046) (.one 1066 Edges.chunk01066))) (.fork 1068 (.fork 1067 (.one 1067 Edges.chunk01067)
    (.one 1068 Edges.chunk01068)) (.one 1069 Edges.chunk01069))) (.fork 1080 (.fork 1079 (.fork 1070 (.one 1070
    Edges.chunk01070) (.one 1079 Edges.chunk01079)) (.one 1080 Edges.chunk01080)) (.fork 1082 (.fork 1081 (.one 1081
    Edges.chunk01081) (.one 1082 Edges.chunk01082)) (.one 1083 Edges.chunk01083)))))
  gauge := ChunkTree.get (.one 270 Gauges.chunk00270)
  start := ChunkTree.get (.fork 123 (.fork 121 (.fork 120 (.one 120 OutputStarts.chunk00120) (.one 121
    OutputStarts.chunk00121)) (.fork 122 (.one 122 OutputStarts.chunk00122) (.one 123 OutputStarts.chunk00123)))
    (.fork 133 (.fork 130 (.one 130 OutputStarts.chunk00130) (.one 133 OutputStarts.chunk00133)) (.fork 134 (.one 134
    OutputStarts.chunk00134) (.one 135 OutputStarts.chunk00135))))
  out := ChunkTree.get (.fork 12852 (.fork 12389 (.fork 12344 (.fork 12323 (.fork 12318 (.fork 12309 (.fork 12308
    (.fork 12307 (.one 12307 Outputs.chunk12307) (.one 12308 Outputs.chunk12308)) (.one 12309 Outputs.chunk12309))
    (.fork 12317 (.fork 12316 (.one 12316 Outputs.chunk12316) (.one 12317 Outputs.chunk12317)) (.one 12318
    Outputs.chunk12318))) (.fork 12321 (.fork 12320 (.fork 12319 (.one 12319 Outputs.chunk12319) (.one 12320
    Outputs.chunk12320)) (.one 12321 Outputs.chunk12321)) (.fork 12322 (.one 12322 Outputs.chunk12322) (.one 12323
    Outputs.chunk12323)))) (.fork 12334 (.fork 12331 (.fork 12330 (.fork 12329 (.one 12329 Outputs.chunk12329)
    (.one 12330 Outputs.chunk12330)) (.one 12331 Outputs.chunk12331)) (.fork 12333 (.fork 12332 (.one 12332
    Outputs.chunk12332) (.one 12333 Outputs.chunk12333)) (.one 12334 Outputs.chunk12334))) (.fork 12342 (.fork 12336
    (.fork 12335 (.one 12335 Outputs.chunk12335) (.one 12336 Outputs.chunk12336)) (.one 12342 Outputs.chunk12342))
    (.fork 12343 (.one 12343 Outputs.chunk12343) (.one 12344 Outputs.chunk12344))))) (.fork 12367 (.fork 12362
    (.fork 12347 (.fork 12346 (.fork 12345 (.one 12345 Outputs.chunk12345) (.one 12346 Outputs.chunk12346))
    (.one 12347 Outputs.chunk12347)) (.fork 12349 (.fork 12348 (.one 12348 Outputs.chunk12348) (.one 12349
    Outputs.chunk12349)) (.one 12362 Outputs.chunk12362))) (.fork 12365 (.fork 12364 (.fork 12363 (.one 12363
    Outputs.chunk12363) (.one 12364 Outputs.chunk12364)) (.one 12365 Outputs.chunk12365)) (.fork 12366 (.one 12366
    Outputs.chunk12366) (.one 12367 Outputs.chunk12367)))) (.fork 12378 (.fork 12376 (.fork 12369 (.fork 12368
    (.one 12368 Outputs.chunk12368) (.one 12369 Outputs.chunk12369)) (.one 12376 Outputs.chunk12376)) (.fork 12377
    (.one 12377 Outputs.chunk12377) (.one 12378 Outputs.chunk12378))) (.fork 12381 (.fork 12380 (.fork 12379
    (.one 12379 Outputs.chunk12379) (.one 12380 Outputs.chunk12380)) (.one 12381 Outputs.chunk12381)) (.fork 12382
    (.one 12382 Outputs.chunk12382) (.one 12389 Outputs.chunk12389)))))) (.fork 12468 (.fork 12405 (.fork 12395
    (.fork 12392 (.fork 12391 (.fork 12390 (.one 12390 Outputs.chunk12390) (.one 12391 Outputs.chunk12391))
    (.one 12392 Outputs.chunk12392)) (.fork 12394 (.fork 12393 (.one 12393 Outputs.chunk12393) (.one 12394
    Outputs.chunk12394)) (.one 12395 Outputs.chunk12395))) (.fork 12403 (.fork 12402 (.fork 12396 (.one 12396
    Outputs.chunk12396) (.one 12402 Outputs.chunk12402)) (.one 12403 Outputs.chunk12403)) (.fork 12404 (.one 12404
    Outputs.chunk12404) (.one 12405 Outputs.chunk12405)))) (.fork 12423 (.fork 12408 (.fork 12407 (.fork 12406
    (.one 12406 Outputs.chunk12406) (.one 12407 Outputs.chunk12407)) (.one 12408 Outputs.chunk12408)) (.fork 12422
    (.fork 12409 (.one 12409 Outputs.chunk12409) (.one 12422 Outputs.chunk12422)) (.one 12423 Outputs.chunk12423)))
    (.fork 12426 (.fork 12425 (.fork 12424 (.one 12424 Outputs.chunk12424) (.one 12425 Outputs.chunk12425))
    (.one 12426 Outputs.chunk12426)) (.fork 12427 (.one 12427 Outputs.chunk12427) (.one 12468 Outputs.chunk12468)))))
    (.fork 12485 (.fork 12474 (.fork 12471 (.fork 12470 (.fork 12469 (.one 12469 Outputs.chunk12469) (.one 12470
    Outputs.chunk12470)) (.one 12471 Outputs.chunk12471)) (.fork 12473 (.fork 12472 (.one 12472 Outputs.chunk12472)
    (.one 12473 Outputs.chunk12473)) (.one 12474 Outputs.chunk12474))) (.fork 12483 (.fork 12482 (.fork 12475
    (.one 12475 Outputs.chunk12475) (.one 12482 Outputs.chunk12482)) (.one 12483 Outputs.chunk12483)) (.fork 12484
    (.one 12484 Outputs.chunk12484) (.one 12485 Outputs.chunk12485)))) (.fork 12847 (.fork 12488 (.fork 12487
    (.fork 12486 (.one 12486 Outputs.chunk12486) (.one 12487 Outputs.chunk12487)) (.one 12488 Outputs.chunk12488))
    (.fork 12489 (.one 12489 Outputs.chunk12489) (.one 12847 Outputs.chunk12847))) (.fork 12850 (.fork 12849
    (.fork 12848 (.one 12848 Outputs.chunk12848) (.one 12849 Outputs.chunk12849)) (.one 12850 Outputs.chunk12850))
    (.fork 12851 (.one 12851 Outputs.chunk12851) (.one 12852 Outputs.chunk12852))))))) (.fork 12895 (.fork 12874
    (.fork 12863 (.fork 12858 (.fork 12855 (.fork 12854 (.fork 12853 (.one 12853 Outputs.chunk12853) (.one 12854
    Outputs.chunk12854)) (.one 12855 Outputs.chunk12855)) (.fork 12857 (.fork 12856 (.one 12856 Outputs.chunk12856)
    (.one 12857 Outputs.chunk12857)) (.one 12858 Outputs.chunk12858))) (.fork 12861 (.fork 12860 (.fork 12859
    (.one 12859 Outputs.chunk12859) (.one 12860 Outputs.chunk12860)) (.one 12861 Outputs.chunk12861)) (.fork 12862
    (.one 12862 Outputs.chunk12862) (.one 12863 Outputs.chunk12863)))) (.fork 12869 (.fork 12866 (.fork 12865
    (.fork 12864 (.one 12864 Outputs.chunk12864) (.one 12865 Outputs.chunk12865)) (.one 12866 Outputs.chunk12866))
    (.fork 12868 (.fork 12867 (.one 12867 Outputs.chunk12867) (.one 12868 Outputs.chunk12868)) (.one 12869
    Outputs.chunk12869))) (.fork 12872 (.fork 12871 (.fork 12870 (.one 12870 Outputs.chunk12870) (.one 12871
    Outputs.chunk12871)) (.one 12872 Outputs.chunk12872)) (.fork 12873 (.one 12873 Outputs.chunk12873) (.one 12874
    Outputs.chunk12874))))) (.fork 12885 (.fork 12880 (.fork 12877 (.fork 12876 (.fork 12875 (.one 12875
    Outputs.chunk12875) (.one 12876 Outputs.chunk12876)) (.one 12877 Outputs.chunk12877)) (.fork 12879 (.fork 12878
    (.one 12878 Outputs.chunk12878) (.one 12879 Outputs.chunk12879)) (.one 12880 Outputs.chunk12880))) (.fork 12883
    (.fork 12882 (.fork 12881 (.one 12881 Outputs.chunk12881) (.one 12882 Outputs.chunk12882)) (.one 12883
    Outputs.chunk12883)) (.fork 12884 (.one 12884 Outputs.chunk12884) (.one 12885 Outputs.chunk12885)))) (.fork 12890
    (.fork 12888 (.fork 12887 (.fork 12886 (.one 12886 Outputs.chunk12886) (.one 12887 Outputs.chunk12887))
    (.one 12888 Outputs.chunk12888)) (.fork 12889 (.one 12889 Outputs.chunk12889) (.one 12890 Outputs.chunk12890)))
    (.fork 12893 (.fork 12892 (.fork 12891 (.one 12891 Outputs.chunk12891) (.one 12892 Outputs.chunk12892))
    (.one 12893 Outputs.chunk12893)) (.fork 12894 (.one 12894 Outputs.chunk12894) (.one 12895
    Outputs.chunk12895)))))) (.fork 13111 (.fork 13027 (.fork 12901 (.fork 12898 (.fork 12897 (.fork 12896
    (.one 12896 Outputs.chunk12896) (.one 12897 Outputs.chunk12897)) (.one 12898 Outputs.chunk12898)) (.fork 12900
    (.fork 12899 (.one 12899 Outputs.chunk12899) (.one 12900 Outputs.chunk12900)) (.one 12901 Outputs.chunk12901)))
    (.fork 12904 (.fork 12903 (.fork 12902 (.one 12902 Outputs.chunk12902) (.one 12903 Outputs.chunk12903))
    (.one 12904 Outputs.chunk12904)) (.fork 12905 (.one 12905 Outputs.chunk12905) (.one 13027 Outputs.chunk13027))))
    (.fork 13039 (.fork 13033 (.fork 13031 (.fork 13029 (.one 13029 Outputs.chunk13029) (.one 13031
    Outputs.chunk13031)) (.one 13033 Outputs.chunk13033)) (.fork 13037 (.fork 13036 (.one 13036 Outputs.chunk13036)
    (.one 13037 Outputs.chunk13037)) (.one 13039 Outputs.chunk13039))) (.fork 13053 (.fork 13051 (.fork 13041
    (.one 13041 Outputs.chunk13041) (.one 13051 Outputs.chunk13051)) (.one 13053 Outputs.chunk13053)) (.fork 13110
    (.one 13110 Outputs.chunk13110) (.one 13111 Outputs.chunk13111))))) (.fork 13122 (.fork 13117 (.fork 13114
    (.fork 13113 (.fork 13112 (.one 13112 Outputs.chunk13112) (.one 13113 Outputs.chunk13113)) (.one 13114
    Outputs.chunk13114)) (.fork 13116 (.fork 13115 (.one 13115 Outputs.chunk13115) (.one 13116 Outputs.chunk13116))
    (.one 13117 Outputs.chunk13117))) (.fork 13120 (.fork 13119 (.fork 13118 (.one 13118 Outputs.chunk13118)
    (.one 13119 Outputs.chunk13119)) (.one 13120 Outputs.chunk13120)) (.fork 13121 (.one 13121 Outputs.chunk13121)
    (.one 13122 Outputs.chunk13122)))) (.fork 13127 (.fork 13125 (.fork 13124 (.fork 13123 (.one 13123
    Outputs.chunk13123) (.one 13124 Outputs.chunk13124)) (.one 13125 Outputs.chunk13125)) (.fork 13126 (.one 13126
    Outputs.chunk13126) (.one 13127 Outputs.chunk13127))) (.fork 13130 (.fork 13129 (.fork 13128 (.one 13128
    Outputs.chunk13128) (.one 13129 Outputs.chunk13129)) (.one 13130 Outputs.chunk13130)) (.fork 13131 (.one 13131
    Outputs.chunk13131) (.one 13132 Outputs.chunk13132))))))))
  cstart := ChunkTree.get (.fork 122 (.fork 121 (.fork 120 (.one 120 CopyStarts.chunk00120) (.one 121
    CopyStarts.chunk00121)) (.one 122 CopyStarts.chunk00122)) (.fork 130 (.fork 123 (.one 123 CopyStarts.chunk00123)
    (.one 130 CopyStarts.chunk00130)) (.one 135 CopyStarts.chunk00135)))
  copy := ChunkTree.get (.fork 846 (.fork 836 (.fork 835 (.fork 834 (.one 834 Copies.chunk00834) (.one 835
    Copies.chunk00835)) (.one 836 Copies.chunk00836)) (.fork 845 (.one 845 Copies.chunk00845) (.one 846
    Copies.chunk00846))) (.fork 848 (.fork 847 (.one 847 Copies.chunk00847) (.one 848 Copies.chunk00848)) (.fork 849
    (.one 849 Copies.chunk00849) (.one 850 Copies.chunk00850))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 276480 to 276487. -/
theorem rows000 : run test 276480 8 = true := by decide +kernel
/-- Rows 276488 to 276495. -/
theorem rows001 : run test 276488 8 = true := by decide +kernel
/-- Rows 276496 to 276503. -/
theorem rows002 : run test 276496 8 = true := by decide +kernel
/-- Rows 276504 to 276511. -/
theorem rows003 : run test 276504 8 = true := by decide +kernel
/-- Rows 276512 to 276519. -/
theorem rows004 : run test 276512 8 = true := by decide +kernel
/-- Rows 276520 to 276527. -/
theorem rows005 : run test 276520 8 = true := by decide +kernel
/-- Rows 276528 to 276535. -/
theorem rows006 : run test 276528 8 = true := by decide +kernel
/-- Rows 276536 to 276543. -/
theorem rows007 : run test 276536 8 = true := by decide +kernel
/-- Rows 276544 to 276551. -/
theorem rows008 : run test 276544 8 = true := by decide +kernel
/-- Rows 276552 to 276559. -/
theorem rows009 : run test 276552 8 = true := by decide +kernel
/-- Rows 276560 to 276567. -/
theorem rows010 : run test 276560 8 = true := by decide +kernel
/-- Rows 276568 to 276575. -/
theorem rows011 : run test 276568 8 = true := by decide +kernel
/-- Rows 276576 to 276583. -/
theorem rows012 : run test 276576 8 = true := by decide +kernel
/-- Rows 276584 to 276591. -/
theorem rows013 : run test 276584 8 = true := by decide +kernel
/-- Rows 276592 to 276599. -/
theorem rows014 : run test 276592 8 = true := by decide +kernel
/-- Rows 276600 to 276607. -/
theorem rows015 : run test 276600 8 = true := by decide +kernel
/-- Rows 276608 to 276615. -/
theorem rows016 : run test 276608 8 = true := by decide +kernel
/-- Rows 276616 to 276623. -/
theorem rows017 : run test 276616 8 = true := by decide +kernel
/-- Rows 276624 to 276631. -/
theorem rows018 : run test 276624 8 = true := by decide +kernel
/-- Rows 276632 to 276639. -/
theorem rows019 : run test 276632 8 = true := by decide +kernel
/-- Rows 276640 to 276647. -/
theorem rows020 : run test 276640 8 = true := by decide +kernel
/-- Rows 276648 to 276655. -/
theorem rows021 : run test 276648 8 = true := by decide +kernel
/-- Rows 276656 to 276663. -/
theorem rows022 : run test 276656 8 = true := by decide +kernel
/-- Rows 276664 to 276671. -/
theorem rows023 : run test 276664 8 = true := by decide +kernel
/-- Rows 276672 to 276679. -/
theorem rows024 : run test 276672 8 = true := by decide +kernel
/-- Rows 276680 to 276687. -/
theorem rows025 : run test 276680 8 = true := by decide +kernel
/-- Rows 276688 to 276695. -/
theorem rows026 : run test 276688 8 = true := by decide +kernel
/-- Rows 276696 to 276703. -/
theorem rows027 : run test 276696 8 = true := by decide +kernel
/-- Rows 276704 to 276711. -/
theorem rows028 : run test 276704 8 = true := by decide +kernel
/-- Rows 276712 to 276719. -/
theorem rows029 : run test 276712 8 = true := by decide +kernel
/-- Rows 276720 to 276727. -/
theorem rows030 : run test 276720 8 = true := by decide +kernel
/-- Rows 276728 to 276735. -/
theorem rows031 : run test 276728 8 = true := by decide +kernel
/-- Rows 276736 to 276743. -/
theorem rows032 : run test 276736 8 = true := by decide +kernel
/-- Rows 276744 to 276751. -/
theorem rows033 : run test 276744 8 = true := by decide +kernel
/-- Rows 276752 to 276759. -/
theorem rows034 : run test 276752 8 = true := by decide +kernel
/-- Rows 276760 to 276767. -/
theorem rows035 : run test 276760 8 = true := by decide +kernel
/-- Rows 276768 to 276775. -/
theorem rows036 : run test 276768 8 = true := by decide +kernel
/-- Rows 276776 to 276783. -/
theorem rows037 : run test 276776 8 = true := by decide +kernel
/-- Rows 276784 to 276791. -/
theorem rows038 : run test 276784 8 = true := by decide +kernel
/-- Rows 276792 to 276799. -/
theorem rows039 : run test 276792 8 = true := by decide +kernel
/-- Rows 276800 to 276807. -/
theorem rows040 : run test 276800 8 = true := by decide +kernel
/-- Rows 276808 to 276815. -/
theorem rows041 : run test 276808 8 = true := by decide +kernel
/-- Rows 276816 to 276823. -/
theorem rows042 : run test 276816 8 = true := by decide +kernel
/-- Rows 276824 to 276831. -/
theorem rows043 : run test 276824 8 = true := by decide +kernel
/-- Rows 276832 to 276839. -/
theorem rows044 : run test 276832 8 = true := by decide +kernel
/-- Rows 276840 to 276847. -/
theorem rows045 : run test 276840 8 = true := by decide +kernel
/-- Rows 276848 to 276855. -/
theorem rows046 : run test 276848 8 = true := by decide +kernel
/-- Rows 276856 to 276863. -/
theorem rows047 : run test 276856 8 = true := by decide +kernel
/-- Rows 276864 to 276871. -/
theorem rows048 : run test 276864 8 = true := by decide +kernel
/-- Rows 276872 to 276879. -/
theorem rows049 : run test 276872 8 = true := by decide +kernel
/-- Rows 276880 to 276887. -/
theorem rows050 : run test 276880 8 = true := by decide +kernel
/-- Rows 276888 to 276895. -/
theorem rows051 : run test 276888 8 = true := by decide +kernel
/-- Rows 276896 to 276903. -/
theorem rows052 : run test 276896 8 = true := by decide +kernel
/-- Rows 276904 to 276911. -/
theorem rows053 : run test 276904 8 = true := by decide +kernel
/-- Rows 276912 to 276919. -/
theorem rows054 : run test 276912 8 = true := by decide +kernel
/-- Rows 276920 to 276927. -/
theorem rows055 : run test 276920 8 = true := by decide +kernel
/-- Rows 276928 to 276935. -/
theorem rows056 : run test 276928 8 = true := by decide +kernel
/-- Rows 276936 to 276943. -/
theorem rows057 : run test 276936 8 = true := by decide +kernel
/-- Rows 276944 to 276951. -/
theorem rows058 : run test 276944 8 = true := by decide +kernel
/-- Rows 276952 to 276959. -/
theorem rows059 : run test 276952 8 = true := by decide +kernel
/-- Rows 276960 to 276967. -/
theorem rows060 : run test 276960 8 = true := by decide +kernel
/-- Rows 276968 to 276975. -/
theorem rows061 : run test 276968 8 = true := by decide +kernel
/-- Rows 276976 to 276983. -/
theorem rows062 : run test 276976 8 = true := by decide +kernel
/-- Rows 276984 to 276991. -/
theorem rows063 : run test 276984 8 = true := by decide +kernel
/-- Rows 276992 to 276999. -/
theorem rows064 : run test 276992 8 = true := by decide +kernel
/-- Rows 277000 to 277007. -/
theorem rows065 : run test 277000 8 = true := by decide +kernel
/-- Rows 277008 to 277015. -/
theorem rows066 : run test 277008 8 = true := by decide +kernel
/-- Rows 277016 to 277023. -/
theorem rows067 : run test 277016 8 = true := by decide +kernel
/-- Rows 277024 to 277031. -/
theorem rows068 : run test 277024 8 = true := by decide +kernel
/-- Rows 277032 to 277039. -/
theorem rows069 : run test 277032 8 = true := by decide +kernel
/-- Rows 277040 to 277047. -/
theorem rows070 : run test 277040 8 = true := by decide +kernel
/-- Rows 277048 to 277055. -/
theorem rows071 : run test 277048 8 = true := by decide +kernel
/-- Rows 277056 to 277063. -/
theorem rows072 : run test 277056 8 = true := by decide +kernel
/-- Rows 277064 to 277071. -/
theorem rows073 : run test 277064 8 = true := by decide +kernel
/-- Rows 277072 to 277079. -/
theorem rows074 : run test 277072 8 = true := by decide +kernel
/-- Rows 277080 to 277087. -/
theorem rows075 : run test 277080 8 = true := by decide +kernel
/-- Rows 277088 to 277095. -/
theorem rows076 : run test 277088 8 = true := by decide +kernel
/-- Rows 277096 to 277103. -/
theorem rows077 : run test 277096 8 = true := by decide +kernel
/-- Rows 277104 to 277111. -/
theorem rows078 : run test 277104 8 = true := by decide +kernel
/-- Rows 277112 to 277119. -/
theorem rows079 : run test 277112 8 = true := by decide +kernel
/-- Rows 277120 to 277127. -/
theorem rows080 : run test 277120 8 = true := by decide +kernel
/-- Rows 277128 to 277135. -/
theorem rows081 : run test 277128 8 = true := by decide +kernel
/-- Rows 277136 to 277143. -/
theorem rows082 : run test 277136 8 = true := by decide +kernel
/-- Rows 277144 to 277151. -/
theorem rows083 : run test 277144 8 = true := by decide +kernel
/-- Rows 277152 to 277159. -/
theorem rows084 : run test 277152 8 = true := by decide +kernel
/-- Rows 277160 to 277167. -/
theorem rows085 : run test 277160 8 = true := by decide +kernel
/-- Rows 277168 to 277175. -/
theorem rows086 : run test 277168 8 = true := by decide +kernel
/-- Rows 277176 to 277183. -/
theorem rows087 : run test 277176 8 = true := by decide +kernel
/-- Rows 277184 to 277191. -/
theorem rows088 : run test 277184 8 = true := by decide +kernel
/-- Rows 277192 to 277199. -/
theorem rows089 : run test 277192 8 = true := by decide +kernel
/-- Rows 277200 to 277207. -/
theorem rows090 : run test 277200 8 = true := by decide +kernel
/-- Rows 277208 to 277215. -/
theorem rows091 : run test 277208 8 = true := by decide +kernel
/-- Rows 277216 to 277223. -/
theorem rows092 : run test 277216 8 = true := by decide +kernel
/-- Rows 277224 to 277231. -/
theorem rows093 : run test 277224 8 = true := by decide +kernel
/-- Rows 277232 to 277239. -/
theorem rows094 : run test 277232 8 = true := by decide +kernel
/-- Rows 277240 to 277247. -/
theorem rows095 : run test 277240 8 = true := by decide +kernel
/-- Rows 277248 to 277255. -/
theorem rows096 : run test 277248 8 = true := by decide +kernel
/-- Rows 277256 to 277263. -/
theorem rows097 : run test 277256 8 = true := by decide +kernel
/-- Rows 277264 to 277271. -/
theorem rows098 : run test 277264 8 = true := by decide +kernel
/-- Rows 277272 to 277279. -/
theorem rows099 : run test 277272 8 = true := by decide +kernel
/-- Rows 277280 to 277287. -/
theorem rows100 : run test 277280 8 = true := by decide +kernel
/-- Rows 277288 to 277295. -/
theorem rows101 : run test 277288 8 = true := by decide +kernel
/-- Rows 277296 to 277303. -/
theorem rows102 : run test 277296 8 = true := by decide +kernel
/-- Rows 277304 to 277311. -/
theorem rows103 : run test 277304 8 = true := by decide +kernel
/-- Rows 277312 to 277319. -/
theorem rows104 : run test 277312 8 = true := by decide +kernel
/-- Rows 277320 to 277327. -/
theorem rows105 : run test 277320 8 = true := by decide +kernel
/-- Rows 277328 to 277335. -/
theorem rows106 : run test 277328 8 = true := by decide +kernel
/-- Rows 277336 to 277343. -/
theorem rows107 : run test 277336 8 = true := by decide +kernel
/-- Rows 277344 to 277351. -/
theorem rows108 : run test 277344 8 = true := by decide +kernel
/-- Rows 277352 to 277359. -/
theorem rows109 : run test 277352 8 = true := by decide +kernel
/-- Rows 277360 to 277367. -/
theorem rows110 : run test 277360 8 = true := by decide +kernel
/-- Rows 277368 to 277375. -/
theorem rows111 : run test 277368 8 = true := by decide +kernel
/-- Rows 277376 to 277383. -/
theorem rows112 : run test 277376 8 = true := by decide +kernel
/-- Rows 277384 to 277391. -/
theorem rows113 : run test 277384 8 = true := by decide +kernel
/-- Rows 277392 to 277399. -/
theorem rows114 : run test 277392 8 = true := by decide +kernel
/-- Rows 277400 to 277407. -/
theorem rows115 : run test 277400 8 = true := by decide +kernel
/-- Rows 277408 to 277415. -/
theorem rows116 : run test 277408 8 = true := by decide +kernel
/-- Rows 277416 to 277423. -/
theorem rows117 : run test 277416 8 = true := by decide +kernel
/-- Rows 277424 to 277431. -/
theorem rows118 : run test 277424 8 = true := by decide +kernel
/-- Rows 277432 to 277439. -/
theorem rows119 : run test 277432 8 = true := by decide +kernel
/-- Rows 277440 to 277447. -/
theorem rows120 : run test 277440 8 = true := by decide +kernel
/-- Rows 277448 to 277455. -/
theorem rows121 : run test 277448 8 = true := by decide +kernel
/-- Rows 277456 to 277463. -/
theorem rows122 : run test 277456 8 = true := by decide +kernel
/-- Rows 277464 to 277471. -/
theorem rows123 : run test 277464 8 = true := by decide +kernel
/-- Rows 277472 to 277479. -/
theorem rows124 : run test 277472 8 = true := by decide +kernel
/-- Rows 277480 to 277487. -/
theorem rows125 : run test 277480 8 = true := by decide +kernel
/-- Rows 277488 to 277495. -/
theorem rows126 : run test 277488 8 = true := by decide +kernel
/-- Rows 277496 to 277503. -/
theorem rows127 : run test 277496 8 = true := by decide +kernel

/-- Rows 276480 to 276607 pass. -/
theorem upto0016 : Upto test 276480 128 :=
  Upto.nil (p := test) (a := 276480) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 276480 to 276735 pass. -/
theorem upto0032 : Upto test 276480 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 276480 to 276863 pass. -/
theorem upto0048 : Upto test 276480 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 276480 to 276991 pass. -/
theorem upto0064 : Upto test 276480 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 276480 to 277119 pass. -/
theorem upto0080 : Upto test 276480 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 276480 to 277247 pass. -/
theorem upto0096 : Upto test 276480 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 276480 to 277375 pass. -/
theorem upto0112 : Upto test 276480 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 276480 to 277503 pass. -/
theorem rows : Upto test 276480 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part270
