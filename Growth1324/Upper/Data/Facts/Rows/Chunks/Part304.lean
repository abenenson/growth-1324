import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part157
import Growth1324.Upper.Data.Rows.Outputs.Part158
import Growth1324.Upper.Data.Rows.Outputs.Part164
import Growth1324.Upper.Data.Rows.Outputs.Part165
import Growth1324.Upper.Data.Rows.Outputs.Part178
import Growth1324.Upper.Data.Rows.Outputs.Part179
import Growth1324.Upper.Data.Rows.Outputs.Part181
import Growth1324.Upper.Data.Rows.Outputs.Part182

/-! Rows 311296 to 312319 of the row test, window 304 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part304` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part304
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[961,963,964,965,966,968,971,972,1043,1044,1045,1046,1171,1172,1173,
    1183,1184,1203,1204,1205,1215,1216,1217,1218,1219],[304],[120,121,130,146,147,148,150,151,152],[12289,12290,12291,
    12292,12293,12294,12295,12296,12302,12303,12304,12305,12306,12307,12308,12309,12316,12317,12318,12319,12320,12321,
    12322,12329,12330,12331,12332,12333,12334,12335,12336,12342,12343,12344,12345,12346,12347,12348,12349,12362,12363,
    12364,12365,12366,12367,12368,12800,12801,12802,12803,12804,12805,12806,12807,12808,12809,12810,12811,12812,12813,
    12814,12815,12816,12817,12818,12819,12820,12821,12822,12823,12824,12825,12826,12827,12828,12829,12830,12831,12832,
    12833,12834,12835,12836,12837,12838,12839,12840,12841,12842,12843,12844,12845,12846,12847,12848,12849,12850,12851,
    12852,12853,12854,12855,12856,12857,12858,12859,12860,12861,12862,12863,12864,12865,12866,12867,12868,12869,12870,
    12871,12872,12873,12874,12875,12876,12877,12878,12879,12880,12881,12882,12883,12884,12885,12886,12887,12888,13941,
    13942,13943,13944,13945,13946,13947,13948,13949,13950,13952,14014,14015,14016,14017,14018,14019,14020,14021,14022,
    14023,14024,14025,14026,14027,14028,14151,14153,14154,14156,14158,14224,14225,14226,14227,14228,14229,14230,14231,
    14232,14233,14234,14235,14236,14237,14238,14239,14240,14241,14242,14243,14244,14245,14246,14247,14248,14249],[130,
    146,147,148,152],[842,843,844,845,846,847,848,849,973,974,981,982,983,984],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1171 (.fork 971 (.fork 965 (.fork 963 (.fork 961 (.one 961 Edges.chunk00961) (.one 963
    Edges.chunk00963)) (.fork 964 (.one 964 Edges.chunk00964) (.one 965 Edges.chunk00965))) (.fork 968 (.fork 966
    (.one 966 Edges.chunk00966) (.one 968 Edges.chunk00968)) (.one 971 Edges.chunk00971))) (.fork 1044 (.fork 1043
    (.fork 972 (.one 972 Edges.chunk00972) (.one 1043 Edges.chunk01043)) (.one 1044 Edges.chunk01044)) (.fork 1046
    (.fork 1045 (.one 1045 Edges.chunk01045) (.one 1046 Edges.chunk01046)) (.one 1171 Edges.chunk01171))))
    (.fork 1204 (.fork 1183 (.fork 1173 (.fork 1172 (.one 1172 Edges.chunk01172) (.one 1173 Edges.chunk01173))
    (.one 1183 Edges.chunk01183)) (.fork 1203 (.fork 1184 (.one 1184 Edges.chunk01184) (.one 1203 Edges.chunk01203))
    (.one 1204 Edges.chunk01204))) (.fork 1216 (.fork 1215 (.fork 1205 (.one 1205 Edges.chunk01205) (.one 1215
    Edges.chunk01215)) (.one 1216 Edges.chunk01216)) (.fork 1218 (.fork 1217 (.one 1217 Edges.chunk01217) (.one 1218
    Edges.chunk01218)) (.one 1219 Edges.chunk01219)))))
  gauge := ChunkTree.get (.one 304 Gauges.chunk00304)
  start := ChunkTree.get (.fork 147 (.fork 130 (.fork 121 (.fork 120 (.one 120 OutputStarts.chunk00120) (.one 121
    OutputStarts.chunk00121)) (.one 130 OutputStarts.chunk00130)) (.fork 146 (.one 146 OutputStarts.chunk00146)
    (.one 147 OutputStarts.chunk00147))) (.fork 150 (.fork 148 (.one 148 OutputStarts.chunk00148) (.one 150
    OutputStarts.chunk00150)) (.fork 151 (.one 151 OutputStarts.chunk00151) (.one 152 OutputStarts.chunk00152))))
  out := ChunkTree.get (.fork 12849 (.fork 12801 (.fork 12329 (.fork 12305 (.fork 12294 (.fork 12291 (.fork 12290
    (.fork 12289 (.one 12289 Outputs.chunk12289) (.one 12290 Outputs.chunk12290)) (.one 12291 Outputs.chunk12291))
    (.fork 12293 (.fork 12292 (.one 12292 Outputs.chunk12292) (.one 12293 Outputs.chunk12293)) (.one 12294
    Outputs.chunk12294))) (.fork 12302 (.fork 12296 (.fork 12295 (.one 12295 Outputs.chunk12295) (.one 12296
    Outputs.chunk12296)) (.one 12302 Outputs.chunk12302)) (.fork 12304 (.fork 12303 (.one 12303 Outputs.chunk12303)
    (.one 12304 Outputs.chunk12304)) (.one 12305 Outputs.chunk12305)))) (.fork 12317 (.fork 12308 (.fork 12307
    (.fork 12306 (.one 12306 Outputs.chunk12306) (.one 12307 Outputs.chunk12307)) (.one 12308 Outputs.chunk12308))
    (.fork 12316 (.fork 12309 (.one 12309 Outputs.chunk12309) (.one 12316 Outputs.chunk12316)) (.one 12317
    Outputs.chunk12317))) (.fork 12320 (.fork 12319 (.fork 12318 (.one 12318 Outputs.chunk12318) (.one 12319
    Outputs.chunk12319)) (.one 12320 Outputs.chunk12320)) (.fork 12322 (.fork 12321 (.one 12321 Outputs.chunk12321)
    (.one 12322 Outputs.chunk12322)) (.one 12329 Outputs.chunk12329))))) (.fork 12346 (.fork 12335 (.fork 12332
    (.fork 12331 (.fork 12330 (.one 12330 Outputs.chunk12330) (.one 12331 Outputs.chunk12331)) (.one 12332
    Outputs.chunk12332)) (.fork 12334 (.fork 12333 (.one 12333 Outputs.chunk12333) (.one 12334 Outputs.chunk12334))
    (.one 12335 Outputs.chunk12335))) (.fork 12343 (.fork 12342 (.fork 12336 (.one 12336 Outputs.chunk12336)
    (.one 12342 Outputs.chunk12342)) (.one 12343 Outputs.chunk12343)) (.fork 12345 (.fork 12344 (.one 12344
    Outputs.chunk12344) (.one 12345 Outputs.chunk12345)) (.one 12346 Outputs.chunk12346)))) (.fork 12364 (.fork 12349
    (.fork 12348 (.fork 12347 (.one 12347 Outputs.chunk12347) (.one 12348 Outputs.chunk12348)) (.one 12349
    Outputs.chunk12349)) (.fork 12363 (.fork 12362 (.one 12362 Outputs.chunk12362) (.one 12363 Outputs.chunk12363))
    (.one 12364 Outputs.chunk12364))) (.fork 12367 (.fork 12366 (.fork 12365 (.one 12365 Outputs.chunk12365)
    (.one 12366 Outputs.chunk12366)) (.one 12367 Outputs.chunk12367)) (.fork 12800 (.fork 12368 (.one 12368
    Outputs.chunk12368) (.one 12800 Outputs.chunk12800)) (.one 12801 Outputs.chunk12801)))))) (.fork 12825
    (.fork 12813 (.fork 12807 (.fork 12804 (.fork 12803 (.fork 12802 (.one 12802 Outputs.chunk12802) (.one 12803
    Outputs.chunk12803)) (.one 12804 Outputs.chunk12804)) (.fork 12806 (.fork 12805 (.one 12805 Outputs.chunk12805)
    (.one 12806 Outputs.chunk12806)) (.one 12807 Outputs.chunk12807))) (.fork 12810 (.fork 12809 (.fork 12808
    (.one 12808 Outputs.chunk12808) (.one 12809 Outputs.chunk12809)) (.one 12810 Outputs.chunk12810)) (.fork 12812
    (.fork 12811 (.one 12811 Outputs.chunk12811) (.one 12812 Outputs.chunk12812)) (.one 12813 Outputs.chunk12813))))
    (.fork 12819 (.fork 12816 (.fork 12815 (.fork 12814 (.one 12814 Outputs.chunk12814) (.one 12815
    Outputs.chunk12815)) (.one 12816 Outputs.chunk12816)) (.fork 12818 (.fork 12817 (.one 12817 Outputs.chunk12817)
    (.one 12818 Outputs.chunk12818)) (.one 12819 Outputs.chunk12819))) (.fork 12822 (.fork 12821 (.fork 12820
    (.one 12820 Outputs.chunk12820) (.one 12821 Outputs.chunk12821)) (.one 12822 Outputs.chunk12822)) (.fork 12824
    (.fork 12823 (.one 12823 Outputs.chunk12823) (.one 12824 Outputs.chunk12824)) (.one 12825 Outputs.chunk12825)))))
    (.fork 12837 (.fork 12831 (.fork 12828 (.fork 12827 (.fork 12826 (.one 12826 Outputs.chunk12826) (.one 12827
    Outputs.chunk12827)) (.one 12828 Outputs.chunk12828)) (.fork 12830 (.fork 12829 (.one 12829 Outputs.chunk12829)
    (.one 12830 Outputs.chunk12830)) (.one 12831 Outputs.chunk12831))) (.fork 12834 (.fork 12833 (.fork 12832
    (.one 12832 Outputs.chunk12832) (.one 12833 Outputs.chunk12833)) (.one 12834 Outputs.chunk12834)) (.fork 12836
    (.fork 12835 (.one 12835 Outputs.chunk12835) (.one 12836 Outputs.chunk12836)) (.one 12837 Outputs.chunk12837))))
    (.fork 12843 (.fork 12840 (.fork 12839 (.fork 12838 (.one 12838 Outputs.chunk12838) (.one 12839
    Outputs.chunk12839)) (.one 12840 Outputs.chunk12840)) (.fork 12842 (.fork 12841 (.one 12841 Outputs.chunk12841)
    (.one 12842 Outputs.chunk12842)) (.one 12843 Outputs.chunk12843))) (.fork 12846 (.fork 12845 (.fork 12844
    (.one 12844 Outputs.chunk12844) (.one 12845 Outputs.chunk12845)) (.one 12846 Outputs.chunk12846)) (.fork 12848
    (.fork 12847 (.one 12847 Outputs.chunk12847) (.one 12848 Outputs.chunk12848)) (.one 12849
    Outputs.chunk12849))))))) (.fork 13949 (.fork 12873 (.fork 12861 (.fork 12855 (.fork 12852 (.fork 12851
    (.fork 12850 (.one 12850 Outputs.chunk12850) (.one 12851 Outputs.chunk12851)) (.one 12852 Outputs.chunk12852))
    (.fork 12854 (.fork 12853 (.one 12853 Outputs.chunk12853) (.one 12854 Outputs.chunk12854)) (.one 12855
    Outputs.chunk12855))) (.fork 12858 (.fork 12857 (.fork 12856 (.one 12856 Outputs.chunk12856) (.one 12857
    Outputs.chunk12857)) (.one 12858 Outputs.chunk12858)) (.fork 12860 (.fork 12859 (.one 12859 Outputs.chunk12859)
    (.one 12860 Outputs.chunk12860)) (.one 12861 Outputs.chunk12861)))) (.fork 12867 (.fork 12864 (.fork 12863
    (.fork 12862 (.one 12862 Outputs.chunk12862) (.one 12863 Outputs.chunk12863)) (.one 12864 Outputs.chunk12864))
    (.fork 12866 (.fork 12865 (.one 12865 Outputs.chunk12865) (.one 12866 Outputs.chunk12866)) (.one 12867
    Outputs.chunk12867))) (.fork 12870 (.fork 12869 (.fork 12868 (.one 12868 Outputs.chunk12868) (.one 12869
    Outputs.chunk12869)) (.one 12870 Outputs.chunk12870)) (.fork 12872 (.fork 12871 (.one 12871 Outputs.chunk12871)
    (.one 12872 Outputs.chunk12872)) (.one 12873 Outputs.chunk12873))))) (.fork 12885 (.fork 12879 (.fork 12876
    (.fork 12875 (.fork 12874 (.one 12874 Outputs.chunk12874) (.one 12875 Outputs.chunk12875)) (.one 12876
    Outputs.chunk12876)) (.fork 12878 (.fork 12877 (.one 12877 Outputs.chunk12877) (.one 12878 Outputs.chunk12878))
    (.one 12879 Outputs.chunk12879))) (.fork 12882 (.fork 12881 (.fork 12880 (.one 12880 Outputs.chunk12880)
    (.one 12881 Outputs.chunk12881)) (.one 12882 Outputs.chunk12882)) (.fork 12884 (.fork 12883 (.one 12883
    Outputs.chunk12883) (.one 12884 Outputs.chunk12884)) (.one 12885 Outputs.chunk12885)))) (.fork 13943 (.fork 12888
    (.fork 12887 (.fork 12886 (.one 12886 Outputs.chunk12886) (.one 12887 Outputs.chunk12887)) (.one 12888
    Outputs.chunk12888)) (.fork 13942 (.fork 13941 (.one 13941 Outputs.chunk13941) (.one 13942 Outputs.chunk13942))
    (.one 13943 Outputs.chunk13943))) (.fork 13946 (.fork 13945 (.fork 13944 (.one 13944 Outputs.chunk13944)
    (.one 13945 Outputs.chunk13945)) (.one 13946 Outputs.chunk13946)) (.fork 13948 (.fork 13947 (.one 13947
    Outputs.chunk13947) (.one 13948 Outputs.chunk13948)) (.one 13949 Outputs.chunk13949)))))) (.fork 14225
    (.fork 14023 (.fork 14017 (.fork 14014 (.fork 13952 (.fork 13950 (.one 13950 Outputs.chunk13950) (.one 13952
    Outputs.chunk13952)) (.one 14014 Outputs.chunk14014)) (.fork 14016 (.fork 14015 (.one 14015 Outputs.chunk14015)
    (.one 14016 Outputs.chunk14016)) (.one 14017 Outputs.chunk14017))) (.fork 14020 (.fork 14019 (.fork 14018
    (.one 14018 Outputs.chunk14018) (.one 14019 Outputs.chunk14019)) (.one 14020 Outputs.chunk14020)) (.fork 14022
    (.fork 14021 (.one 14021 Outputs.chunk14021) (.one 14022 Outputs.chunk14022)) (.one 14023 Outputs.chunk14023))))
    (.fork 14151 (.fork 14026 (.fork 14025 (.fork 14024 (.one 14024 Outputs.chunk14024) (.one 14025
    Outputs.chunk14025)) (.one 14026 Outputs.chunk14026)) (.fork 14028 (.fork 14027 (.one 14027 Outputs.chunk14027)
    (.one 14028 Outputs.chunk14028)) (.one 14151 Outputs.chunk14151))) (.fork 14156 (.fork 14154 (.fork 14153
    (.one 14153 Outputs.chunk14153) (.one 14154 Outputs.chunk14154)) (.one 14156 Outputs.chunk14156)) (.fork 14224
    (.fork 14158 (.one 14158 Outputs.chunk14158) (.one 14224 Outputs.chunk14224)) (.one 14225 Outputs.chunk14225)))))
    (.fork 14237 (.fork 14231 (.fork 14228 (.fork 14227 (.fork 14226 (.one 14226 Outputs.chunk14226) (.one 14227
    Outputs.chunk14227)) (.one 14228 Outputs.chunk14228)) (.fork 14230 (.fork 14229 (.one 14229 Outputs.chunk14229)
    (.one 14230 Outputs.chunk14230)) (.one 14231 Outputs.chunk14231))) (.fork 14234 (.fork 14233 (.fork 14232
    (.one 14232 Outputs.chunk14232) (.one 14233 Outputs.chunk14233)) (.one 14234 Outputs.chunk14234)) (.fork 14236
    (.fork 14235 (.one 14235 Outputs.chunk14235) (.one 14236 Outputs.chunk14236)) (.one 14237 Outputs.chunk14237))))
    (.fork 14243 (.fork 14240 (.fork 14239 (.fork 14238 (.one 14238 Outputs.chunk14238) (.one 14239
    Outputs.chunk14239)) (.one 14240 Outputs.chunk14240)) (.fork 14242 (.fork 14241 (.one 14241 Outputs.chunk14241)
    (.one 14242 Outputs.chunk14242)) (.one 14243 Outputs.chunk14243))) (.fork 14246 (.fork 14245 (.fork 14244
    (.one 14244 Outputs.chunk14244) (.one 14245 Outputs.chunk14245)) (.one 14246 Outputs.chunk14246)) (.fork 14248
    (.fork 14247 (.one 14247 Outputs.chunk14247) (.one 14248 Outputs.chunk14248)) (.one 14249
    Outputs.chunk14249))))))))
  cstart := ChunkTree.get (.fork 147 (.fork 146 (.fork 130 (.one 130 CopyStarts.chunk00130) (.one 146
    CopyStarts.chunk00146)) (.one 147 CopyStarts.chunk00147)) (.fork 148 (.one 148 CopyStarts.chunk00148) (.one 152
    CopyStarts.chunk00152)))
  copy := ChunkTree.get (.fork 848 (.fork 845 (.fork 843 (.fork 842 (.one 842 Copies.chunk00842) (.one 843
    Copies.chunk00843)) (.fork 844 (.one 844 Copies.chunk00844) (.one 845 Copies.chunk00845))) (.fork 847 (.fork 846
    (.one 846 Copies.chunk00846) (.one 847 Copies.chunk00847)) (.one 848 Copies.chunk00848))) (.fork 981 (.fork 973
    (.fork 849 (.one 849 Copies.chunk00849) (.one 973 Copies.chunk00973)) (.fork 974 (.one 974 Copies.chunk00974)
    (.one 981 Copies.chunk00981))) (.fork 983 (.fork 982 (.one 982 Copies.chunk00982) (.one 983 Copies.chunk00983))
    (.one 984 Copies.chunk00984))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 311296 to 311303. -/
theorem rows000 : run test 311296 8 = true := by decide +kernel
/-- Rows 311304 to 311311. -/
theorem rows001 : run test 311304 8 = true := by decide +kernel
/-- Rows 311312 to 311319. -/
theorem rows002 : run test 311312 8 = true := by decide +kernel
/-- Rows 311320 to 311327. -/
theorem rows003 : run test 311320 8 = true := by decide +kernel
/-- Rows 311328 to 311335. -/
theorem rows004 : run test 311328 8 = true := by decide +kernel
/-- Rows 311336 to 311343. -/
theorem rows005 : run test 311336 8 = true := by decide +kernel
/-- Rows 311344 to 311351. -/
theorem rows006 : run test 311344 8 = true := by decide +kernel
/-- Rows 311352 to 311359. -/
theorem rows007 : run test 311352 8 = true := by decide +kernel
/-- Rows 311360 to 311367. -/
theorem rows008 : run test 311360 8 = true := by decide +kernel
/-- Rows 311368 to 311375. -/
theorem rows009 : run test 311368 8 = true := by decide +kernel
/-- Rows 311376 to 311383. -/
theorem rows010 : run test 311376 8 = true := by decide +kernel
/-- Rows 311384 to 311391. -/
theorem rows011 : run test 311384 8 = true := by decide +kernel
/-- Rows 311392 to 311399. -/
theorem rows012 : run test 311392 8 = true := by decide +kernel
/-- Rows 311400 to 311407. -/
theorem rows013 : run test 311400 8 = true := by decide +kernel
/-- Rows 311408 to 311415. -/
theorem rows014 : run test 311408 8 = true := by decide +kernel
/-- Rows 311416 to 311423. -/
theorem rows015 : run test 311416 8 = true := by decide +kernel
/-- Rows 311424 to 311431. -/
theorem rows016 : run test 311424 8 = true := by decide +kernel
/-- Rows 311432 to 311439. -/
theorem rows017 : run test 311432 8 = true := by decide +kernel
/-- Rows 311440 to 311447. -/
theorem rows018 : run test 311440 8 = true := by decide +kernel
/-- Rows 311448 to 311455. -/
theorem rows019 : run test 311448 8 = true := by decide +kernel
/-- Rows 311456 to 311463. -/
theorem rows020 : run test 311456 8 = true := by decide +kernel
/-- Rows 311464 to 311471. -/
theorem rows021 : run test 311464 8 = true := by decide +kernel
/-- Rows 311472 to 311479. -/
theorem rows022 : run test 311472 8 = true := by decide +kernel
/-- Rows 311480 to 311487. -/
theorem rows023 : run test 311480 8 = true := by decide +kernel
/-- Rows 311488 to 311495. -/
theorem rows024 : run test 311488 8 = true := by decide +kernel
/-- Rows 311496 to 311503. -/
theorem rows025 : run test 311496 8 = true := by decide +kernel
/-- Rows 311504 to 311511. -/
theorem rows026 : run test 311504 8 = true := by decide +kernel
/-- Rows 311512 to 311519. -/
theorem rows027 : run test 311512 8 = true := by decide +kernel
/-- Rows 311520 to 311527. -/
theorem rows028 : run test 311520 8 = true := by decide +kernel
/-- Rows 311528 to 311535. -/
theorem rows029 : run test 311528 8 = true := by decide +kernel
/-- Rows 311536 to 311543. -/
theorem rows030 : run test 311536 8 = true := by decide +kernel
/-- Rows 311544 to 311551. -/
theorem rows031 : run test 311544 8 = true := by decide +kernel
/-- Rows 311552 to 311559. -/
theorem rows032 : run test 311552 8 = true := by decide +kernel
/-- Rows 311560 to 311567. -/
theorem rows033 : run test 311560 8 = true := by decide +kernel
/-- Rows 311568 to 311575. -/
theorem rows034 : run test 311568 8 = true := by decide +kernel
/-- Rows 311576 to 311583. -/
theorem rows035 : run test 311576 8 = true := by decide +kernel
/-- Rows 311584 to 311591. -/
theorem rows036 : run test 311584 8 = true := by decide +kernel
/-- Rows 311592 to 311599. -/
theorem rows037 : run test 311592 8 = true := by decide +kernel
/-- Rows 311600 to 311607. -/
theorem rows038 : run test 311600 8 = true := by decide +kernel
/-- Rows 311608 to 311615. -/
theorem rows039 : run test 311608 8 = true := by decide +kernel
/-- Rows 311616 to 311623. -/
theorem rows040 : run test 311616 8 = true := by decide +kernel
/-- Rows 311624 to 311631. -/
theorem rows041 : run test 311624 8 = true := by decide +kernel
/-- Rows 311632 to 311639. -/
theorem rows042 : run test 311632 8 = true := by decide +kernel
/-- Rows 311640 to 311647. -/
theorem rows043 : run test 311640 8 = true := by decide +kernel
/-- Rows 311648 to 311655. -/
theorem rows044 : run test 311648 8 = true := by decide +kernel
/-- Rows 311656 to 311663. -/
theorem rows045 : run test 311656 8 = true := by decide +kernel
/-- Rows 311664 to 311671. -/
theorem rows046 : run test 311664 8 = true := by decide +kernel
/-- Rows 311672 to 311679. -/
theorem rows047 : run test 311672 8 = true := by decide +kernel
/-- Rows 311680 to 311687. -/
theorem rows048 : run test 311680 8 = true := by decide +kernel
/-- Rows 311688 to 311695. -/
theorem rows049 : run test 311688 8 = true := by decide +kernel
/-- Rows 311696 to 311703. -/
theorem rows050 : run test 311696 8 = true := by decide +kernel
/-- Rows 311704 to 311711. -/
theorem rows051 : run test 311704 8 = true := by decide +kernel
/-- Rows 311712 to 311719. -/
theorem rows052 : run test 311712 8 = true := by decide +kernel
/-- Rows 311720 to 311727. -/
theorem rows053 : run test 311720 8 = true := by decide +kernel
/-- Rows 311728 to 311735. -/
theorem rows054 : run test 311728 8 = true := by decide +kernel
/-- Rows 311736 to 311743. -/
theorem rows055 : run test 311736 8 = true := by decide +kernel
/-- Rows 311744 to 311751. -/
theorem rows056 : run test 311744 8 = true := by decide +kernel
/-- Rows 311752 to 311759. -/
theorem rows057 : run test 311752 8 = true := by decide +kernel
/-- Rows 311760 to 311767. -/
theorem rows058 : run test 311760 8 = true := by decide +kernel
/-- Rows 311768 to 311775. -/
theorem rows059 : run test 311768 8 = true := by decide +kernel
/-- Rows 311776 to 311783. -/
theorem rows060 : run test 311776 8 = true := by decide +kernel
/-- Rows 311784 to 311791. -/
theorem rows061 : run test 311784 8 = true := by decide +kernel
/-- Rows 311792 to 311799. -/
theorem rows062 : run test 311792 8 = true := by decide +kernel
/-- Rows 311800 to 311807. -/
theorem rows063 : run test 311800 8 = true := by decide +kernel
/-- Rows 311808 to 311815. -/
theorem rows064 : run test 311808 8 = true := by decide +kernel
/-- Rows 311816 to 311823. -/
theorem rows065 : run test 311816 8 = true := by decide +kernel
/-- Rows 311824 to 311831. -/
theorem rows066 : run test 311824 8 = true := by decide +kernel
/-- Rows 311832 to 311839. -/
theorem rows067 : run test 311832 8 = true := by decide +kernel
/-- Rows 311840 to 311847. -/
theorem rows068 : run test 311840 8 = true := by decide +kernel
/-- Rows 311848 to 311855. -/
theorem rows069 : run test 311848 8 = true := by decide +kernel
/-- Rows 311856 to 311863. -/
theorem rows070 : run test 311856 8 = true := by decide +kernel
/-- Rows 311864 to 311871. -/
theorem rows071 : run test 311864 8 = true := by decide +kernel
/-- Rows 311872 to 311879. -/
theorem rows072 : run test 311872 8 = true := by decide +kernel
/-- Rows 311880 to 311887. -/
theorem rows073 : run test 311880 8 = true := by decide +kernel
/-- Rows 311888 to 311895. -/
theorem rows074 : run test 311888 8 = true := by decide +kernel
/-- Rows 311896 to 311903. -/
theorem rows075 : run test 311896 8 = true := by decide +kernel
/-- Rows 311904 to 311911. -/
theorem rows076 : run test 311904 8 = true := by decide +kernel
/-- Rows 311912 to 311919. -/
theorem rows077 : run test 311912 8 = true := by decide +kernel
/-- Rows 311920 to 311927. -/
theorem rows078 : run test 311920 8 = true := by decide +kernel
/-- Rows 311928 to 311935. -/
theorem rows079 : run test 311928 8 = true := by decide +kernel
/-- Rows 311936 to 311943. -/
theorem rows080 : run test 311936 8 = true := by decide +kernel
/-- Rows 311944 to 311951. -/
theorem rows081 : run test 311944 8 = true := by decide +kernel
/-- Rows 311952 to 311959. -/
theorem rows082 : run test 311952 8 = true := by decide +kernel
/-- Rows 311960 to 311967. -/
theorem rows083 : run test 311960 8 = true := by decide +kernel
/-- Rows 311968 to 311975. -/
theorem rows084 : run test 311968 8 = true := by decide +kernel
/-- Rows 311976 to 311983. -/
theorem rows085 : run test 311976 8 = true := by decide +kernel
/-- Rows 311984 to 311991. -/
theorem rows086 : run test 311984 8 = true := by decide +kernel
/-- Rows 311992 to 311999. -/
theorem rows087 : run test 311992 8 = true := by decide +kernel
/-- Rows 312000 to 312007. -/
theorem rows088 : run test 312000 8 = true := by decide +kernel
/-- Rows 312008 to 312015. -/
theorem rows089 : run test 312008 8 = true := by decide +kernel
/-- Rows 312016 to 312023. -/
theorem rows090 : run test 312016 8 = true := by decide +kernel
/-- Rows 312024 to 312031. -/
theorem rows091 : run test 312024 8 = true := by decide +kernel
/-- Rows 312032 to 312039. -/
theorem rows092 : run test 312032 8 = true := by decide +kernel
/-- Rows 312040 to 312047. -/
theorem rows093 : run test 312040 8 = true := by decide +kernel
/-- Rows 312048 to 312055. -/
theorem rows094 : run test 312048 8 = true := by decide +kernel
/-- Rows 312056 to 312063. -/
theorem rows095 : run test 312056 8 = true := by decide +kernel
/-- Rows 312064 to 312071. -/
theorem rows096 : run test 312064 8 = true := by decide +kernel
/-- Rows 312072 to 312079. -/
theorem rows097 : run test 312072 8 = true := by decide +kernel
/-- Rows 312080 to 312087. -/
theorem rows098 : run test 312080 8 = true := by decide +kernel
/-- Rows 312088 to 312095. -/
theorem rows099 : run test 312088 8 = true := by decide +kernel
/-- Rows 312096 to 312103. -/
theorem rows100 : run test 312096 8 = true := by decide +kernel
/-- Rows 312104 to 312111. -/
theorem rows101 : run test 312104 8 = true := by decide +kernel
/-- Rows 312112 to 312119. -/
theorem rows102 : run test 312112 8 = true := by decide +kernel
/-- Rows 312120 to 312127. -/
theorem rows103 : run test 312120 8 = true := by decide +kernel
/-- Rows 312128 to 312135. -/
theorem rows104 : run test 312128 8 = true := by decide +kernel
/-- Rows 312136 to 312143. -/
theorem rows105 : run test 312136 8 = true := by decide +kernel
/-- Rows 312144 to 312151. -/
theorem rows106 : run test 312144 8 = true := by decide +kernel
/-- Rows 312152 to 312159. -/
theorem rows107 : run test 312152 8 = true := by decide +kernel
/-- Rows 312160 to 312167. -/
theorem rows108 : run test 312160 8 = true := by decide +kernel
/-- Rows 312168 to 312175. -/
theorem rows109 : run test 312168 8 = true := by decide +kernel
/-- Rows 312176 to 312183. -/
theorem rows110 : run test 312176 8 = true := by decide +kernel
/-- Rows 312184 to 312191. -/
theorem rows111 : run test 312184 8 = true := by decide +kernel
/-- Rows 312192 to 312199. -/
theorem rows112 : run test 312192 8 = true := by decide +kernel
/-- Rows 312200 to 312207. -/
theorem rows113 : run test 312200 8 = true := by decide +kernel
/-- Rows 312208 to 312215. -/
theorem rows114 : run test 312208 8 = true := by decide +kernel
/-- Rows 312216 to 312223. -/
theorem rows115 : run test 312216 8 = true := by decide +kernel
/-- Rows 312224 to 312231. -/
theorem rows116 : run test 312224 8 = true := by decide +kernel
/-- Rows 312232 to 312239. -/
theorem rows117 : run test 312232 8 = true := by decide +kernel
/-- Rows 312240 to 312247. -/
theorem rows118 : run test 312240 8 = true := by decide +kernel
/-- Rows 312248 to 312255. -/
theorem rows119 : run test 312248 8 = true := by decide +kernel
/-- Rows 312256 to 312263. -/
theorem rows120 : run test 312256 8 = true := by decide +kernel
/-- Rows 312264 to 312271. -/
theorem rows121 : run test 312264 8 = true := by decide +kernel
/-- Rows 312272 to 312279. -/
theorem rows122 : run test 312272 8 = true := by decide +kernel
/-- Rows 312280 to 312287. -/
theorem rows123 : run test 312280 8 = true := by decide +kernel
/-- Rows 312288 to 312295. -/
theorem rows124 : run test 312288 8 = true := by decide +kernel
/-- Rows 312296 to 312303. -/
theorem rows125 : run test 312296 8 = true := by decide +kernel
/-- Rows 312304 to 312311. -/
theorem rows126 : run test 312304 8 = true := by decide +kernel
/-- Rows 312312 to 312319. -/
theorem rows127 : run test 312312 8 = true := by decide +kernel

/-- Rows 311296 to 311423 pass. -/
theorem upto0016 : Upto test 311296 128 :=
  Upto.nil (p := test) (a := 311296) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 311296 to 311551 pass. -/
theorem upto0032 : Upto test 311296 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 311296 to 311679 pass. -/
theorem upto0048 : Upto test 311296 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 311296 to 311807 pass. -/
theorem upto0064 : Upto test 311296 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 311296 to 311935 pass. -/
theorem upto0080 : Upto test 311296 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 311296 to 312063 pass. -/
theorem upto0096 : Upto test 311296 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 311296 to 312191 pass. -/
theorem upto0112 : Upto test 311296 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 311296 to 312319 pass. -/
theorem rows : Upto test 311296 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part304
