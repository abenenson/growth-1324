import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part155
import Growth1324.Upper.Data.Rows.Outputs.Part156
import Growth1324.Upper.Data.Rows.Outputs.Part157
import Growth1324.Upper.Data.Rows.Outputs.Part163
import Growth1324.Upper.Data.Rows.Outputs.Part164
import Growth1324.Upper.Data.Rows.Outputs.Part166
import Growth1324.Upper.Data.Rows.Outputs.Part167
import Growth1324.Upper.Data.Rows.Outputs.Part168

/-! Rows 275456 to 276479 of the row test, window 269 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part269` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part269
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[937,939,941,944,946,947,948,951,953,960,961,963,1042,1043,1044,1066,
    1071,1072,1073,1075,1076,1077,1078,1079],[269],[117,118,119,120,130,133,134,135],[12108,12109,12110,12111,12112,
    12113,12114,12115,12121,12122,12123,12124,12125,12126,12127,12128,12135,12136,12137,12138,12139,12140,12141,12142,
    12154,12155,12156,12157,12158,12159,12160,12161,12168,12169,12170,12171,12172,12173,12174,12175,12181,12182,12183,
    12184,12185,12186,12187,12188,12201,12202,12203,12204,12205,12206,12207,12208,12214,12215,12216,12217,12218,12219,
    12220,12221,12285,12286,12287,12289,12290,12291,12292,12293,12294,12295,12296,12302,12303,12304,12305,12306,12307,
    12789,12790,12791,12792,12793,12794,12795,12796,12797,12798,12799,12800,12801,12802,12803,12804,12805,12806,12807,
    12808,12809,12810,12811,12812,12813,12814,12815,12816,12817,12818,12819,12820,12821,12822,12823,12824,12825,12826,
    12827,12828,12829,12830,12831,12832,12833,12834,12835,12836,12837,12838,12839,12840,12841,12842,12843,12844,12845,
    12846,13025,13059,13061,13063,13066,13068,13070,13072,13074,13087,13088,13089,13090,13091,13092,13093,13094,13095,
    13096,13097,13098,13099,13100,13101,13102,13103,13104,13105,13106,13107,13108,13109,13110],[117,118,119,120,130,
    134,135],[827,828,829,833,834,840,841,842,843,844,845],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 963 (.fork 947 (.fork 941 (.fork 939 (.fork 937 (.one 937 Edges.chunk00937) (.one 939
    Edges.chunk00939)) (.one 941 Edges.chunk00941)) (.fork 946 (.fork 944 (.one 944 Edges.chunk00944) (.one 946
    Edges.chunk00946)) (.one 947 Edges.chunk00947))) (.fork 953 (.fork 951 (.fork 948 (.one 948 Edges.chunk00948)
    (.one 951 Edges.chunk00951)) (.one 953 Edges.chunk00953)) (.fork 961 (.fork 960 (.one 960 Edges.chunk00960)
    (.one 961 Edges.chunk00961)) (.one 963 Edges.chunk00963)))) (.fork 1072 (.fork 1044 (.fork 1043 (.fork 1042
    (.one 1042 Edges.chunk01042) (.one 1043 Edges.chunk01043)) (.one 1044 Edges.chunk01044)) (.fork 1071 (.fork 1066
    (.one 1066 Edges.chunk01066) (.one 1071 Edges.chunk01071)) (.one 1072 Edges.chunk01072))) (.fork 1076 (.fork 1075
    (.fork 1073 (.one 1073 Edges.chunk01073) (.one 1075 Edges.chunk01075)) (.one 1076 Edges.chunk01076)) (.fork 1078
    (.fork 1077 (.one 1077 Edges.chunk01077) (.one 1078 Edges.chunk01078)) (.one 1079 Edges.chunk01079)))))
  gauge := ChunkTree.get (.one 269 Gauges.chunk00269)
  start := ChunkTree.get (.fork 120 (.fork 118 (.fork 117 (.one 117 OutputStarts.chunk00117) (.one 118
    OutputStarts.chunk00118)) (.fork 119 (.one 119 OutputStarts.chunk00119) (.one 120 OutputStarts.chunk00120)))
    (.fork 133 (.fork 130 (.one 130 OutputStarts.chunk00130) (.one 133 OutputStarts.chunk00133)) (.fork 134 (.one 134
    OutputStarts.chunk00134) (.one 135 OutputStarts.chunk00135))))
  out := ChunkTree.get (.fork 12793 (.fork 12183 (.fork 12140 (.fork 12123 (.fork 12113 (.fork 12110 (.fork 12109
    (.fork 12108 (.one 12108 Outputs.chunk12108) (.one 12109 Outputs.chunk12109)) (.one 12110 Outputs.chunk12110))
    (.fork 12112 (.fork 12111 (.one 12111 Outputs.chunk12111) (.one 12112 Outputs.chunk12112)) (.one 12113
    Outputs.chunk12113))) (.fork 12121 (.fork 12115 (.fork 12114 (.one 12114 Outputs.chunk12114) (.one 12115
    Outputs.chunk12115)) (.one 12121 Outputs.chunk12121)) (.fork 12122 (.one 12122 Outputs.chunk12122) (.one 12123
    Outputs.chunk12123)))) (.fork 12135 (.fork 12126 (.fork 12125 (.fork 12124 (.one 12124 Outputs.chunk12124)
    (.one 12125 Outputs.chunk12125)) (.one 12126 Outputs.chunk12126)) (.fork 12128 (.fork 12127 (.one 12127
    Outputs.chunk12127) (.one 12128 Outputs.chunk12128)) (.one 12135 Outputs.chunk12135))) (.fork 12138 (.fork 12137
    (.fork 12136 (.one 12136 Outputs.chunk12136) (.one 12137 Outputs.chunk12137)) (.one 12138 Outputs.chunk12138))
    (.fork 12139 (.one 12139 Outputs.chunk12139) (.one 12140 Outputs.chunk12140))))) (.fork 12168 (.fork 12157
    (.fork 12154 (.fork 12142 (.fork 12141 (.one 12141 Outputs.chunk12141) (.one 12142 Outputs.chunk12142))
    (.one 12154 Outputs.chunk12154)) (.fork 12156 (.fork 12155 (.one 12155 Outputs.chunk12155) (.one 12156
    Outputs.chunk12156)) (.one 12157 Outputs.chunk12157))) (.fork 12160 (.fork 12159 (.fork 12158 (.one 12158
    Outputs.chunk12158) (.one 12159 Outputs.chunk12159)) (.one 12160 Outputs.chunk12160)) (.fork 12161 (.one 12161
    Outputs.chunk12161) (.one 12168 Outputs.chunk12168)))) (.fork 12173 (.fork 12171 (.fork 12170 (.fork 12169
    (.one 12169 Outputs.chunk12169) (.one 12170 Outputs.chunk12170)) (.one 12171 Outputs.chunk12171)) (.fork 12172
    (.one 12172 Outputs.chunk12172) (.one 12173 Outputs.chunk12173))) (.fork 12181 (.fork 12175 (.fork 12174
    (.one 12174 Outputs.chunk12174) (.one 12175 Outputs.chunk12175)) (.one 12181 Outputs.chunk12181)) (.fork 12182
    (.one 12182 Outputs.chunk12182) (.one 12183 Outputs.chunk12183)))))) (.fork 12285 (.fork 12206 (.fork 12201
    (.fork 12186 (.fork 12185 (.fork 12184 (.one 12184 Outputs.chunk12184) (.one 12185 Outputs.chunk12185))
    (.one 12186 Outputs.chunk12186)) (.fork 12188 (.fork 12187 (.one 12187 Outputs.chunk12187) (.one 12188
    Outputs.chunk12188)) (.one 12201 Outputs.chunk12201))) (.fork 12204 (.fork 12203 (.fork 12202 (.one 12202
    Outputs.chunk12202) (.one 12203 Outputs.chunk12203)) (.one 12204 Outputs.chunk12204)) (.fork 12205 (.one 12205
    Outputs.chunk12205) (.one 12206 Outputs.chunk12206)))) (.fork 12217 (.fork 12214 (.fork 12208 (.fork 12207
    (.one 12207 Outputs.chunk12207) (.one 12208 Outputs.chunk12208)) (.one 12214 Outputs.chunk12214)) (.fork 12216
    (.fork 12215 (.one 12215 Outputs.chunk12215) (.one 12216 Outputs.chunk12216)) (.one 12217 Outputs.chunk12217)))
    (.fork 12220 (.fork 12219 (.fork 12218 (.one 12218 Outputs.chunk12218) (.one 12219 Outputs.chunk12219))
    (.one 12220 Outputs.chunk12220)) (.fork 12221 (.one 12221 Outputs.chunk12221) (.one 12285 Outputs.chunk12285)))))
    (.fork 12302 (.fork 12292 (.fork 12289 (.fork 12287 (.fork 12286 (.one 12286 Outputs.chunk12286) (.one 12287
    Outputs.chunk12287)) (.one 12289 Outputs.chunk12289)) (.fork 12291 (.fork 12290 (.one 12290 Outputs.chunk12290)
    (.one 12291 Outputs.chunk12291)) (.one 12292 Outputs.chunk12292))) (.fork 12295 (.fork 12294 (.fork 12293
    (.one 12293 Outputs.chunk12293) (.one 12294 Outputs.chunk12294)) (.one 12295 Outputs.chunk12295)) (.fork 12296
    (.one 12296 Outputs.chunk12296) (.one 12302 Outputs.chunk12302)))) (.fork 12307 (.fork 12305 (.fork 12304
    (.fork 12303 (.one 12303 Outputs.chunk12303) (.one 12304 Outputs.chunk12304)) (.one 12305 Outputs.chunk12305))
    (.fork 12306 (.one 12306 Outputs.chunk12306) (.one 12307 Outputs.chunk12307))) (.fork 12791 (.fork 12790
    (.fork 12789 (.one 12789 Outputs.chunk12789) (.one 12790 Outputs.chunk12790)) (.one 12791 Outputs.chunk12791))
    (.fork 12792 (.one 12792 Outputs.chunk12792) (.one 12793 Outputs.chunk12793))))))) (.fork 12836 (.fork 12815
    (.fork 12804 (.fork 12799 (.fork 12796 (.fork 12795 (.fork 12794 (.one 12794 Outputs.chunk12794) (.one 12795
    Outputs.chunk12795)) (.one 12796 Outputs.chunk12796)) (.fork 12798 (.fork 12797 (.one 12797 Outputs.chunk12797)
    (.one 12798 Outputs.chunk12798)) (.one 12799 Outputs.chunk12799))) (.fork 12802 (.fork 12801 (.fork 12800
    (.one 12800 Outputs.chunk12800) (.one 12801 Outputs.chunk12801)) (.one 12802 Outputs.chunk12802)) (.fork 12803
    (.one 12803 Outputs.chunk12803) (.one 12804 Outputs.chunk12804)))) (.fork 12810 (.fork 12807 (.fork 12806
    (.fork 12805 (.one 12805 Outputs.chunk12805) (.one 12806 Outputs.chunk12806)) (.one 12807 Outputs.chunk12807))
    (.fork 12809 (.fork 12808 (.one 12808 Outputs.chunk12808) (.one 12809 Outputs.chunk12809)) (.one 12810
    Outputs.chunk12810))) (.fork 12813 (.fork 12812 (.fork 12811 (.one 12811 Outputs.chunk12811) (.one 12812
    Outputs.chunk12812)) (.one 12813 Outputs.chunk12813)) (.fork 12814 (.one 12814 Outputs.chunk12814) (.one 12815
    Outputs.chunk12815))))) (.fork 12826 (.fork 12821 (.fork 12818 (.fork 12817 (.fork 12816 (.one 12816
    Outputs.chunk12816) (.one 12817 Outputs.chunk12817)) (.one 12818 Outputs.chunk12818)) (.fork 12820 (.fork 12819
    (.one 12819 Outputs.chunk12819) (.one 12820 Outputs.chunk12820)) (.one 12821 Outputs.chunk12821))) (.fork 12824
    (.fork 12823 (.fork 12822 (.one 12822 Outputs.chunk12822) (.one 12823 Outputs.chunk12823)) (.one 12824
    Outputs.chunk12824)) (.fork 12825 (.one 12825 Outputs.chunk12825) (.one 12826 Outputs.chunk12826)))) (.fork 12831
    (.fork 12829 (.fork 12828 (.fork 12827 (.one 12827 Outputs.chunk12827) (.one 12828 Outputs.chunk12828))
    (.one 12829 Outputs.chunk12829)) (.fork 12830 (.one 12830 Outputs.chunk12830) (.one 12831 Outputs.chunk12831)))
    (.fork 12834 (.fork 12833 (.fork 12832 (.one 12832 Outputs.chunk12832) (.one 12833 Outputs.chunk12833))
    (.one 12834 Outputs.chunk12834)) (.fork 12835 (.one 12835 Outputs.chunk12835) (.one 12836
    Outputs.chunk12836)))))) (.fork 13089 (.fork 13025 (.fork 12842 (.fork 12839 (.fork 12838 (.fork 12837
    (.one 12837 Outputs.chunk12837) (.one 12838 Outputs.chunk12838)) (.one 12839 Outputs.chunk12839)) (.fork 12841
    (.fork 12840 (.one 12840 Outputs.chunk12840) (.one 12841 Outputs.chunk12841)) (.one 12842 Outputs.chunk12842)))
    (.fork 12845 (.fork 12844 (.fork 12843 (.one 12843 Outputs.chunk12843) (.one 12844 Outputs.chunk12844))
    (.one 12845 Outputs.chunk12845)) (.fork 12846 (.one 12846 Outputs.chunk12846) (.one 13025 Outputs.chunk13025))))
    (.fork 13070 (.fork 13063 (.fork 13061 (.fork 13059 (.one 13059 Outputs.chunk13059) (.one 13061
    Outputs.chunk13061)) (.one 13063 Outputs.chunk13063)) (.fork 13068 (.fork 13066 (.one 13066 Outputs.chunk13066)
    (.one 13068 Outputs.chunk13068)) (.one 13070 Outputs.chunk13070))) (.fork 13087 (.fork 13074 (.fork 13072
    (.one 13072 Outputs.chunk13072) (.one 13074 Outputs.chunk13074)) (.one 13087 Outputs.chunk13087)) (.fork 13088
    (.one 13088 Outputs.chunk13088) (.one 13089 Outputs.chunk13089))))) (.fork 13100 (.fork 13095 (.fork 13092
    (.fork 13091 (.fork 13090 (.one 13090 Outputs.chunk13090) (.one 13091 Outputs.chunk13091)) (.one 13092
    Outputs.chunk13092)) (.fork 13094 (.fork 13093 (.one 13093 Outputs.chunk13093) (.one 13094 Outputs.chunk13094))
    (.one 13095 Outputs.chunk13095))) (.fork 13098 (.fork 13097 (.fork 13096 (.one 13096 Outputs.chunk13096)
    (.one 13097 Outputs.chunk13097)) (.one 13098 Outputs.chunk13098)) (.fork 13099 (.one 13099 Outputs.chunk13099)
    (.one 13100 Outputs.chunk13100)))) (.fork 13105 (.fork 13103 (.fork 13102 (.fork 13101 (.one 13101
    Outputs.chunk13101) (.one 13102 Outputs.chunk13102)) (.one 13103 Outputs.chunk13103)) (.fork 13104 (.one 13104
    Outputs.chunk13104) (.one 13105 Outputs.chunk13105))) (.fork 13108 (.fork 13107 (.fork 13106 (.one 13106
    Outputs.chunk13106) (.one 13107 Outputs.chunk13107)) (.one 13108 Outputs.chunk13108)) (.fork 13109 (.one 13109
    Outputs.chunk13109) (.one 13110 Outputs.chunk13110))))))))
  cstart := ChunkTree.get (.fork 120 (.fork 118 (.fork 117 (.one 117 CopyStarts.chunk00117) (.one 118
    CopyStarts.chunk00118)) (.fork 119 (.one 119 CopyStarts.chunk00119) (.one 120 CopyStarts.chunk00120))) (.fork 134
    (.fork 130 (.one 130 CopyStarts.chunk00130) (.one 134 CopyStarts.chunk00134)) (.one 135 CopyStarts.chunk00135)))
  copy := ChunkTree.get (.fork 840 (.fork 829 (.fork 828 (.fork 827 (.one 827 Copies.chunk00827) (.one 828
    Copies.chunk00828)) (.one 829 Copies.chunk00829)) (.fork 834 (.fork 833 (.one 833 Copies.chunk00833) (.one 834
    Copies.chunk00834)) (.one 840 Copies.chunk00840))) (.fork 843 (.fork 842 (.fork 841 (.one 841 Copies.chunk00841)
    (.one 842 Copies.chunk00842)) (.one 843 Copies.chunk00843)) (.fork 844 (.one 844 Copies.chunk00844) (.one 845
    Copies.chunk00845))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 275456 to 275463. -/
theorem rows000 : run test 275456 8 = true := by decide +kernel
/-- Rows 275464 to 275471. -/
theorem rows001 : run test 275464 8 = true := by decide +kernel
/-- Rows 275472 to 275479. -/
theorem rows002 : run test 275472 8 = true := by decide +kernel
/-- Rows 275480 to 275487. -/
theorem rows003 : run test 275480 8 = true := by decide +kernel
/-- Rows 275488 to 275495. -/
theorem rows004 : run test 275488 8 = true := by decide +kernel
/-- Rows 275496 to 275503. -/
theorem rows005 : run test 275496 8 = true := by decide +kernel
/-- Rows 275504 to 275511. -/
theorem rows006 : run test 275504 8 = true := by decide +kernel
/-- Rows 275512 to 275519. -/
theorem rows007 : run test 275512 8 = true := by decide +kernel
/-- Rows 275520 to 275527. -/
theorem rows008 : run test 275520 8 = true := by decide +kernel
/-- Rows 275528 to 275535. -/
theorem rows009 : run test 275528 8 = true := by decide +kernel
/-- Rows 275536 to 275543. -/
theorem rows010 : run test 275536 8 = true := by decide +kernel
/-- Rows 275544 to 275551. -/
theorem rows011 : run test 275544 8 = true := by decide +kernel
/-- Rows 275552 to 275559. -/
theorem rows012 : run test 275552 8 = true := by decide +kernel
/-- Rows 275560 to 275567. -/
theorem rows013 : run test 275560 8 = true := by decide +kernel
/-- Rows 275568 to 275575. -/
theorem rows014 : run test 275568 8 = true := by decide +kernel
/-- Rows 275576 to 275583. -/
theorem rows015 : run test 275576 8 = true := by decide +kernel
/-- Rows 275584 to 275591. -/
theorem rows016 : run test 275584 8 = true := by decide +kernel
/-- Rows 275592 to 275599. -/
theorem rows017 : run test 275592 8 = true := by decide +kernel
/-- Rows 275600 to 275607. -/
theorem rows018 : run test 275600 8 = true := by decide +kernel
/-- Rows 275608 to 275615. -/
theorem rows019 : run test 275608 8 = true := by decide +kernel
/-- Rows 275616 to 275623. -/
theorem rows020 : run test 275616 8 = true := by decide +kernel
/-- Rows 275624 to 275631. -/
theorem rows021 : run test 275624 8 = true := by decide +kernel
/-- Rows 275632 to 275639. -/
theorem rows022 : run test 275632 8 = true := by decide +kernel
/-- Rows 275640 to 275647. -/
theorem rows023 : run test 275640 8 = true := by decide +kernel
/-- Rows 275648 to 275655. -/
theorem rows024 : run test 275648 8 = true := by decide +kernel
/-- Rows 275656 to 275663. -/
theorem rows025 : run test 275656 8 = true := by decide +kernel
/-- Rows 275664 to 275671. -/
theorem rows026 : run test 275664 8 = true := by decide +kernel
/-- Rows 275672 to 275679. -/
theorem rows027 : run test 275672 8 = true := by decide +kernel
/-- Rows 275680 to 275687. -/
theorem rows028 : run test 275680 8 = true := by decide +kernel
/-- Rows 275688 to 275695. -/
theorem rows029 : run test 275688 8 = true := by decide +kernel
/-- Rows 275696 to 275703. -/
theorem rows030 : run test 275696 8 = true := by decide +kernel
/-- Rows 275704 to 275711. -/
theorem rows031 : run test 275704 8 = true := by decide +kernel
/-- Rows 275712 to 275719. -/
theorem rows032 : run test 275712 8 = true := by decide +kernel
/-- Rows 275720 to 275727. -/
theorem rows033 : run test 275720 8 = true := by decide +kernel
/-- Rows 275728 to 275735. -/
theorem rows034 : run test 275728 8 = true := by decide +kernel
/-- Rows 275736 to 275743. -/
theorem rows035 : run test 275736 8 = true := by decide +kernel
/-- Rows 275744 to 275751. -/
theorem rows036 : run test 275744 8 = true := by decide +kernel
/-- Rows 275752 to 275759. -/
theorem rows037 : run test 275752 8 = true := by decide +kernel
/-- Rows 275760 to 275767. -/
theorem rows038 : run test 275760 8 = true := by decide +kernel
/-- Rows 275768 to 275775. -/
theorem rows039 : run test 275768 8 = true := by decide +kernel
/-- Rows 275776 to 275783. -/
theorem rows040 : run test 275776 8 = true := by decide +kernel
/-- Rows 275784 to 275791. -/
theorem rows041 : run test 275784 8 = true := by decide +kernel
/-- Rows 275792 to 275799. -/
theorem rows042 : run test 275792 8 = true := by decide +kernel
/-- Rows 275800 to 275807. -/
theorem rows043 : run test 275800 8 = true := by decide +kernel
/-- Rows 275808 to 275815. -/
theorem rows044 : run test 275808 8 = true := by decide +kernel
/-- Rows 275816 to 275823. -/
theorem rows045 : run test 275816 8 = true := by decide +kernel
/-- Rows 275824 to 275831. -/
theorem rows046 : run test 275824 8 = true := by decide +kernel
/-- Rows 275832 to 275839. -/
theorem rows047 : run test 275832 8 = true := by decide +kernel
/-- Rows 275840 to 275847. -/
theorem rows048 : run test 275840 8 = true := by decide +kernel
/-- Rows 275848 to 275855. -/
theorem rows049 : run test 275848 8 = true := by decide +kernel
/-- Rows 275856 to 275863. -/
theorem rows050 : run test 275856 8 = true := by decide +kernel
/-- Rows 275864 to 275871. -/
theorem rows051 : run test 275864 8 = true := by decide +kernel
/-- Rows 275872 to 275879. -/
theorem rows052 : run test 275872 8 = true := by decide +kernel
/-- Rows 275880 to 275887. -/
theorem rows053 : run test 275880 8 = true := by decide +kernel
/-- Rows 275888 to 275895. -/
theorem rows054 : run test 275888 8 = true := by decide +kernel
/-- Rows 275896 to 275903. -/
theorem rows055 : run test 275896 8 = true := by decide +kernel
/-- Rows 275904 to 275911. -/
theorem rows056 : run test 275904 8 = true := by decide +kernel
/-- Rows 275912 to 275919. -/
theorem rows057 : run test 275912 8 = true := by decide +kernel
/-- Rows 275920 to 275927. -/
theorem rows058 : run test 275920 8 = true := by decide +kernel
/-- Rows 275928 to 275935. -/
theorem rows059 : run test 275928 8 = true := by decide +kernel
/-- Rows 275936 to 275943. -/
theorem rows060 : run test 275936 8 = true := by decide +kernel
/-- Rows 275944 to 275951. -/
theorem rows061 : run test 275944 8 = true := by decide +kernel
/-- Rows 275952 to 275959. -/
theorem rows062 : run test 275952 8 = true := by decide +kernel
/-- Rows 275960 to 275967. -/
theorem rows063 : run test 275960 8 = true := by decide +kernel
/-- Rows 275968 to 275975. -/
theorem rows064 : run test 275968 8 = true := by decide +kernel
/-- Rows 275976 to 275983. -/
theorem rows065 : run test 275976 8 = true := by decide +kernel
/-- Rows 275984 to 275991. -/
theorem rows066 : run test 275984 8 = true := by decide +kernel
/-- Rows 275992 to 275999. -/
theorem rows067 : run test 275992 8 = true := by decide +kernel
/-- Rows 276000 to 276007. -/
theorem rows068 : run test 276000 8 = true := by decide +kernel
/-- Rows 276008 to 276015. -/
theorem rows069 : run test 276008 8 = true := by decide +kernel
/-- Rows 276016 to 276023. -/
theorem rows070 : run test 276016 8 = true := by decide +kernel
/-- Rows 276024 to 276031. -/
theorem rows071 : run test 276024 8 = true := by decide +kernel
/-- Rows 276032 to 276039. -/
theorem rows072 : run test 276032 8 = true := by decide +kernel
/-- Rows 276040 to 276047. -/
theorem rows073 : run test 276040 8 = true := by decide +kernel
/-- Rows 276048 to 276055. -/
theorem rows074 : run test 276048 8 = true := by decide +kernel
/-- Rows 276056 to 276063. -/
theorem rows075 : run test 276056 8 = true := by decide +kernel
/-- Rows 276064 to 276071. -/
theorem rows076 : run test 276064 8 = true := by decide +kernel
/-- Rows 276072 to 276079. -/
theorem rows077 : run test 276072 8 = true := by decide +kernel
/-- Rows 276080 to 276087. -/
theorem rows078 : run test 276080 8 = true := by decide +kernel
/-- Rows 276088 to 276095. -/
theorem rows079 : run test 276088 8 = true := by decide +kernel
/-- Rows 276096 to 276103. -/
theorem rows080 : run test 276096 8 = true := by decide +kernel
/-- Rows 276104 to 276111. -/
theorem rows081 : run test 276104 8 = true := by decide +kernel
/-- Rows 276112 to 276119. -/
theorem rows082 : run test 276112 8 = true := by decide +kernel
/-- Rows 276120 to 276127. -/
theorem rows083 : run test 276120 8 = true := by decide +kernel
/-- Rows 276128 to 276135. -/
theorem rows084 : run test 276128 8 = true := by decide +kernel
/-- Rows 276136 to 276143. -/
theorem rows085 : run test 276136 8 = true := by decide +kernel
/-- Rows 276144 to 276151. -/
theorem rows086 : run test 276144 8 = true := by decide +kernel
/-- Rows 276152 to 276159. -/
theorem rows087 : run test 276152 8 = true := by decide +kernel
/-- Rows 276160 to 276167. -/
theorem rows088 : run test 276160 8 = true := by decide +kernel
/-- Rows 276168 to 276175. -/
theorem rows089 : run test 276168 8 = true := by decide +kernel
/-- Rows 276176 to 276183. -/
theorem rows090 : run test 276176 8 = true := by decide +kernel
/-- Rows 276184 to 276191. -/
theorem rows091 : run test 276184 8 = true := by decide +kernel
/-- Rows 276192 to 276199. -/
theorem rows092 : run test 276192 8 = true := by decide +kernel
/-- Rows 276200 to 276207. -/
theorem rows093 : run test 276200 8 = true := by decide +kernel
/-- Rows 276208 to 276215. -/
theorem rows094 : run test 276208 8 = true := by decide +kernel
/-- Rows 276216 to 276223. -/
theorem rows095 : run test 276216 8 = true := by decide +kernel
/-- Rows 276224 to 276231. -/
theorem rows096 : run test 276224 8 = true := by decide +kernel
/-- Rows 276232 to 276239. -/
theorem rows097 : run test 276232 8 = true := by decide +kernel
/-- Rows 276240 to 276247. -/
theorem rows098 : run test 276240 8 = true := by decide +kernel
/-- Rows 276248 to 276255. -/
theorem rows099 : run test 276248 8 = true := by decide +kernel
/-- Rows 276256 to 276263. -/
theorem rows100 : run test 276256 8 = true := by decide +kernel
/-- Rows 276264 to 276271. -/
theorem rows101 : run test 276264 8 = true := by decide +kernel
/-- Rows 276272 to 276279. -/
theorem rows102 : run test 276272 8 = true := by decide +kernel
/-- Rows 276280 to 276287. -/
theorem rows103 : run test 276280 8 = true := by decide +kernel
/-- Rows 276288 to 276295. -/
theorem rows104 : run test 276288 8 = true := by decide +kernel
/-- Rows 276296 to 276303. -/
theorem rows105 : run test 276296 8 = true := by decide +kernel
/-- Rows 276304 to 276311. -/
theorem rows106 : run test 276304 8 = true := by decide +kernel
/-- Rows 276312 to 276319. -/
theorem rows107 : run test 276312 8 = true := by decide +kernel
/-- Rows 276320 to 276327. -/
theorem rows108 : run test 276320 8 = true := by decide +kernel
/-- Rows 276328 to 276335. -/
theorem rows109 : run test 276328 8 = true := by decide +kernel
/-- Rows 276336 to 276343. -/
theorem rows110 : run test 276336 8 = true := by decide +kernel
/-- Rows 276344 to 276351. -/
theorem rows111 : run test 276344 8 = true := by decide +kernel
/-- Rows 276352 to 276359. -/
theorem rows112 : run test 276352 8 = true := by decide +kernel
/-- Rows 276360 to 276367. -/
theorem rows113 : run test 276360 8 = true := by decide +kernel
/-- Rows 276368 to 276375. -/
theorem rows114 : run test 276368 8 = true := by decide +kernel
/-- Rows 276376 to 276383. -/
theorem rows115 : run test 276376 8 = true := by decide +kernel
/-- Rows 276384 to 276391. -/
theorem rows116 : run test 276384 8 = true := by decide +kernel
/-- Rows 276392 to 276399. -/
theorem rows117 : run test 276392 8 = true := by decide +kernel
/-- Rows 276400 to 276407. -/
theorem rows118 : run test 276400 8 = true := by decide +kernel
/-- Rows 276408 to 276415. -/
theorem rows119 : run test 276408 8 = true := by decide +kernel
/-- Rows 276416 to 276423. -/
theorem rows120 : run test 276416 8 = true := by decide +kernel
/-- Rows 276424 to 276431. -/
theorem rows121 : run test 276424 8 = true := by decide +kernel
/-- Rows 276432 to 276439. -/
theorem rows122 : run test 276432 8 = true := by decide +kernel
/-- Rows 276440 to 276447. -/
theorem rows123 : run test 276440 8 = true := by decide +kernel
/-- Rows 276448 to 276455. -/
theorem rows124 : run test 276448 8 = true := by decide +kernel
/-- Rows 276456 to 276463. -/
theorem rows125 : run test 276456 8 = true := by decide +kernel
/-- Rows 276464 to 276471. -/
theorem rows126 : run test 276464 8 = true := by decide +kernel
/-- Rows 276472 to 276479. -/
theorem rows127 : run test 276472 8 = true := by decide +kernel

/-- Rows 275456 to 275583 pass. -/
theorem upto0016 : Upto test 275456 128 :=
  Upto.nil (p := test) (a := 275456) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 275456 to 275711 pass. -/
theorem upto0032 : Upto test 275456 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 275456 to 275839 pass. -/
theorem upto0048 : Upto test 275456 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 275456 to 275967 pass. -/
theorem upto0064 : Upto test 275456 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 275456 to 276095 pass. -/
theorem upto0080 : Upto test 275456 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 275456 to 276223 pass. -/
theorem upto0096 : Upto test 275456 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 275456 to 276351 pass. -/
theorem upto0112 : Upto test 275456 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 275456 to 276479 pass. -/
theorem rows : Upto test 275456 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part269
