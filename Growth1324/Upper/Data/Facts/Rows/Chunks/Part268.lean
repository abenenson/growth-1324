import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part153
import Growth1324.Upper.Data.Rows.Outputs.Part154
import Growth1324.Upper.Data.Rows.Outputs.Part155
import Growth1324.Upper.Data.Rows.Outputs.Part157
import Growth1324.Upper.Data.Rows.Outputs.Part167

/-! Rows 274432 to 275455 of the row test, window 268 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part268` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part268
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[923,925,926,927,928,929,930,931,935,959,960,1071,1072,1073,1074,
    1075],[268],[115,116,119,120,133,134],[11971,11972,11973,11974,11975,11976,11977,11978,11987,11988,11989,11990,
    11991,11992,11993,11994,11995,11996,11997,11998,11999,12000,12001,12002,12003,12004,12005,12006,12007,12008,12009,
    12010,12011,12012,12013,12014,12015,12016,12023,12024,12025,12026,12027,12028,12029,12030,12031,12032,12033,12034,
    12035,12036,12037,12038,12045,12046,12047,12048,12049,12050,12051,12058,12059,12060,12061,12062,12063,12064,12065,
    12078,12079,12080,12081,12082,12083,12084,12085,12086,12087,12088,12089,12090,12091,12092,12093,12094,12095,12096,
    12097,12098,12099,12100,12101,12246,12247,12248,12249,12250,12251,12252,12253,12254,12255,12256,12257,12258,12259,
    12260,12261,12262,12263,12264,12265,12266,12267,12268,12269,12270,12271,12272,12273,12274,12275,12276,12277,12278,
    12279,12280,12281,12282,12283,12284,12285,13057,13061,13063,13064,13065,13066,13067,13068,13069,13070,13071,13072,
    13073,13074,13075,13076,13077,13078,13079,13080,13081,13082,13083,13084,13085,13086,13087,13088],[115,116,119,120,
    134],[819,821,822,823,824,825,826,827,830,831,832,833],[43],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 931 (.fork 927 (.fork 925 (.fork 923 (.one 923 Edges.chunk00923) (.one 925
    Edges.chunk00925)) (.fork 926 (.one 926 Edges.chunk00926) (.one 927 Edges.chunk00927))) (.fork 929 (.fork 928
    (.one 928 Edges.chunk00928) (.one 929 Edges.chunk00929)) (.fork 930 (.one 930 Edges.chunk00930) (.one 931
    Edges.chunk00931)))) (.fork 1071 (.fork 959 (.fork 935 (.one 935 Edges.chunk00935) (.one 959 Edges.chunk00959))
    (.fork 960 (.one 960 Edges.chunk00960) (.one 1071 Edges.chunk01071))) (.fork 1073 (.fork 1072 (.one 1072
    Edges.chunk01072) (.one 1073 Edges.chunk01073)) (.fork 1074 (.one 1074 Edges.chunk01074) (.one 1075
    Edges.chunk01075)))))
  gauge := ChunkTree.get (.one 268 Gauges.chunk00268)
  start := ChunkTree.get (.fork 119 (.fork 116 (.fork 115 (.one 115 OutputStarts.chunk00115) (.one 116
    OutputStarts.chunk00116)) (.one 119 OutputStarts.chunk00119)) (.fork 133 (.fork 120 (.one 120
    OutputStarts.chunk00120) (.one 133 OutputStarts.chunk00133)) (.one 134 OutputStarts.chunk00134)))
  out := ChunkTree.get (.fork 12089 (.fork 12025 (.fork 11999 (.fork 11989 (.fork 11976 (.fork 11973 (.fork 11972
    (.fork 11971 (.one 11971 Outputs.chunk11971) (.one 11972 Outputs.chunk11972)) (.one 11973 Outputs.chunk11973))
    (.fork 11975 (.fork 11974 (.one 11974 Outputs.chunk11974) (.one 11975 Outputs.chunk11975)) (.one 11976
    Outputs.chunk11976))) (.fork 11987 (.fork 11978 (.fork 11977 (.one 11977 Outputs.chunk11977) (.one 11978
    Outputs.chunk11978)) (.one 11987 Outputs.chunk11987)) (.fork 11988 (.one 11988 Outputs.chunk11988) (.one 11989
    Outputs.chunk11989)))) (.fork 11994 (.fork 11992 (.fork 11991 (.fork 11990 (.one 11990 Outputs.chunk11990)
    (.one 11991 Outputs.chunk11991)) (.one 11992 Outputs.chunk11992)) (.fork 11993 (.one 11993 Outputs.chunk11993)
    (.one 11994 Outputs.chunk11994))) (.fork 11997 (.fork 11996 (.fork 11995 (.one 11995 Outputs.chunk11995)
    (.one 11996 Outputs.chunk11996)) (.one 11997 Outputs.chunk11997)) (.fork 11998 (.one 11998 Outputs.chunk11998)
    (.one 11999 Outputs.chunk11999))))) (.fork 12009 (.fork 12004 (.fork 12002 (.fork 12001 (.fork 12000 (.one 12000
    Outputs.chunk12000) (.one 12001 Outputs.chunk12001)) (.one 12002 Outputs.chunk12002)) (.fork 12003 (.one 12003
    Outputs.chunk12003) (.one 12004 Outputs.chunk12004))) (.fork 12007 (.fork 12006 (.fork 12005 (.one 12005
    Outputs.chunk12005) (.one 12006 Outputs.chunk12006)) (.one 12007 Outputs.chunk12007)) (.fork 12008 (.one 12008
    Outputs.chunk12008) (.one 12009 Outputs.chunk12009)))) (.fork 12014 (.fork 12012 (.fork 12011 (.fork 12010
    (.one 12010 Outputs.chunk12010) (.one 12011 Outputs.chunk12011)) (.one 12012 Outputs.chunk12012)) (.fork 12013
    (.one 12013 Outputs.chunk12013) (.one 12014 Outputs.chunk12014))) (.fork 12023 (.fork 12016 (.fork 12015
    (.one 12015 Outputs.chunk12015) (.one 12016 Outputs.chunk12016)) (.one 12023 Outputs.chunk12023)) (.fork 12024
    (.one 12024 Outputs.chunk12024) (.one 12025 Outputs.chunk12025)))))) (.fork 12051 (.fork 12035 (.fork 12030
    (.fork 12028 (.fork 12027 (.fork 12026 (.one 12026 Outputs.chunk12026) (.one 12027 Outputs.chunk12027))
    (.one 12028 Outputs.chunk12028)) (.fork 12029 (.one 12029 Outputs.chunk12029) (.one 12030 Outputs.chunk12030)))
    (.fork 12033 (.fork 12032 (.fork 12031 (.one 12031 Outputs.chunk12031) (.one 12032 Outputs.chunk12032))
    (.one 12033 Outputs.chunk12033)) (.fork 12034 (.one 12034 Outputs.chunk12034) (.one 12035 Outputs.chunk12035))))
    (.fork 12046 (.fork 12038 (.fork 12037 (.fork 12036 (.one 12036 Outputs.chunk12036) (.one 12037
    Outputs.chunk12037)) (.one 12038 Outputs.chunk12038)) (.fork 12045 (.one 12045 Outputs.chunk12045) (.one 12046
    Outputs.chunk12046))) (.fork 12049 (.fork 12048 (.fork 12047 (.one 12047 Outputs.chunk12047) (.one 12048
    Outputs.chunk12048)) (.one 12049 Outputs.chunk12049)) (.fork 12050 (.one 12050 Outputs.chunk12050) (.one 12051
    Outputs.chunk12051))))) (.fork 12079 (.fork 12062 (.fork 12060 (.fork 12059 (.fork 12058 (.one 12058
    Outputs.chunk12058) (.one 12059 Outputs.chunk12059)) (.one 12060 Outputs.chunk12060)) (.fork 12061 (.one 12061
    Outputs.chunk12061) (.one 12062 Outputs.chunk12062))) (.fork 12065 (.fork 12064 (.fork 12063 (.one 12063
    Outputs.chunk12063) (.one 12064 Outputs.chunk12064)) (.one 12065 Outputs.chunk12065)) (.fork 12078 (.one 12078
    Outputs.chunk12078) (.one 12079 Outputs.chunk12079)))) (.fork 12084 (.fork 12082 (.fork 12081 (.fork 12080
    (.one 12080 Outputs.chunk12080) (.one 12081 Outputs.chunk12081)) (.one 12082 Outputs.chunk12082)) (.fork 12083
    (.one 12083 Outputs.chunk12083) (.one 12084 Outputs.chunk12084))) (.fork 12087 (.fork 12086 (.fork 12085
    (.one 12085 Outputs.chunk12085) (.one 12086 Outputs.chunk12086)) (.one 12087 Outputs.chunk12087)) (.fork 12088
    (.one 12088 Outputs.chunk12088) (.one 12089 Outputs.chunk12089))))))) (.fork 12273 (.fork 12253 (.fork 12099
    (.fork 12094 (.fork 12092 (.fork 12091 (.fork 12090 (.one 12090 Outputs.chunk12090) (.one 12091
    Outputs.chunk12091)) (.one 12092 Outputs.chunk12092)) (.fork 12093 (.one 12093 Outputs.chunk12093) (.one 12094
    Outputs.chunk12094))) (.fork 12097 (.fork 12096 (.fork 12095 (.one 12095 Outputs.chunk12095) (.one 12096
    Outputs.chunk12096)) (.one 12097 Outputs.chunk12097)) (.fork 12098 (.one 12098 Outputs.chunk12098) (.one 12099
    Outputs.chunk12099)))) (.fork 12248 (.fork 12246 (.fork 12101 (.fork 12100 (.one 12100 Outputs.chunk12100)
    (.one 12101 Outputs.chunk12101)) (.one 12246 Outputs.chunk12246)) (.fork 12247 (.one 12247 Outputs.chunk12247)
    (.one 12248 Outputs.chunk12248))) (.fork 12251 (.fork 12250 (.fork 12249 (.one 12249 Outputs.chunk12249)
    (.one 12250 Outputs.chunk12250)) (.one 12251 Outputs.chunk12251)) (.fork 12252 (.one 12252 Outputs.chunk12252)
    (.one 12253 Outputs.chunk12253))))) (.fork 12263 (.fork 12258 (.fork 12256 (.fork 12255 (.fork 12254 (.one 12254
    Outputs.chunk12254) (.one 12255 Outputs.chunk12255)) (.one 12256 Outputs.chunk12256)) (.fork 12257 (.one 12257
    Outputs.chunk12257) (.one 12258 Outputs.chunk12258))) (.fork 12261 (.fork 12260 (.fork 12259 (.one 12259
    Outputs.chunk12259) (.one 12260 Outputs.chunk12260)) (.one 12261 Outputs.chunk12261)) (.fork 12262 (.one 12262
    Outputs.chunk12262) (.one 12263 Outputs.chunk12263)))) (.fork 12268 (.fork 12266 (.fork 12265 (.fork 12264
    (.one 12264 Outputs.chunk12264) (.one 12265 Outputs.chunk12265)) (.one 12266 Outputs.chunk12266)) (.fork 12267
    (.one 12267 Outputs.chunk12267) (.one 12268 Outputs.chunk12268))) (.fork 12271 (.fork 12270 (.fork 12269
    (.one 12269 Outputs.chunk12269) (.one 12270 Outputs.chunk12270)) (.one 12271 Outputs.chunk12271)) (.fork 12272
    (.one 12272 Outputs.chunk12272) (.one 12273 Outputs.chunk12273)))))) (.fork 13068 (.fork 12283 (.fork 12278
    (.fork 12276 (.fork 12275 (.fork 12274 (.one 12274 Outputs.chunk12274) (.one 12275 Outputs.chunk12275))
    (.one 12276 Outputs.chunk12276)) (.fork 12277 (.one 12277 Outputs.chunk12277) (.one 12278 Outputs.chunk12278)))
    (.fork 12281 (.fork 12280 (.fork 12279 (.one 12279 Outputs.chunk12279) (.one 12280 Outputs.chunk12280))
    (.one 12281 Outputs.chunk12281)) (.fork 12282 (.one 12282 Outputs.chunk12282) (.one 12283 Outputs.chunk12283))))
    (.fork 13063 (.fork 13057 (.fork 12285 (.fork 12284 (.one 12284 Outputs.chunk12284) (.one 12285
    Outputs.chunk12285)) (.one 13057 Outputs.chunk13057)) (.fork 13061 (.one 13061 Outputs.chunk13061) (.one 13063
    Outputs.chunk13063))) (.fork 13066 (.fork 13065 (.fork 13064 (.one 13064 Outputs.chunk13064) (.one 13065
    Outputs.chunk13065)) (.one 13066 Outputs.chunk13066)) (.fork 13067 (.one 13067 Outputs.chunk13067) (.one 13068
    Outputs.chunk13068))))) (.fork 13078 (.fork 13073 (.fork 13071 (.fork 13070 (.fork 13069 (.one 13069
    Outputs.chunk13069) (.one 13070 Outputs.chunk13070)) (.one 13071 Outputs.chunk13071)) (.fork 13072 (.one 13072
    Outputs.chunk13072) (.one 13073 Outputs.chunk13073))) (.fork 13076 (.fork 13075 (.fork 13074 (.one 13074
    Outputs.chunk13074) (.one 13075 Outputs.chunk13075)) (.one 13076 Outputs.chunk13076)) (.fork 13077 (.one 13077
    Outputs.chunk13077) (.one 13078 Outputs.chunk13078)))) (.fork 13083 (.fork 13081 (.fork 13080 (.fork 13079
    (.one 13079 Outputs.chunk13079) (.one 13080 Outputs.chunk13080)) (.one 13081 Outputs.chunk13081)) (.fork 13082
    (.one 13082 Outputs.chunk13082) (.one 13083 Outputs.chunk13083))) (.fork 13086 (.fork 13085 (.fork 13084
    (.one 13084 Outputs.chunk13084) (.one 13085 Outputs.chunk13085)) (.one 13086 Outputs.chunk13086)) (.fork 13087
    (.one 13087 Outputs.chunk13087) (.one 13088 Outputs.chunk13088))))))))
  cstart := ChunkTree.get (.fork 119 (.fork 116 (.fork 115 (.one 115 CopyStarts.chunk00115) (.one 116
    CopyStarts.chunk00116)) (.one 119 CopyStarts.chunk00119)) (.fork 120 (.one 120 CopyStarts.chunk00120) (.one 134
    CopyStarts.chunk00134)))
  copy := ChunkTree.get (.fork 825 (.fork 822 (.fork 821 (.fork 819 (.one 819 Copies.chunk00819) (.one 821
    Copies.chunk00821)) (.one 822 Copies.chunk00822)) (.fork 824 (.fork 823 (.one 823 Copies.chunk00823) (.one 824
    Copies.chunk00824)) (.one 825 Copies.chunk00825))) (.fork 830 (.fork 827 (.fork 826 (.one 826 Copies.chunk00826)
    (.one 827 Copies.chunk00827)) (.one 830 Copies.chunk00830)) (.fork 832 (.fork 831 (.one 831 Copies.chunk00831)
    (.one 832 Copies.chunk00832)) (.one 833 Copies.chunk00833))))
  label := ChunkTree.get (.one 43 Labels.chunk00043)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 274432 to 274439. -/
theorem rows000 : run test 274432 8 = true := by decide +kernel
/-- Rows 274440 to 274447. -/
theorem rows001 : run test 274440 8 = true := by decide +kernel
/-- Rows 274448 to 274455. -/
theorem rows002 : run test 274448 8 = true := by decide +kernel
/-- Rows 274456 to 274463. -/
theorem rows003 : run test 274456 8 = true := by decide +kernel
/-- Rows 274464 to 274471. -/
theorem rows004 : run test 274464 8 = true := by decide +kernel
/-- Rows 274472 to 274479. -/
theorem rows005 : run test 274472 8 = true := by decide +kernel
/-- Rows 274480 to 274487. -/
theorem rows006 : run test 274480 8 = true := by decide +kernel
/-- Rows 274488 to 274495. -/
theorem rows007 : run test 274488 8 = true := by decide +kernel
/-- Rows 274496 to 274503. -/
theorem rows008 : run test 274496 8 = true := by decide +kernel
/-- Rows 274504 to 274511. -/
theorem rows009 : run test 274504 8 = true := by decide +kernel
/-- Rows 274512 to 274519. -/
theorem rows010 : run test 274512 8 = true := by decide +kernel
/-- Rows 274520 to 274527. -/
theorem rows011 : run test 274520 8 = true := by decide +kernel
/-- Rows 274528 to 274535. -/
theorem rows012 : run test 274528 8 = true := by decide +kernel
/-- Rows 274536 to 274543. -/
theorem rows013 : run test 274536 8 = true := by decide +kernel
/-- Rows 274544 to 274551. -/
theorem rows014 : run test 274544 8 = true := by decide +kernel
/-- Rows 274552 to 274559. -/
theorem rows015 : run test 274552 8 = true := by decide +kernel
/-- Rows 274560 to 274567. -/
theorem rows016 : run test 274560 8 = true := by decide +kernel
/-- Rows 274568 to 274575. -/
theorem rows017 : run test 274568 8 = true := by decide +kernel
/-- Rows 274576 to 274583. -/
theorem rows018 : run test 274576 8 = true := by decide +kernel
/-- Rows 274584 to 274591. -/
theorem rows019 : run test 274584 8 = true := by decide +kernel
/-- Rows 274592 to 274599. -/
theorem rows020 : run test 274592 8 = true := by decide +kernel
/-- Rows 274600 to 274607. -/
theorem rows021 : run test 274600 8 = true := by decide +kernel
/-- Rows 274608 to 274615. -/
theorem rows022 : run test 274608 8 = true := by decide +kernel
/-- Rows 274616 to 274623. -/
theorem rows023 : run test 274616 8 = true := by decide +kernel
/-- Rows 274624 to 274631. -/
theorem rows024 : run test 274624 8 = true := by decide +kernel
/-- Rows 274632 to 274639. -/
theorem rows025 : run test 274632 8 = true := by decide +kernel
/-- Rows 274640 to 274647. -/
theorem rows026 : run test 274640 8 = true := by decide +kernel
/-- Rows 274648 to 274655. -/
theorem rows027 : run test 274648 8 = true := by decide +kernel
/-- Rows 274656 to 274663. -/
theorem rows028 : run test 274656 8 = true := by decide +kernel
/-- Rows 274664 to 274671. -/
theorem rows029 : run test 274664 8 = true := by decide +kernel
/-- Rows 274672 to 274679. -/
theorem rows030 : run test 274672 8 = true := by decide +kernel
/-- Rows 274680 to 274687. -/
theorem rows031 : run test 274680 8 = true := by decide +kernel
/-- Rows 274688 to 274695. -/
theorem rows032 : run test 274688 8 = true := by decide +kernel
/-- Rows 274696 to 274703. -/
theorem rows033 : run test 274696 8 = true := by decide +kernel
/-- Rows 274704 to 274711. -/
theorem rows034 : run test 274704 8 = true := by decide +kernel
/-- Rows 274712 to 274719. -/
theorem rows035 : run test 274712 8 = true := by decide +kernel
/-- Rows 274720 to 274727. -/
theorem rows036 : run test 274720 8 = true := by decide +kernel
/-- Rows 274728 to 274735. -/
theorem rows037 : run test 274728 8 = true := by decide +kernel
/-- Rows 274736 to 274743. -/
theorem rows038 : run test 274736 8 = true := by decide +kernel
/-- Rows 274744 to 274751. -/
theorem rows039 : run test 274744 8 = true := by decide +kernel
/-- Rows 274752 to 274759. -/
theorem rows040 : run test 274752 8 = true := by decide +kernel
/-- Rows 274760 to 274767. -/
theorem rows041 : run test 274760 8 = true := by decide +kernel
/-- Rows 274768 to 274775. -/
theorem rows042 : run test 274768 8 = true := by decide +kernel
/-- Rows 274776 to 274783. -/
theorem rows043 : run test 274776 8 = true := by decide +kernel
/-- Rows 274784 to 274791. -/
theorem rows044 : run test 274784 8 = true := by decide +kernel
/-- Rows 274792 to 274799. -/
theorem rows045 : run test 274792 8 = true := by decide +kernel
/-- Rows 274800 to 274807. -/
theorem rows046 : run test 274800 8 = true := by decide +kernel
/-- Rows 274808 to 274815. -/
theorem rows047 : run test 274808 8 = true := by decide +kernel
/-- Rows 274816 to 274823. -/
theorem rows048 : run test 274816 8 = true := by decide +kernel
/-- Rows 274824 to 274831. -/
theorem rows049 : run test 274824 8 = true := by decide +kernel
/-- Rows 274832 to 274839. -/
theorem rows050 : run test 274832 8 = true := by decide +kernel
/-- Rows 274840 to 274847. -/
theorem rows051 : run test 274840 8 = true := by decide +kernel
/-- Rows 274848 to 274855. -/
theorem rows052 : run test 274848 8 = true := by decide +kernel
/-- Rows 274856 to 274863. -/
theorem rows053 : run test 274856 8 = true := by decide +kernel
/-- Rows 274864 to 274871. -/
theorem rows054 : run test 274864 8 = true := by decide +kernel
/-- Rows 274872 to 274879. -/
theorem rows055 : run test 274872 8 = true := by decide +kernel
/-- Rows 274880 to 274887. -/
theorem rows056 : run test 274880 8 = true := by decide +kernel
/-- Rows 274888 to 274895. -/
theorem rows057 : run test 274888 8 = true := by decide +kernel
/-- Rows 274896 to 274903. -/
theorem rows058 : run test 274896 8 = true := by decide +kernel
/-- Rows 274904 to 274911. -/
theorem rows059 : run test 274904 8 = true := by decide +kernel
/-- Rows 274912 to 274919. -/
theorem rows060 : run test 274912 8 = true := by decide +kernel
/-- Rows 274920 to 274927. -/
theorem rows061 : run test 274920 8 = true := by decide +kernel
/-- Rows 274928 to 274935. -/
theorem rows062 : run test 274928 8 = true := by decide +kernel
/-- Rows 274936 to 274943. -/
theorem rows063 : run test 274936 8 = true := by decide +kernel
/-- Rows 274944 to 274951. -/
theorem rows064 : run test 274944 8 = true := by decide +kernel
/-- Rows 274952 to 274959. -/
theorem rows065 : run test 274952 8 = true := by decide +kernel
/-- Rows 274960 to 274967. -/
theorem rows066 : run test 274960 8 = true := by decide +kernel
/-- Rows 274968 to 274975. -/
theorem rows067 : run test 274968 8 = true := by decide +kernel
/-- Rows 274976 to 274983. -/
theorem rows068 : run test 274976 8 = true := by decide +kernel
/-- Rows 274984 to 274991. -/
theorem rows069 : run test 274984 8 = true := by decide +kernel
/-- Rows 274992 to 274999. -/
theorem rows070 : run test 274992 8 = true := by decide +kernel
/-- Rows 275000 to 275007. -/
theorem rows071 : run test 275000 8 = true := by decide +kernel
/-- Rows 275008 to 275015. -/
theorem rows072 : run test 275008 8 = true := by decide +kernel
/-- Rows 275016 to 275023. -/
theorem rows073 : run test 275016 8 = true := by decide +kernel
/-- Rows 275024 to 275031. -/
theorem rows074 : run test 275024 8 = true := by decide +kernel
/-- Rows 275032 to 275039. -/
theorem rows075 : run test 275032 8 = true := by decide +kernel
/-- Rows 275040 to 275047. -/
theorem rows076 : run test 275040 8 = true := by decide +kernel
/-- Rows 275048 to 275055. -/
theorem rows077 : run test 275048 8 = true := by decide +kernel
/-- Rows 275056 to 275063. -/
theorem rows078 : run test 275056 8 = true := by decide +kernel
/-- Rows 275064 to 275071. -/
theorem rows079 : run test 275064 8 = true := by decide +kernel
/-- Rows 275072 to 275079. -/
theorem rows080 : run test 275072 8 = true := by decide +kernel
/-- Rows 275080 to 275087. -/
theorem rows081 : run test 275080 8 = true := by decide +kernel
/-- Rows 275088 to 275095. -/
theorem rows082 : run test 275088 8 = true := by decide +kernel
/-- Rows 275096 to 275103. -/
theorem rows083 : run test 275096 8 = true := by decide +kernel
/-- Rows 275104 to 275111. -/
theorem rows084 : run test 275104 8 = true := by decide +kernel
/-- Rows 275112 to 275119. -/
theorem rows085 : run test 275112 8 = true := by decide +kernel
/-- Rows 275120 to 275127. -/
theorem rows086 : run test 275120 8 = true := by decide +kernel
/-- Rows 275128 to 275135. -/
theorem rows087 : run test 275128 8 = true := by decide +kernel
/-- Rows 275136 to 275143. -/
theorem rows088 : run test 275136 8 = true := by decide +kernel
/-- Rows 275144 to 275151. -/
theorem rows089 : run test 275144 8 = true := by decide +kernel
/-- Rows 275152 to 275159. -/
theorem rows090 : run test 275152 8 = true := by decide +kernel
/-- Rows 275160 to 275167. -/
theorem rows091 : run test 275160 8 = true := by decide +kernel
/-- Rows 275168 to 275175. -/
theorem rows092 : run test 275168 8 = true := by decide +kernel
/-- Rows 275176 to 275183. -/
theorem rows093 : run test 275176 8 = true := by decide +kernel
/-- Rows 275184 to 275191. -/
theorem rows094 : run test 275184 8 = true := by decide +kernel
/-- Rows 275192 to 275199. -/
theorem rows095 : run test 275192 8 = true := by decide +kernel
/-- Rows 275200 to 275207. -/
theorem rows096 : run test 275200 8 = true := by decide +kernel
/-- Rows 275208 to 275215. -/
theorem rows097 : run test 275208 8 = true := by decide +kernel
/-- Rows 275216 to 275223. -/
theorem rows098 : run test 275216 8 = true := by decide +kernel
/-- Rows 275224 to 275231. -/
theorem rows099 : run test 275224 8 = true := by decide +kernel
/-- Rows 275232 to 275239. -/
theorem rows100 : run test 275232 8 = true := by decide +kernel
/-- Rows 275240 to 275247. -/
theorem rows101 : run test 275240 8 = true := by decide +kernel
/-- Rows 275248 to 275255. -/
theorem rows102 : run test 275248 8 = true := by decide +kernel
/-- Rows 275256 to 275263. -/
theorem rows103 : run test 275256 8 = true := by decide +kernel
/-- Rows 275264 to 275271. -/
theorem rows104 : run test 275264 8 = true := by decide +kernel
/-- Rows 275272 to 275279. -/
theorem rows105 : run test 275272 8 = true := by decide +kernel
/-- Rows 275280 to 275287. -/
theorem rows106 : run test 275280 8 = true := by decide +kernel
/-- Rows 275288 to 275295. -/
theorem rows107 : run test 275288 8 = true := by decide +kernel
/-- Rows 275296 to 275303. -/
theorem rows108 : run test 275296 8 = true := by decide +kernel
/-- Rows 275304 to 275311. -/
theorem rows109 : run test 275304 8 = true := by decide +kernel
/-- Rows 275312 to 275319. -/
theorem rows110 : run test 275312 8 = true := by decide +kernel
/-- Rows 275320 to 275327. -/
theorem rows111 : run test 275320 8 = true := by decide +kernel
/-- Rows 275328 to 275335. -/
theorem rows112 : run test 275328 8 = true := by decide +kernel
/-- Rows 275336 to 275343. -/
theorem rows113 : run test 275336 8 = true := by decide +kernel
/-- Rows 275344 to 275351. -/
theorem rows114 : run test 275344 8 = true := by decide +kernel
/-- Rows 275352 to 275359. -/
theorem rows115 : run test 275352 8 = true := by decide +kernel
/-- Rows 275360 to 275367. -/
theorem rows116 : run test 275360 8 = true := by decide +kernel
/-- Rows 275368 to 275375. -/
theorem rows117 : run test 275368 8 = true := by decide +kernel
/-- Rows 275376 to 275383. -/
theorem rows118 : run test 275376 8 = true := by decide +kernel
/-- Rows 275384 to 275391. -/
theorem rows119 : run test 275384 8 = true := by decide +kernel
/-- Rows 275392 to 275399. -/
theorem rows120 : run test 275392 8 = true := by decide +kernel
/-- Rows 275400 to 275407. -/
theorem rows121 : run test 275400 8 = true := by decide +kernel
/-- Rows 275408 to 275415. -/
theorem rows122 : run test 275408 8 = true := by decide +kernel
/-- Rows 275416 to 275423. -/
theorem rows123 : run test 275416 8 = true := by decide +kernel
/-- Rows 275424 to 275431. -/
theorem rows124 : run test 275424 8 = true := by decide +kernel
/-- Rows 275432 to 275439. -/
theorem rows125 : run test 275432 8 = true := by decide +kernel
/-- Rows 275440 to 275447. -/
theorem rows126 : run test 275440 8 = true := by decide +kernel
/-- Rows 275448 to 275455. -/
theorem rows127 : run test 275448 8 = true := by decide +kernel

/-- Rows 274432 to 274559 pass. -/
theorem upto0016 : Upto test 274432 128 :=
  Upto.nil (p := test) (a := 274432) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 274432 to 274687 pass. -/
theorem upto0032 : Upto test 274432 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 274432 to 274815 pass. -/
theorem upto0048 : Upto test 274432 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 274432 to 274943 pass. -/
theorem upto0064 : Upto test 274432 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 274432 to 275071 pass. -/
theorem upto0080 : Upto test 274432 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 274432 to 275199 pass. -/
theorem upto0096 : Upto test 274432 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 274432 to 275327 pass. -/
theorem upto0112 : Upto test 274432 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 274432 to 275455 pass. -/
theorem rows : Upto test 274432 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part268
