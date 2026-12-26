import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part076
import Growth1324.Upper.Data.Rows.Outputs.Part077
import Growth1324.Upper.Data.Rows.Outputs.Part128
import Growth1324.Upper.Data.Rows.Outputs.Part129
import Growth1324.Upper.Data.Rows.Outputs.Part130

/-! Rows 190464 to 191487 of the row test, window 186 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part186` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part186
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[426,427,428,429,430,737,738,743,744,745,746,747],[186],[53,92,93],
    [5943,5944,5945,5946,5947,5948,5949,5950,5951,5952,5953,5954,5955,5956,5957,5958,5959,5960,5961,5962,5963,5964,
    5965,5966,5967,5968,5969,5970,5971,5972,5973,5974,5975,5976,5977,5978,5979,5980,5981,5982,5983,5984,5985,5986,
    5987,5988,5990,5991,5992,5993,5994,5995,5996,5997,5998,6000,6001,6002,6003,6004,6005,6006,6007,6008,6009,6010,
    6011,6012,6013,6014,6015,6016,6017,6019,6020,6021,6022,6023,6024,6025,6026,6027,6028,6029,6030,6031,6032,6033,
    6034,6035,6036,6037,6038,6039,6040,6041,6042,6043,6044,6045,6046,6047,6048,6049,6050,6051,6052,6053,6054,6055,
    6056,6057,6058,6059,6060,6061,6062,6063,6064,6065,6066,6067,6068,6069,6070,6071,6072,10016,10017,10018,10019,
    10020,10021,10022,10025,10026,10027,10028,10030,10031,10032,10033,10034,10035,10036,10037,10038,10039,10113,10114,
    10115,10116,10117,10118,10119,10121,10122,10123,10124,10125,10126,10127,10128,10129,10130,10131,10132,10133,10134,
    10135,10136,10137,10138,10139,10140,10141,10142,10143,10144,10145,10146,10147,10148,10149,10150,10151,10152,10153,
    10154,10155,10156,10157,10158,10159,10160,10161,10162,10163,10164,10165,10166,10167,10168,10169,10170,10171],[53,
    92,93],[510,511,512,513,708,709,710,718,720],[30],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 737 (.fork 428 (.fork 427 (.fork 426 (.one 426 Edges.chunk00426) (.one 427
    Edges.chunk00427)) (.one 428 Edges.chunk00428)) (.fork 430 (.fork 429 (.one 429 Edges.chunk00429) (.one 430
    Edges.chunk00430)) (.one 737 Edges.chunk00737))) (.fork 744 (.fork 743 (.fork 738 (.one 738 Edges.chunk00738)
    (.one 743 Edges.chunk00743)) (.one 744 Edges.chunk00744)) (.fork 746 (.fork 745 (.one 745 Edges.chunk00745)
    (.one 746 Edges.chunk00746)) (.one 747 Edges.chunk00747))))
  gauge := ChunkTree.get (.one 186 Gauges.chunk00186)
  start := ChunkTree.get (.fork 92 (.fork 53 (.one 53 OutputStarts.chunk00053) (.one 92 OutputStarts.chunk00092))
    (.one 93 OutputStarts.chunk00093))
  out := ChunkTree.get (.fork 6048 (.fork 5995 (.fork 5968 (.fork 5955 (.fork 5949 (.fork 5946 (.fork 5944
    (.fork 5943 (.one 5943 Outputs.chunk05943) (.one 5944 Outputs.chunk05944)) (.fork 5945 (.one 5945
    Outputs.chunk05945) (.one 5946 Outputs.chunk05946))) (.fork 5948 (.fork 5947 (.one 5947 Outputs.chunk05947)
    (.one 5948 Outputs.chunk05948)) (.one 5949 Outputs.chunk05949))) (.fork 5952 (.fork 5951 (.fork 5950 (.one 5950
    Outputs.chunk05950) (.one 5951 Outputs.chunk05951)) (.one 5952 Outputs.chunk05952)) (.fork 5954 (.fork 5953
    (.one 5953 Outputs.chunk05953) (.one 5954 Outputs.chunk05954)) (.one 5955 Outputs.chunk05955)))) (.fork 5962
    (.fork 5959 (.fork 5957 (.fork 5956 (.one 5956 Outputs.chunk05956) (.one 5957 Outputs.chunk05957)) (.fork 5958
    (.one 5958 Outputs.chunk05958) (.one 5959 Outputs.chunk05959))) (.fork 5961 (.fork 5960 (.one 5960
    Outputs.chunk05960) (.one 5961 Outputs.chunk05961)) (.one 5962 Outputs.chunk05962))) (.fork 5965 (.fork 5964
    (.fork 5963 (.one 5963 Outputs.chunk05963) (.one 5964 Outputs.chunk05964)) (.one 5965 Outputs.chunk05965))
    (.fork 5967 (.fork 5966 (.one 5966 Outputs.chunk05966) (.one 5967 Outputs.chunk05967)) (.one 5968
    Outputs.chunk05968))))) (.fork 5981 (.fork 5975 (.fork 5972 (.fork 5970 (.fork 5969 (.one 5969
    Outputs.chunk05969) (.one 5970 Outputs.chunk05970)) (.fork 5971 (.one 5971 Outputs.chunk05971) (.one 5972
    Outputs.chunk05972))) (.fork 5974 (.fork 5973 (.one 5973 Outputs.chunk05973) (.one 5974 Outputs.chunk05974))
    (.one 5975 Outputs.chunk05975))) (.fork 5978 (.fork 5977 (.fork 5976 (.one 5976 Outputs.chunk05976) (.one 5977
    Outputs.chunk05977)) (.one 5978 Outputs.chunk05978)) (.fork 5980 (.fork 5979 (.one 5979 Outputs.chunk05979)
    (.one 5980 Outputs.chunk05980)) (.one 5981 Outputs.chunk05981)))) (.fork 5988 (.fork 5985 (.fork 5983 (.fork 5982
    (.one 5982 Outputs.chunk05982) (.one 5983 Outputs.chunk05983)) (.fork 5984 (.one 5984 Outputs.chunk05984)
    (.one 5985 Outputs.chunk05985))) (.fork 5987 (.fork 5986 (.one 5986 Outputs.chunk05986) (.one 5987
    Outputs.chunk05987)) (.one 5988 Outputs.chunk05988))) (.fork 5992 (.fork 5991 (.fork 5990 (.one 5990
    Outputs.chunk05990) (.one 5991 Outputs.chunk05991)) (.one 5992 Outputs.chunk05992)) (.fork 5994 (.fork 5993
    (.one 5993 Outputs.chunk05993) (.one 5994 Outputs.chunk05994)) (.one 5995 Outputs.chunk05995)))))) (.fork 6023
    (.fork 6009 (.fork 6003 (.fork 6000 (.fork 5997 (.fork 5996 (.one 5996 Outputs.chunk05996) (.one 5997
    Outputs.chunk05997)) (.fork 5998 (.one 5998 Outputs.chunk05998) (.one 6000 Outputs.chunk06000))) (.fork 6002
    (.fork 6001 (.one 6001 Outputs.chunk06001) (.one 6002 Outputs.chunk06002)) (.one 6003 Outputs.chunk06003)))
    (.fork 6006 (.fork 6005 (.fork 6004 (.one 6004 Outputs.chunk06004) (.one 6005 Outputs.chunk06005)) (.one 6006
    Outputs.chunk06006)) (.fork 6008 (.fork 6007 (.one 6007 Outputs.chunk06007) (.one 6008 Outputs.chunk06008))
    (.one 6009 Outputs.chunk06009)))) (.fork 6016 (.fork 6013 (.fork 6011 (.fork 6010 (.one 6010 Outputs.chunk06010)
    (.one 6011 Outputs.chunk06011)) (.fork 6012 (.one 6012 Outputs.chunk06012) (.one 6013 Outputs.chunk06013)))
    (.fork 6015 (.fork 6014 (.one 6014 Outputs.chunk06014) (.one 6015 Outputs.chunk06015)) (.one 6016
    Outputs.chunk06016))) (.fork 6020 (.fork 6019 (.fork 6017 (.one 6017 Outputs.chunk06017) (.one 6019
    Outputs.chunk06019)) (.one 6020 Outputs.chunk06020)) (.fork 6022 (.fork 6021 (.one 6021 Outputs.chunk06021)
    (.one 6022 Outputs.chunk06022)) (.one 6023 Outputs.chunk06023))))) (.fork 6036 (.fork 6030 (.fork 6027
    (.fork 6025 (.fork 6024 (.one 6024 Outputs.chunk06024) (.one 6025 Outputs.chunk06025)) (.fork 6026 (.one 6026
    Outputs.chunk06026) (.one 6027 Outputs.chunk06027))) (.fork 6029 (.fork 6028 (.one 6028 Outputs.chunk06028)
    (.one 6029 Outputs.chunk06029)) (.one 6030 Outputs.chunk06030))) (.fork 6033 (.fork 6032 (.fork 6031 (.one 6031
    Outputs.chunk06031) (.one 6032 Outputs.chunk06032)) (.one 6033 Outputs.chunk06033)) (.fork 6035 (.fork 6034
    (.one 6034 Outputs.chunk06034) (.one 6035 Outputs.chunk06035)) (.one 6036 Outputs.chunk06036)))) (.fork 6042
    (.fork 6039 (.fork 6038 (.fork 6037 (.one 6037 Outputs.chunk06037) (.one 6038 Outputs.chunk06038)) (.one 6039
    Outputs.chunk06039)) (.fork 6041 (.fork 6040 (.one 6040 Outputs.chunk06040) (.one 6041 Outputs.chunk06041))
    (.one 6042 Outputs.chunk06042))) (.fork 6045 (.fork 6044 (.fork 6043 (.one 6043 Outputs.chunk06043) (.one 6044
    Outputs.chunk06044)) (.one 6045 Outputs.chunk06045)) (.fork 6047 (.fork 6046 (.one 6046 Outputs.chunk06046)
    (.one 6047 Outputs.chunk06047)) (.one 6048 Outputs.chunk06048))))))) (.fork 10119 (.fork 10017 (.fork 6061
    (.fork 6055 (.fork 6052 (.fork 6050 (.fork 6049 (.one 6049 Outputs.chunk06049) (.one 6050 Outputs.chunk06050))
    (.fork 6051 (.one 6051 Outputs.chunk06051) (.one 6052 Outputs.chunk06052))) (.fork 6054 (.fork 6053 (.one 6053
    Outputs.chunk06053) (.one 6054 Outputs.chunk06054)) (.one 6055 Outputs.chunk06055))) (.fork 6058 (.fork 6057
    (.fork 6056 (.one 6056 Outputs.chunk06056) (.one 6057 Outputs.chunk06057)) (.one 6058 Outputs.chunk06058))
    (.fork 6060 (.fork 6059 (.one 6059 Outputs.chunk06059) (.one 6060 Outputs.chunk06060)) (.one 6061
    Outputs.chunk06061)))) (.fork 6068 (.fork 6065 (.fork 6063 (.fork 6062 (.one 6062 Outputs.chunk06062) (.one 6063
    Outputs.chunk06063)) (.fork 6064 (.one 6064 Outputs.chunk06064) (.one 6065 Outputs.chunk06065))) (.fork 6067
    (.fork 6066 (.one 6066 Outputs.chunk06066) (.one 6067 Outputs.chunk06067)) (.one 6068 Outputs.chunk06068)))
    (.fork 6071 (.fork 6070 (.fork 6069 (.one 6069 Outputs.chunk06069) (.one 6070 Outputs.chunk06070)) (.one 6071
    Outputs.chunk06071)) (.fork 10016 (.fork 6072 (.one 6072 Outputs.chunk06072) (.one 10016 Outputs.chunk10016))
    (.one 10017 Outputs.chunk10017))))) (.fork 10033 (.fork 10026 (.fork 10021 (.fork 10019 (.fork 10018 (.one 10018
    Outputs.chunk10018) (.one 10019 Outputs.chunk10019)) (.fork 10020 (.one 10020 Outputs.chunk10020) (.one 10021
    Outputs.chunk10021))) (.fork 10025 (.fork 10022 (.one 10022 Outputs.chunk10022) (.one 10025 Outputs.chunk10025))
    (.one 10026 Outputs.chunk10026))) (.fork 10030 (.fork 10028 (.fork 10027 (.one 10027 Outputs.chunk10027)
    (.one 10028 Outputs.chunk10028)) (.one 10030 Outputs.chunk10030)) (.fork 10032 (.fork 10031 (.one 10031
    Outputs.chunk10031) (.one 10032 Outputs.chunk10032)) (.one 10033 Outputs.chunk10033)))) (.fork 10113 (.fork 10037
    (.fork 10035 (.fork 10034 (.one 10034 Outputs.chunk10034) (.one 10035 Outputs.chunk10035)) (.fork 10036
    (.one 10036 Outputs.chunk10036) (.one 10037 Outputs.chunk10037))) (.fork 10039 (.fork 10038 (.one 10038
    Outputs.chunk10038) (.one 10039 Outputs.chunk10039)) (.one 10113 Outputs.chunk10113))) (.fork 10116 (.fork 10115
    (.fork 10114 (.one 10114 Outputs.chunk10114) (.one 10115 Outputs.chunk10115)) (.one 10116 Outputs.chunk10116))
    (.fork 10118 (.fork 10117 (.one 10117 Outputs.chunk10117) (.one 10118 Outputs.chunk10118)) (.one 10119
    Outputs.chunk10119)))))) (.fork 10146 (.fork 10133 (.fork 10127 (.fork 10124 (.fork 10122 (.fork 10121
    (.one 10121 Outputs.chunk10121) (.one 10122 Outputs.chunk10122)) (.fork 10123 (.one 10123 Outputs.chunk10123)
    (.one 10124 Outputs.chunk10124))) (.fork 10126 (.fork 10125 (.one 10125 Outputs.chunk10125) (.one 10126
    Outputs.chunk10126)) (.one 10127 Outputs.chunk10127))) (.fork 10130 (.fork 10129 (.fork 10128 (.one 10128
    Outputs.chunk10128) (.one 10129 Outputs.chunk10129)) (.one 10130 Outputs.chunk10130)) (.fork 10132 (.fork 10131
    (.one 10131 Outputs.chunk10131) (.one 10132 Outputs.chunk10132)) (.one 10133 Outputs.chunk10133)))) (.fork 10140
    (.fork 10137 (.fork 10135 (.fork 10134 (.one 10134 Outputs.chunk10134) (.one 10135 Outputs.chunk10135))
    (.fork 10136 (.one 10136 Outputs.chunk10136) (.one 10137 Outputs.chunk10137))) (.fork 10139 (.fork 10138
    (.one 10138 Outputs.chunk10138) (.one 10139 Outputs.chunk10139)) (.one 10140 Outputs.chunk10140))) (.fork 10143
    (.fork 10142 (.fork 10141 (.one 10141 Outputs.chunk10141) (.one 10142 Outputs.chunk10142)) (.one 10143
    Outputs.chunk10143)) (.fork 10145 (.fork 10144 (.one 10144 Outputs.chunk10144) (.one 10145 Outputs.chunk10145))
    (.one 10146 Outputs.chunk10146))))) (.fork 10159 (.fork 10153 (.fork 10150 (.fork 10148 (.fork 10147 (.one 10147
    Outputs.chunk10147) (.one 10148 Outputs.chunk10148)) (.fork 10149 (.one 10149 Outputs.chunk10149) (.one 10150
    Outputs.chunk10150))) (.fork 10152 (.fork 10151 (.one 10151 Outputs.chunk10151) (.one 10152 Outputs.chunk10152))
    (.one 10153 Outputs.chunk10153))) (.fork 10156 (.fork 10155 (.fork 10154 (.one 10154 Outputs.chunk10154)
    (.one 10155 Outputs.chunk10155)) (.one 10156 Outputs.chunk10156)) (.fork 10158 (.fork 10157 (.one 10157
    Outputs.chunk10157) (.one 10158 Outputs.chunk10158)) (.one 10159 Outputs.chunk10159)))) (.fork 10165 (.fork 10162
    (.fork 10161 (.fork 10160 (.one 10160 Outputs.chunk10160) (.one 10161 Outputs.chunk10161)) (.one 10162
    Outputs.chunk10162)) (.fork 10164 (.fork 10163 (.one 10163 Outputs.chunk10163) (.one 10164 Outputs.chunk10164))
    (.one 10165 Outputs.chunk10165))) (.fork 10168 (.fork 10167 (.fork 10166 (.one 10166 Outputs.chunk10166)
    (.one 10167 Outputs.chunk10167)) (.one 10168 Outputs.chunk10168)) (.fork 10170 (.fork 10169 (.one 10169
    Outputs.chunk10169) (.one 10170 Outputs.chunk10170)) (.one 10171 Outputs.chunk10171))))))))
  cstart := ChunkTree.get (.fork 92 (.fork 53 (.one 53 CopyStarts.chunk00053) (.one 92 CopyStarts.chunk00092))
    (.one 93 CopyStarts.chunk00093))
  copy := ChunkTree.get (.fork 708 (.fork 512 (.fork 511 (.fork 510 (.one 510 Copies.chunk00510) (.one 511
    Copies.chunk00511)) (.one 512 Copies.chunk00512)) (.fork 513 (.one 513 Copies.chunk00513) (.one 708
    Copies.chunk00708))) (.fork 710 (.fork 709 (.one 709 Copies.chunk00709) (.one 710 Copies.chunk00710)) (.fork 718
    (.one 718 Copies.chunk00718) (.one 720 Copies.chunk00720))))
  label := ChunkTree.get (.one 30 Labels.chunk00030)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 190464 to 190471. -/
theorem rows000 : run test 190464 8 = true := by decide +kernel
/-- Rows 190472 to 190479. -/
theorem rows001 : run test 190472 8 = true := by decide +kernel
/-- Rows 190480 to 190487. -/
theorem rows002 : run test 190480 8 = true := by decide +kernel
/-- Rows 190488 to 190495. -/
theorem rows003 : run test 190488 8 = true := by decide +kernel
/-- Rows 190496 to 190503. -/
theorem rows004 : run test 190496 8 = true := by decide +kernel
/-- Rows 190504 to 190511. -/
theorem rows005 : run test 190504 8 = true := by decide +kernel
/-- Rows 190512 to 190519. -/
theorem rows006 : run test 190512 8 = true := by decide +kernel
/-- Rows 190520 to 190527. -/
theorem rows007 : run test 190520 8 = true := by decide +kernel
/-- Rows 190528 to 190535. -/
theorem rows008 : run test 190528 8 = true := by decide +kernel
/-- Rows 190536 to 190543. -/
theorem rows009 : run test 190536 8 = true := by decide +kernel
/-- Rows 190544 to 190551. -/
theorem rows010 : run test 190544 8 = true := by decide +kernel
/-- Rows 190552 to 190559. -/
theorem rows011 : run test 190552 8 = true := by decide +kernel
/-- Rows 190560 to 190567. -/
theorem rows012 : run test 190560 8 = true := by decide +kernel
/-- Rows 190568 to 190575. -/
theorem rows013 : run test 190568 8 = true := by decide +kernel
/-- Rows 190576 to 190583. -/
theorem rows014 : run test 190576 8 = true := by decide +kernel
/-- Rows 190584 to 190591. -/
theorem rows015 : run test 190584 8 = true := by decide +kernel
/-- Rows 190592 to 190599. -/
theorem rows016 : run test 190592 8 = true := by decide +kernel
/-- Rows 190600 to 190607. -/
theorem rows017 : run test 190600 8 = true := by decide +kernel
/-- Rows 190608 to 190615. -/
theorem rows018 : run test 190608 8 = true := by decide +kernel
/-- Rows 190616 to 190623. -/
theorem rows019 : run test 190616 8 = true := by decide +kernel
/-- Rows 190624 to 190631. -/
theorem rows020 : run test 190624 8 = true := by decide +kernel
/-- Rows 190632 to 190639. -/
theorem rows021 : run test 190632 8 = true := by decide +kernel
/-- Rows 190640 to 190647. -/
theorem rows022 : run test 190640 8 = true := by decide +kernel
/-- Rows 190648 to 190655. -/
theorem rows023 : run test 190648 8 = true := by decide +kernel
/-- Rows 190656 to 190663. -/
theorem rows024 : run test 190656 8 = true := by decide +kernel
/-- Rows 190664 to 190671. -/
theorem rows025 : run test 190664 8 = true := by decide +kernel
/-- Rows 190672 to 190679. -/
theorem rows026 : run test 190672 8 = true := by decide +kernel
/-- Rows 190680 to 190687. -/
theorem rows027 : run test 190680 8 = true := by decide +kernel
/-- Rows 190688 to 190695. -/
theorem rows028 : run test 190688 8 = true := by decide +kernel
/-- Rows 190696 to 190703. -/
theorem rows029 : run test 190696 8 = true := by decide +kernel
/-- Rows 190704 to 190711. -/
theorem rows030 : run test 190704 8 = true := by decide +kernel
/-- Rows 190712 to 190719. -/
theorem rows031 : run test 190712 8 = true := by decide +kernel
/-- Rows 190720 to 190727. -/
theorem rows032 : run test 190720 8 = true := by decide +kernel
/-- Rows 190728 to 190735. -/
theorem rows033 : run test 190728 8 = true := by decide +kernel
/-- Rows 190736 to 190743. -/
theorem rows034 : run test 190736 8 = true := by decide +kernel
/-- Rows 190744 to 190751. -/
theorem rows035 : run test 190744 8 = true := by decide +kernel
/-- Rows 190752 to 190759. -/
theorem rows036 : run test 190752 8 = true := by decide +kernel
/-- Rows 190760 to 190767. -/
theorem rows037 : run test 190760 8 = true := by decide +kernel
/-- Rows 190768 to 190775. -/
theorem rows038 : run test 190768 8 = true := by decide +kernel
/-- Rows 190776 to 190783. -/
theorem rows039 : run test 190776 8 = true := by decide +kernel
/-- Rows 190784 to 190791. -/
theorem rows040 : run test 190784 8 = true := by decide +kernel
/-- Rows 190792 to 190799. -/
theorem rows041 : run test 190792 8 = true := by decide +kernel
/-- Rows 190800 to 190807. -/
theorem rows042 : run test 190800 8 = true := by decide +kernel
/-- Rows 190808 to 190815. -/
theorem rows043 : run test 190808 8 = true := by decide +kernel
/-- Rows 190816 to 190823. -/
theorem rows044 : run test 190816 8 = true := by decide +kernel
/-- Rows 190824 to 190831. -/
theorem rows045 : run test 190824 8 = true := by decide +kernel
/-- Rows 190832 to 190839. -/
theorem rows046 : run test 190832 8 = true := by decide +kernel
/-- Rows 190840 to 190847. -/
theorem rows047 : run test 190840 8 = true := by decide +kernel
/-- Rows 190848 to 190855. -/
theorem rows048 : run test 190848 8 = true := by decide +kernel
/-- Rows 190856 to 190863. -/
theorem rows049 : run test 190856 8 = true := by decide +kernel
/-- Rows 190864 to 190871. -/
theorem rows050 : run test 190864 8 = true := by decide +kernel
/-- Rows 190872 to 190879. -/
theorem rows051 : run test 190872 8 = true := by decide +kernel
/-- Rows 190880 to 190887. -/
theorem rows052 : run test 190880 8 = true := by decide +kernel
/-- Rows 190888 to 190895. -/
theorem rows053 : run test 190888 8 = true := by decide +kernel
/-- Rows 190896 to 190903. -/
theorem rows054 : run test 190896 8 = true := by decide +kernel
/-- Rows 190904 to 190911. -/
theorem rows055 : run test 190904 8 = true := by decide +kernel
/-- Rows 190912 to 190919. -/
theorem rows056 : run test 190912 8 = true := by decide +kernel
/-- Rows 190920 to 190927. -/
theorem rows057 : run test 190920 8 = true := by decide +kernel
/-- Rows 190928 to 190935. -/
theorem rows058 : run test 190928 8 = true := by decide +kernel
/-- Rows 190936 to 190943. -/
theorem rows059 : run test 190936 8 = true := by decide +kernel
/-- Rows 190944 to 190951. -/
theorem rows060 : run test 190944 8 = true := by decide +kernel
/-- Rows 190952 to 190959. -/
theorem rows061 : run test 190952 8 = true := by decide +kernel
/-- Rows 190960 to 190967. -/
theorem rows062 : run test 190960 8 = true := by decide +kernel
/-- Rows 190968 to 190975. -/
theorem rows063 : run test 190968 8 = true := by decide +kernel
/-- Rows 190976 to 190983. -/
theorem rows064 : run test 190976 8 = true := by decide +kernel
/-- Rows 190984 to 190991. -/
theorem rows065 : run test 190984 8 = true := by decide +kernel
/-- Rows 190992 to 190999. -/
theorem rows066 : run test 190992 8 = true := by decide +kernel
/-- Rows 191000 to 191007. -/
theorem rows067 : run test 191000 8 = true := by decide +kernel
/-- Rows 191008 to 191015. -/
theorem rows068 : run test 191008 8 = true := by decide +kernel
/-- Rows 191016 to 191023. -/
theorem rows069 : run test 191016 8 = true := by decide +kernel
/-- Rows 191024 to 191031. -/
theorem rows070 : run test 191024 8 = true := by decide +kernel
/-- Rows 191032 to 191039. -/
theorem rows071 : run test 191032 8 = true := by decide +kernel
/-- Rows 191040 to 191047. -/
theorem rows072 : run test 191040 8 = true := by decide +kernel
/-- Rows 191048 to 191055. -/
theorem rows073 : run test 191048 8 = true := by decide +kernel
/-- Rows 191056 to 191063. -/
theorem rows074 : run test 191056 8 = true := by decide +kernel
/-- Rows 191064 to 191071. -/
theorem rows075 : run test 191064 8 = true := by decide +kernel
/-- Rows 191072 to 191079. -/
theorem rows076 : run test 191072 8 = true := by decide +kernel
/-- Rows 191080 to 191087. -/
theorem rows077 : run test 191080 8 = true := by decide +kernel
/-- Rows 191088 to 191095. -/
theorem rows078 : run test 191088 8 = true := by decide +kernel
/-- Rows 191096 to 191103. -/
theorem rows079 : run test 191096 8 = true := by decide +kernel
/-- Rows 191104 to 191111. -/
theorem rows080 : run test 191104 8 = true := by decide +kernel
/-- Rows 191112 to 191119. -/
theorem rows081 : run test 191112 8 = true := by decide +kernel
/-- Rows 191120 to 191127. -/
theorem rows082 : run test 191120 8 = true := by decide +kernel
/-- Rows 191128 to 191135. -/
theorem rows083 : run test 191128 8 = true := by decide +kernel
/-- Rows 191136 to 191143. -/
theorem rows084 : run test 191136 8 = true := by decide +kernel
/-- Rows 191144 to 191151. -/
theorem rows085 : run test 191144 8 = true := by decide +kernel
/-- Rows 191152 to 191159. -/
theorem rows086 : run test 191152 8 = true := by decide +kernel
/-- Rows 191160 to 191167. -/
theorem rows087 : run test 191160 8 = true := by decide +kernel
/-- Rows 191168 to 191175. -/
theorem rows088 : run test 191168 8 = true := by decide +kernel
/-- Rows 191176 to 191183. -/
theorem rows089 : run test 191176 8 = true := by decide +kernel
/-- Rows 191184 to 191191. -/
theorem rows090 : run test 191184 8 = true := by decide +kernel
/-- Rows 191192 to 191199. -/
theorem rows091 : run test 191192 8 = true := by decide +kernel
/-- Rows 191200 to 191207. -/
theorem rows092 : run test 191200 8 = true := by decide +kernel
/-- Rows 191208 to 191215. -/
theorem rows093 : run test 191208 8 = true := by decide +kernel
/-- Rows 191216 to 191223. -/
theorem rows094 : run test 191216 8 = true := by decide +kernel
/-- Rows 191224 to 191231. -/
theorem rows095 : run test 191224 8 = true := by decide +kernel
/-- Rows 191232 to 191239. -/
theorem rows096 : run test 191232 8 = true := by decide +kernel
/-- Rows 191240 to 191247. -/
theorem rows097 : run test 191240 8 = true := by decide +kernel
/-- Rows 191248 to 191255. -/
theorem rows098 : run test 191248 8 = true := by decide +kernel
/-- Rows 191256 to 191263. -/
theorem rows099 : run test 191256 8 = true := by decide +kernel
/-- Rows 191264 to 191271. -/
theorem rows100 : run test 191264 8 = true := by decide +kernel
/-- Rows 191272 to 191279. -/
theorem rows101 : run test 191272 8 = true := by decide +kernel
/-- Rows 191280 to 191287. -/
theorem rows102 : run test 191280 8 = true := by decide +kernel
/-- Rows 191288 to 191295. -/
theorem rows103 : run test 191288 8 = true := by decide +kernel
/-- Rows 191296 to 191303. -/
theorem rows104 : run test 191296 8 = true := by decide +kernel
/-- Rows 191304 to 191311. -/
theorem rows105 : run test 191304 8 = true := by decide +kernel
/-- Rows 191312 to 191319. -/
theorem rows106 : run test 191312 8 = true := by decide +kernel
/-- Rows 191320 to 191327. -/
theorem rows107 : run test 191320 8 = true := by decide +kernel
/-- Rows 191328 to 191335. -/
theorem rows108 : run test 191328 8 = true := by decide +kernel
/-- Rows 191336 to 191343. -/
theorem rows109 : run test 191336 8 = true := by decide +kernel
/-- Rows 191344 to 191351. -/
theorem rows110 : run test 191344 8 = true := by decide +kernel
/-- Rows 191352 to 191359. -/
theorem rows111 : run test 191352 8 = true := by decide +kernel
/-- Rows 191360 to 191367. -/
theorem rows112 : run test 191360 8 = true := by decide +kernel
/-- Rows 191368 to 191375. -/
theorem rows113 : run test 191368 8 = true := by decide +kernel
/-- Rows 191376 to 191383. -/
theorem rows114 : run test 191376 8 = true := by decide +kernel
/-- Rows 191384 to 191391. -/
theorem rows115 : run test 191384 8 = true := by decide +kernel
/-- Rows 191392 to 191399. -/
theorem rows116 : run test 191392 8 = true := by decide +kernel
/-- Rows 191400 to 191407. -/
theorem rows117 : run test 191400 8 = true := by decide +kernel
/-- Rows 191408 to 191415. -/
theorem rows118 : run test 191408 8 = true := by decide +kernel
/-- Rows 191416 to 191423. -/
theorem rows119 : run test 191416 8 = true := by decide +kernel
/-- Rows 191424 to 191431. -/
theorem rows120 : run test 191424 8 = true := by decide +kernel
/-- Rows 191432 to 191439. -/
theorem rows121 : run test 191432 8 = true := by decide +kernel
/-- Rows 191440 to 191447. -/
theorem rows122 : run test 191440 8 = true := by decide +kernel
/-- Rows 191448 to 191455. -/
theorem rows123 : run test 191448 8 = true := by decide +kernel
/-- Rows 191456 to 191463. -/
theorem rows124 : run test 191456 8 = true := by decide +kernel
/-- Rows 191464 to 191471. -/
theorem rows125 : run test 191464 8 = true := by decide +kernel
/-- Rows 191472 to 191479. -/
theorem rows126 : run test 191472 8 = true := by decide +kernel
/-- Rows 191480 to 191487. -/
theorem rows127 : run test 191480 8 = true := by decide +kernel

/-- Rows 190464 to 190591 pass. -/
theorem upto0016 : Upto test 190464 128 :=
  Upto.nil (p := test) (a := 190464) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 190464 to 190719 pass. -/
theorem upto0032 : Upto test 190464 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 190464 to 190847 pass. -/
theorem upto0048 : Upto test 190464 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 190464 to 190975 pass. -/
theorem upto0064 : Upto test 190464 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 190464 to 191103 pass. -/
theorem upto0080 : Upto test 190464 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 190464 to 191231 pass. -/
theorem upto0096 : Upto test 190464 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 190464 to 191359 pass. -/
theorem upto0112 : Upto test 190464 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 190464 to 191487 pass. -/
theorem rows : Upto test 190464 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part186
