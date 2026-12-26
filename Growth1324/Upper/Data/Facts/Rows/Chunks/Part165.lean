import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part102
import Growth1324.Upper.Data.Rows.Outputs.Part103
import Growth1324.Upper.Data.Rows.Outputs.Part104
import Growth1324.Upper.Data.Rows.Outputs.Part105
import Growth1324.Upper.Data.Rows.Outputs.Part115
import Growth1324.Upper.Data.Rows.Outputs.Part117

/-! Rows 168960 to 169983 of the row test, window 165 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part165` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part165
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[545,546,547,548,561,562,640,642,659,660,661,662,663],[165],[68,70,80,
    82,83],[7969,7970,7971,7972,7973,7974,7975,7976,7977,7978,7979,7980,7981,7982,7983,7984,7985,7986,7987,7988,7989,
    7990,7991,7992,7993,7994,7995,7996,7997,7998,7999,8000,8001,8002,8003,8004,8005,8006,8007,8008,8009,8010,8011,
    8012,8013,8014,8015,8016,8017,8018,8019,8020,8021,8022,8023,8024,8025,8026,8027,8028,8029,8030,8031,8032,8033,
    8034,8035,8036,8037,8038,8039,8040,8041,8042,8043,8044,8045,8046,8047,8048,8049,8050,8051,8052,8053,8054,8055,
    8056,8057,8058,8059,8154,8155,8156,8157,8158,8159,8160,8161,8162,8163,8164,8165,8166,8167,8168,8169,8170,8171,
    8172,8173,8174,8175,8176,8177,8178,8179,8180,8181,8182,8183,8184,8185,8186,8187,8188,8189,8190,8191,8974,8975,
    8976,8977,8978,8979,8981,8982,8983,8984,8985,8986,9001,9003,9004,9005,9139,9140,9141,9142,9143,9144,9145,9146,
    9147,9148,9149,9150,9151,9152,9153,9154,9155,9156,9157,9158,9159,9160,9161,9162,9163,9164,9165,9166,9167,9168,
    9169],[68,70,80,82,83],[582,583,584,585,586,611,613],[20],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 640 (.fork 548 (.fork 546 (.fork 545 (.one 545 Edges.chunk00545) (.one 546
    Edges.chunk00546)) (.fork 547 (.one 547 Edges.chunk00547) (.one 548 Edges.chunk00548))) (.fork 562 (.fork 561
    (.one 561 Edges.chunk00561) (.one 562 Edges.chunk00562)) (.one 640 Edges.chunk00640))) (.fork 660 (.fork 659
    (.fork 642 (.one 642 Edges.chunk00642) (.one 659 Edges.chunk00659)) (.one 660 Edges.chunk00660)) (.fork 662
    (.fork 661 (.one 661 Edges.chunk00661) (.one 662 Edges.chunk00662)) (.one 663 Edges.chunk00663))))
  gauge := ChunkTree.get (.one 165 Gauges.chunk00165)
  start := ChunkTree.get (.fork 80 (.fork 70 (.fork 68 (.one 68 OutputStarts.chunk00068) (.one 70
    OutputStarts.chunk00070)) (.one 80 OutputStarts.chunk00080)) (.fork 82 (.one 82 OutputStarts.chunk00082) (.one 83
    OutputStarts.chunk00083)))
  out := ChunkTree.get (.fork 8056 (.fork 8012 (.fork 7990 (.fork 7979 (.fork 7974 (.fork 7971 (.fork 7970
    (.fork 7969 (.one 7969 Outputs.chunk07969) (.one 7970 Outputs.chunk07970)) (.one 7971 Outputs.chunk07971))
    (.fork 7973 (.fork 7972 (.one 7972 Outputs.chunk07972) (.one 7973 Outputs.chunk07973)) (.one 7974
    Outputs.chunk07974))) (.fork 7977 (.fork 7976 (.fork 7975 (.one 7975 Outputs.chunk07975) (.one 7976
    Outputs.chunk07976)) (.one 7977 Outputs.chunk07977)) (.fork 7978 (.one 7978 Outputs.chunk07978) (.one 7979
    Outputs.chunk07979)))) (.fork 7985 (.fork 7982 (.fork 7981 (.fork 7980 (.one 7980 Outputs.chunk07980) (.one 7981
    Outputs.chunk07981)) (.one 7982 Outputs.chunk07982)) (.fork 7984 (.fork 7983 (.one 7983 Outputs.chunk07983)
    (.one 7984 Outputs.chunk07984)) (.one 7985 Outputs.chunk07985))) (.fork 7988 (.fork 7987 (.fork 7986 (.one 7986
    Outputs.chunk07986) (.one 7987 Outputs.chunk07987)) (.one 7988 Outputs.chunk07988)) (.fork 7989 (.one 7989
    Outputs.chunk07989) (.one 7990 Outputs.chunk07990))))) (.fork 8001 (.fork 7996 (.fork 7993 (.fork 7992
    (.fork 7991 (.one 7991 Outputs.chunk07991) (.one 7992 Outputs.chunk07992)) (.one 7993 Outputs.chunk07993))
    (.fork 7995 (.fork 7994 (.one 7994 Outputs.chunk07994) (.one 7995 Outputs.chunk07995)) (.one 7996
    Outputs.chunk07996))) (.fork 7999 (.fork 7998 (.fork 7997 (.one 7997 Outputs.chunk07997) (.one 7998
    Outputs.chunk07998)) (.one 7999 Outputs.chunk07999)) (.fork 8000 (.one 8000 Outputs.chunk08000) (.one 8001
    Outputs.chunk08001)))) (.fork 8007 (.fork 8004 (.fork 8003 (.fork 8002 (.one 8002 Outputs.chunk08002) (.one 8003
    Outputs.chunk08003)) (.one 8004 Outputs.chunk08004)) (.fork 8006 (.fork 8005 (.one 8005 Outputs.chunk08005)
    (.one 8006 Outputs.chunk08006)) (.one 8007 Outputs.chunk08007))) (.fork 8010 (.fork 8009 (.fork 8008 (.one 8008
    Outputs.chunk08008) (.one 8009 Outputs.chunk08009)) (.one 8010 Outputs.chunk08010)) (.fork 8011 (.one 8011
    Outputs.chunk08011) (.one 8012 Outputs.chunk08012)))))) (.fork 8034 (.fork 8023 (.fork 8018 (.fork 8015
    (.fork 8014 (.fork 8013 (.one 8013 Outputs.chunk08013) (.one 8014 Outputs.chunk08014)) (.one 8015
    Outputs.chunk08015)) (.fork 8017 (.fork 8016 (.one 8016 Outputs.chunk08016) (.one 8017 Outputs.chunk08017))
    (.one 8018 Outputs.chunk08018))) (.fork 8021 (.fork 8020 (.fork 8019 (.one 8019 Outputs.chunk08019) (.one 8020
    Outputs.chunk08020)) (.one 8021 Outputs.chunk08021)) (.fork 8022 (.one 8022 Outputs.chunk08022) (.one 8023
    Outputs.chunk08023)))) (.fork 8029 (.fork 8026 (.fork 8025 (.fork 8024 (.one 8024 Outputs.chunk08024) (.one 8025
    Outputs.chunk08025)) (.one 8026 Outputs.chunk08026)) (.fork 8028 (.fork 8027 (.one 8027 Outputs.chunk08027)
    (.one 8028 Outputs.chunk08028)) (.one 8029 Outputs.chunk08029))) (.fork 8032 (.fork 8031 (.fork 8030 (.one 8030
    Outputs.chunk08030) (.one 8031 Outputs.chunk08031)) (.one 8032 Outputs.chunk08032)) (.fork 8033 (.one 8033
    Outputs.chunk08033) (.one 8034 Outputs.chunk08034))))) (.fork 8045 (.fork 8040 (.fork 8037 (.fork 8036
    (.fork 8035 (.one 8035 Outputs.chunk08035) (.one 8036 Outputs.chunk08036)) (.one 8037 Outputs.chunk08037))
    (.fork 8039 (.fork 8038 (.one 8038 Outputs.chunk08038) (.one 8039 Outputs.chunk08039)) (.one 8040
    Outputs.chunk08040))) (.fork 8043 (.fork 8042 (.fork 8041 (.one 8041 Outputs.chunk08041) (.one 8042
    Outputs.chunk08042)) (.one 8043 Outputs.chunk08043)) (.fork 8044 (.one 8044 Outputs.chunk08044) (.one 8045
    Outputs.chunk08045)))) (.fork 8051 (.fork 8048 (.fork 8047 (.fork 8046 (.one 8046 Outputs.chunk08046) (.one 8047
    Outputs.chunk08047)) (.one 8048 Outputs.chunk08048)) (.fork 8050 (.fork 8049 (.one 8049 Outputs.chunk08049)
    (.one 8050 Outputs.chunk08050)) (.one 8051 Outputs.chunk08051))) (.fork 8054 (.fork 8053 (.fork 8052 (.one 8052
    Outputs.chunk08052) (.one 8053 Outputs.chunk08053)) (.one 8054 Outputs.chunk08054)) (.fork 8055 (.one 8055
    Outputs.chunk08055) (.one 8056 Outputs.chunk08056))))))) (.fork 8976 (.fork 8172 (.fork 8161 (.fork 8156
    (.fork 8059 (.fork 8058 (.fork 8057 (.one 8057 Outputs.chunk08057) (.one 8058 Outputs.chunk08058)) (.one 8059
    Outputs.chunk08059)) (.fork 8155 (.fork 8154 (.one 8154 Outputs.chunk08154) (.one 8155 Outputs.chunk08155))
    (.one 8156 Outputs.chunk08156))) (.fork 8159 (.fork 8158 (.fork 8157 (.one 8157 Outputs.chunk08157) (.one 8158
    Outputs.chunk08158)) (.one 8159 Outputs.chunk08159)) (.fork 8160 (.one 8160 Outputs.chunk08160) (.one 8161
    Outputs.chunk08161)))) (.fork 8167 (.fork 8164 (.fork 8163 (.fork 8162 (.one 8162 Outputs.chunk08162) (.one 8163
    Outputs.chunk08163)) (.one 8164 Outputs.chunk08164)) (.fork 8166 (.fork 8165 (.one 8165 Outputs.chunk08165)
    (.one 8166 Outputs.chunk08166)) (.one 8167 Outputs.chunk08167))) (.fork 8170 (.fork 8169 (.fork 8168 (.one 8168
    Outputs.chunk08168) (.one 8169 Outputs.chunk08169)) (.one 8170 Outputs.chunk08170)) (.fork 8171 (.one 8171
    Outputs.chunk08171) (.one 8172 Outputs.chunk08172))))) (.fork 8183 (.fork 8178 (.fork 8175 (.fork 8174
    (.fork 8173 (.one 8173 Outputs.chunk08173) (.one 8174 Outputs.chunk08174)) (.one 8175 Outputs.chunk08175))
    (.fork 8177 (.fork 8176 (.one 8176 Outputs.chunk08176) (.one 8177 Outputs.chunk08177)) (.one 8178
    Outputs.chunk08178))) (.fork 8181 (.fork 8180 (.fork 8179 (.one 8179 Outputs.chunk08179) (.one 8180
    Outputs.chunk08180)) (.one 8181 Outputs.chunk08181)) (.fork 8182 (.one 8182 Outputs.chunk08182) (.one 8183
    Outputs.chunk08183)))) (.fork 8189 (.fork 8186 (.fork 8185 (.fork 8184 (.one 8184 Outputs.chunk08184) (.one 8185
    Outputs.chunk08185)) (.one 8186 Outputs.chunk08186)) (.fork 8188 (.fork 8187 (.one 8187 Outputs.chunk08187)
    (.one 8188 Outputs.chunk08188)) (.one 8189 Outputs.chunk08189))) (.fork 8974 (.fork 8191 (.fork 8190 (.one 8190
    Outputs.chunk08190) (.one 8191 Outputs.chunk08191)) (.one 8974 Outputs.chunk08974)) (.fork 8975 (.one 8975
    Outputs.chunk08975) (.one 8976 Outputs.chunk08976)))))) (.fork 9147 (.fork 9003 (.fork 8983 (.fork 8979
    (.fork 8978 (.fork 8977 (.one 8977 Outputs.chunk08977) (.one 8978 Outputs.chunk08978)) (.one 8979
    Outputs.chunk08979)) (.fork 8982 (.fork 8981 (.one 8981 Outputs.chunk08981) (.one 8982 Outputs.chunk08982))
    (.one 8983 Outputs.chunk08983))) (.fork 8986 (.fork 8985 (.fork 8984 (.one 8984 Outputs.chunk08984) (.one 8985
    Outputs.chunk08985)) (.one 8986 Outputs.chunk08986)) (.fork 9001 (.one 9001 Outputs.chunk09001) (.one 9003
    Outputs.chunk09003)))) (.fork 9142 (.fork 9139 (.fork 9005 (.fork 9004 (.one 9004 Outputs.chunk09004) (.one 9005
    Outputs.chunk09005)) (.one 9139 Outputs.chunk09139)) (.fork 9141 (.fork 9140 (.one 9140 Outputs.chunk09140)
    (.one 9141 Outputs.chunk09141)) (.one 9142 Outputs.chunk09142))) (.fork 9145 (.fork 9144 (.fork 9143 (.one 9143
    Outputs.chunk09143) (.one 9144 Outputs.chunk09144)) (.one 9145 Outputs.chunk09145)) (.fork 9146 (.one 9146
    Outputs.chunk09146) (.one 9147 Outputs.chunk09147))))) (.fork 9158 (.fork 9153 (.fork 9150 (.fork 9149
    (.fork 9148 (.one 9148 Outputs.chunk09148) (.one 9149 Outputs.chunk09149)) (.one 9150 Outputs.chunk09150))
    (.fork 9152 (.fork 9151 (.one 9151 Outputs.chunk09151) (.one 9152 Outputs.chunk09152)) (.one 9153
    Outputs.chunk09153))) (.fork 9156 (.fork 9155 (.fork 9154 (.one 9154 Outputs.chunk09154) (.one 9155
    Outputs.chunk09155)) (.one 9156 Outputs.chunk09156)) (.fork 9157 (.one 9157 Outputs.chunk09157) (.one 9158
    Outputs.chunk09158)))) (.fork 9164 (.fork 9161 (.fork 9160 (.fork 9159 (.one 9159 Outputs.chunk09159) (.one 9160
    Outputs.chunk09160)) (.one 9161 Outputs.chunk09161)) (.fork 9163 (.fork 9162 (.one 9162 Outputs.chunk09162)
    (.one 9163 Outputs.chunk09163)) (.one 9164 Outputs.chunk09164))) (.fork 9167 (.fork 9166 (.fork 9165 (.one 9165
    Outputs.chunk09165) (.one 9166 Outputs.chunk09166)) (.one 9167 Outputs.chunk09167)) (.fork 9168 (.one 9168
    Outputs.chunk09168) (.one 9169 Outputs.chunk09169))))))))
  cstart := ChunkTree.get (.fork 80 (.fork 70 (.fork 68 (.one 68 CopyStarts.chunk00068) (.one 70
    CopyStarts.chunk00070)) (.one 80 CopyStarts.chunk00080)) (.fork 82 (.one 82 CopyStarts.chunk00082) (.one 83
    CopyStarts.chunk00083)))
  copy := ChunkTree.get (.fork 585 (.fork 583 (.fork 582 (.one 582 Copies.chunk00582) (.one 583 Copies.chunk00583))
    (.fork 584 (.one 584 Copies.chunk00584) (.one 585 Copies.chunk00585))) (.fork 611 (.fork 586 (.one 586
    Copies.chunk00586) (.one 611 Copies.chunk00611)) (.one 613 Copies.chunk00613)))
  label := ChunkTree.get (.one 20 Labels.chunk00020)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 168960 to 168967. -/
theorem rows000 : run test 168960 8 = true := by decide +kernel
/-- Rows 168968 to 168975. -/
theorem rows001 : run test 168968 8 = true := by decide +kernel
/-- Rows 168976 to 168983. -/
theorem rows002 : run test 168976 8 = true := by decide +kernel
/-- Rows 168984 to 168991. -/
theorem rows003 : run test 168984 8 = true := by decide +kernel
/-- Rows 168992 to 168999. -/
theorem rows004 : run test 168992 8 = true := by decide +kernel
/-- Rows 169000 to 169007. -/
theorem rows005 : run test 169000 8 = true := by decide +kernel
/-- Rows 169008 to 169015. -/
theorem rows006 : run test 169008 8 = true := by decide +kernel
/-- Rows 169016 to 169023. -/
theorem rows007 : run test 169016 8 = true := by decide +kernel
/-- Rows 169024 to 169031. -/
theorem rows008 : run test 169024 8 = true := by decide +kernel
/-- Rows 169032 to 169039. -/
theorem rows009 : run test 169032 8 = true := by decide +kernel
/-- Rows 169040 to 169047. -/
theorem rows010 : run test 169040 8 = true := by decide +kernel
/-- Rows 169048 to 169055. -/
theorem rows011 : run test 169048 8 = true := by decide +kernel
/-- Rows 169056 to 169063. -/
theorem rows012 : run test 169056 8 = true := by decide +kernel
/-- Rows 169064 to 169071. -/
theorem rows013 : run test 169064 8 = true := by decide +kernel
/-- Rows 169072 to 169079. -/
theorem rows014 : run test 169072 8 = true := by decide +kernel
/-- Rows 169080 to 169087. -/
theorem rows015 : run test 169080 8 = true := by decide +kernel
/-- Rows 169088 to 169095. -/
theorem rows016 : run test 169088 8 = true := by decide +kernel
/-- Rows 169096 to 169103. -/
theorem rows017 : run test 169096 8 = true := by decide +kernel
/-- Rows 169104 to 169111. -/
theorem rows018 : run test 169104 8 = true := by decide +kernel
/-- Rows 169112 to 169119. -/
theorem rows019 : run test 169112 8 = true := by decide +kernel
/-- Rows 169120 to 169127. -/
theorem rows020 : run test 169120 8 = true := by decide +kernel
/-- Rows 169128 to 169135. -/
theorem rows021 : run test 169128 8 = true := by decide +kernel
/-- Rows 169136 to 169143. -/
theorem rows022 : run test 169136 8 = true := by decide +kernel
/-- Rows 169144 to 169151. -/
theorem rows023 : run test 169144 8 = true := by decide +kernel
/-- Rows 169152 to 169159. -/
theorem rows024 : run test 169152 8 = true := by decide +kernel
/-- Rows 169160 to 169167. -/
theorem rows025 : run test 169160 8 = true := by decide +kernel
/-- Rows 169168 to 169175. -/
theorem rows026 : run test 169168 8 = true := by decide +kernel
/-- Rows 169176 to 169183. -/
theorem rows027 : run test 169176 8 = true := by decide +kernel
/-- Rows 169184 to 169191. -/
theorem rows028 : run test 169184 8 = true := by decide +kernel
/-- Rows 169192 to 169199. -/
theorem rows029 : run test 169192 8 = true := by decide +kernel
/-- Rows 169200 to 169207. -/
theorem rows030 : run test 169200 8 = true := by decide +kernel
/-- Rows 169208 to 169215. -/
theorem rows031 : run test 169208 8 = true := by decide +kernel
/-- Rows 169216 to 169223. -/
theorem rows032 : run test 169216 8 = true := by decide +kernel
/-- Rows 169224 to 169231. -/
theorem rows033 : run test 169224 8 = true := by decide +kernel
/-- Rows 169232 to 169239. -/
theorem rows034 : run test 169232 8 = true := by decide +kernel
/-- Rows 169240 to 169247. -/
theorem rows035 : run test 169240 8 = true := by decide +kernel
/-- Rows 169248 to 169255. -/
theorem rows036 : run test 169248 8 = true := by decide +kernel
/-- Rows 169256 to 169263. -/
theorem rows037 : run test 169256 8 = true := by decide +kernel
/-- Rows 169264 to 169271. -/
theorem rows038 : run test 169264 8 = true := by decide +kernel
/-- Rows 169272 to 169279. -/
theorem rows039 : run test 169272 8 = true := by decide +kernel
/-- Rows 169280 to 169287. -/
theorem rows040 : run test 169280 8 = true := by decide +kernel
/-- Rows 169288 to 169295. -/
theorem rows041 : run test 169288 8 = true := by decide +kernel
/-- Rows 169296 to 169303. -/
theorem rows042 : run test 169296 8 = true := by decide +kernel
/-- Rows 169304 to 169311. -/
theorem rows043 : run test 169304 8 = true := by decide +kernel
/-- Rows 169312 to 169319. -/
theorem rows044 : run test 169312 8 = true := by decide +kernel
/-- Rows 169320 to 169327. -/
theorem rows045 : run test 169320 8 = true := by decide +kernel
/-- Rows 169328 to 169335. -/
theorem rows046 : run test 169328 8 = true := by decide +kernel
/-- Rows 169336 to 169343. -/
theorem rows047 : run test 169336 8 = true := by decide +kernel
/-- Rows 169344 to 169351. -/
theorem rows048 : run test 169344 8 = true := by decide +kernel
/-- Rows 169352 to 169359. -/
theorem rows049 : run test 169352 8 = true := by decide +kernel
/-- Rows 169360 to 169367. -/
theorem rows050 : run test 169360 8 = true := by decide +kernel
/-- Rows 169368 to 169375. -/
theorem rows051 : run test 169368 8 = true := by decide +kernel
/-- Rows 169376 to 169383. -/
theorem rows052 : run test 169376 8 = true := by decide +kernel
/-- Rows 169384 to 169391. -/
theorem rows053 : run test 169384 8 = true := by decide +kernel
/-- Rows 169392 to 169399. -/
theorem rows054 : run test 169392 8 = true := by decide +kernel
/-- Rows 169400 to 169407. -/
theorem rows055 : run test 169400 8 = true := by decide +kernel
/-- Rows 169408 to 169415. -/
theorem rows056 : run test 169408 8 = true := by decide +kernel
/-- Rows 169416 to 169423. -/
theorem rows057 : run test 169416 8 = true := by decide +kernel
/-- Rows 169424 to 169431. -/
theorem rows058 : run test 169424 8 = true := by decide +kernel
/-- Rows 169432 to 169439. -/
theorem rows059 : run test 169432 8 = true := by decide +kernel
/-- Rows 169440 to 169447. -/
theorem rows060 : run test 169440 8 = true := by decide +kernel
/-- Rows 169448 to 169455. -/
theorem rows061 : run test 169448 8 = true := by decide +kernel
/-- Rows 169456 to 169463. -/
theorem rows062 : run test 169456 8 = true := by decide +kernel
/-- Rows 169464 to 169471. -/
theorem rows063 : run test 169464 8 = true := by decide +kernel
/-- Rows 169472 to 169479. -/
theorem rows064 : run test 169472 8 = true := by decide +kernel
/-- Rows 169480 to 169487. -/
theorem rows065 : run test 169480 8 = true := by decide +kernel
/-- Rows 169488 to 169495. -/
theorem rows066 : run test 169488 8 = true := by decide +kernel
/-- Rows 169496 to 169503. -/
theorem rows067 : run test 169496 8 = true := by decide +kernel
/-- Rows 169504 to 169511. -/
theorem rows068 : run test 169504 8 = true := by decide +kernel
/-- Rows 169512 to 169519. -/
theorem rows069 : run test 169512 8 = true := by decide +kernel
/-- Rows 169520 to 169527. -/
theorem rows070 : run test 169520 8 = true := by decide +kernel
/-- Rows 169528 to 169535. -/
theorem rows071 : run test 169528 8 = true := by decide +kernel
/-- Rows 169536 to 169543. -/
theorem rows072 : run test 169536 8 = true := by decide +kernel
/-- Rows 169544 to 169551. -/
theorem rows073 : run test 169544 8 = true := by decide +kernel
/-- Rows 169552 to 169559. -/
theorem rows074 : run test 169552 8 = true := by decide +kernel
/-- Rows 169560 to 169567. -/
theorem rows075 : run test 169560 8 = true := by decide +kernel
/-- Rows 169568 to 169575. -/
theorem rows076 : run test 169568 8 = true := by decide +kernel
/-- Rows 169576 to 169583. -/
theorem rows077 : run test 169576 8 = true := by decide +kernel
/-- Rows 169584 to 169591. -/
theorem rows078 : run test 169584 8 = true := by decide +kernel
/-- Rows 169592 to 169599. -/
theorem rows079 : run test 169592 8 = true := by decide +kernel
/-- Rows 169600 to 169607. -/
theorem rows080 : run test 169600 8 = true := by decide +kernel
/-- Rows 169608 to 169615. -/
theorem rows081 : run test 169608 8 = true := by decide +kernel
/-- Rows 169616 to 169623. -/
theorem rows082 : run test 169616 8 = true := by decide +kernel
/-- Rows 169624 to 169631. -/
theorem rows083 : run test 169624 8 = true := by decide +kernel
/-- Rows 169632 to 169639. -/
theorem rows084 : run test 169632 8 = true := by decide +kernel
/-- Rows 169640 to 169647. -/
theorem rows085 : run test 169640 8 = true := by decide +kernel
/-- Rows 169648 to 169655. -/
theorem rows086 : run test 169648 8 = true := by decide +kernel
/-- Rows 169656 to 169663. -/
theorem rows087 : run test 169656 8 = true := by decide +kernel
/-- Rows 169664 to 169671. -/
theorem rows088 : run test 169664 8 = true := by decide +kernel
/-- Rows 169672 to 169679. -/
theorem rows089 : run test 169672 8 = true := by decide +kernel
/-- Rows 169680 to 169687. -/
theorem rows090 : run test 169680 8 = true := by decide +kernel
/-- Rows 169688 to 169695. -/
theorem rows091 : run test 169688 8 = true := by decide +kernel
/-- Rows 169696 to 169703. -/
theorem rows092 : run test 169696 8 = true := by decide +kernel
/-- Rows 169704 to 169711. -/
theorem rows093 : run test 169704 8 = true := by decide +kernel
/-- Rows 169712 to 169719. -/
theorem rows094 : run test 169712 8 = true := by decide +kernel
/-- Rows 169720 to 169727. -/
theorem rows095 : run test 169720 8 = true := by decide +kernel
/-- Rows 169728 to 169735. -/
theorem rows096 : run test 169728 8 = true := by decide +kernel
/-- Rows 169736 to 169743. -/
theorem rows097 : run test 169736 8 = true := by decide +kernel
/-- Rows 169744 to 169751. -/
theorem rows098 : run test 169744 8 = true := by decide +kernel
/-- Rows 169752 to 169759. -/
theorem rows099 : run test 169752 8 = true := by decide +kernel
/-- Rows 169760 to 169767. -/
theorem rows100 : run test 169760 8 = true := by decide +kernel
/-- Rows 169768 to 169775. -/
theorem rows101 : run test 169768 8 = true := by decide +kernel
/-- Rows 169776 to 169783. -/
theorem rows102 : run test 169776 8 = true := by decide +kernel
/-- Rows 169784 to 169791. -/
theorem rows103 : run test 169784 8 = true := by decide +kernel
/-- Rows 169792 to 169799. -/
theorem rows104 : run test 169792 8 = true := by decide +kernel
/-- Rows 169800 to 169807. -/
theorem rows105 : run test 169800 8 = true := by decide +kernel
/-- Rows 169808 to 169815. -/
theorem rows106 : run test 169808 8 = true := by decide +kernel
/-- Rows 169816 to 169823. -/
theorem rows107 : run test 169816 8 = true := by decide +kernel
/-- Rows 169824 to 169831. -/
theorem rows108 : run test 169824 8 = true := by decide +kernel
/-- Rows 169832 to 169839. -/
theorem rows109 : run test 169832 8 = true := by decide +kernel
/-- Rows 169840 to 169847. -/
theorem rows110 : run test 169840 8 = true := by decide +kernel
/-- Rows 169848 to 169855. -/
theorem rows111 : run test 169848 8 = true := by decide +kernel
/-- Rows 169856 to 169863. -/
theorem rows112 : run test 169856 8 = true := by decide +kernel
/-- Rows 169864 to 169871. -/
theorem rows113 : run test 169864 8 = true := by decide +kernel
/-- Rows 169872 to 169879. -/
theorem rows114 : run test 169872 8 = true := by decide +kernel
/-- Rows 169880 to 169887. -/
theorem rows115 : run test 169880 8 = true := by decide +kernel
/-- Rows 169888 to 169895. -/
theorem rows116 : run test 169888 8 = true := by decide +kernel
/-- Rows 169896 to 169903. -/
theorem rows117 : run test 169896 8 = true := by decide +kernel
/-- Rows 169904 to 169911. -/
theorem rows118 : run test 169904 8 = true := by decide +kernel
/-- Rows 169912 to 169919. -/
theorem rows119 : run test 169912 8 = true := by decide +kernel
/-- Rows 169920 to 169927. -/
theorem rows120 : run test 169920 8 = true := by decide +kernel
/-- Rows 169928 to 169935. -/
theorem rows121 : run test 169928 8 = true := by decide +kernel
/-- Rows 169936 to 169943. -/
theorem rows122 : run test 169936 8 = true := by decide +kernel
/-- Rows 169944 to 169951. -/
theorem rows123 : run test 169944 8 = true := by decide +kernel
/-- Rows 169952 to 169959. -/
theorem rows124 : run test 169952 8 = true := by decide +kernel
/-- Rows 169960 to 169967. -/
theorem rows125 : run test 169960 8 = true := by decide +kernel
/-- Rows 169968 to 169975. -/
theorem rows126 : run test 169968 8 = true := by decide +kernel
/-- Rows 169976 to 169983. -/
theorem rows127 : run test 169976 8 = true := by decide +kernel

/-- Rows 168960 to 169087 pass. -/
theorem upto0016 : Upto test 168960 128 :=
  Upto.nil (p := test) (a := 168960) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 168960 to 169215 pass. -/
theorem upto0032 : Upto test 168960 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 168960 to 169343 pass. -/
theorem upto0048 : Upto test 168960 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 168960 to 169471 pass. -/
theorem upto0064 : Upto test 168960 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 168960 to 169599 pass. -/
theorem upto0080 : Upto test 168960 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 168960 to 169727 pass. -/
theorem upto0096 : Upto test 168960 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 168960 to 169855 pass. -/
theorem upto0112 : Upto test 168960 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 168960 to 169983 pass. -/
theorem rows : Upto test 168960 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part165
