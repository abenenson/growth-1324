import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part139
import Growth1324.Upper.Data.Rows.Outputs.Part140
import Growth1324.Upper.Data.Rows.Outputs.Part141
import Growth1324.Upper.Data.Rows.Outputs.Part176
import Growth1324.Upper.Data.Rows.Outputs.Part178
import Growth1324.Upper.Data.Rows.Outputs.Part179
import Growth1324.Upper.Data.Rows.Outputs.Part180

/-! Rows 303104 to 304127 of the row test, window 296 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part296` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part296
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[828,829,830,831,833,834,1149,1150,1172,1173,1174,1175,1176,1177,1178,
    1179,1180,1181,1183,1184,1185,1186,1187],[296],[103,104,143,146,147,148],[10908,10909,10910,10911,10913,10914,
    10915,10916,10918,10920,10921,10922,10923,10924,10925,10930,10931,10932,10933,10934,10935,10936,10937,10938,10939,
    10940,10941,10942,10943,10944,10945,10946,10947,10948,10949,10950,10951,10952,10953,10954,10955,10956,10957,10958,
    10959,10960,10961,10962,10963,10964,10965,10966,10967,10968,10969,10970,10971,10972,10973,10974,10975,10976,10977,
    10978,10985,10986,10987,10988,10989,10990,10991,10992,10993,10994,10995,10996,10997,10998,10999,11000,11001,11002,
    11003,11004,11005,11006,11007,11008,11009,11010,11011,11012,11013,11014,11015,11016,11017,13734,13735,13736,13737,
    13738,13739,13740,13741,13743,13744,13745,13746,13747,13943,13944,13945,13946,13947,13948,13949,13950,13952,13953,
    13954,13956,13958,13960,13961,13963,13964,13965,13967,13968,13969,13970,13974,13976,13978,13979,13980,13982,13983,
    13984,13985,13986,13987,13989,13991,13995,13996,13997,13998,13999,14000,14002,14004,14020,14021,14022,14023,14024,
    14025,14026,14027,14028,14029,14030,14031,14032,14033,14034,14035,14036,14037,14038,14039,14040,14041,14042,14043,
    14044,14045,14046,14047,14048,14049,14050,14051,14052],[103,104,143,146,147,148],[764,765,766,767,768,769,770,771,
    772,773,774,947,973,974,975,976,977,978,979,980,983,984,985],[63],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1175 (.fork 834 (.fork 830 (.fork 829 (.fork 828 (.one 828 Edges.chunk00828) (.one 829
    Edges.chunk00829)) (.one 830 Edges.chunk00830)) (.fork 833 (.fork 831 (.one 831 Edges.chunk00831) (.one 833
    Edges.chunk00833)) (.one 834 Edges.chunk00834))) (.fork 1172 (.fork 1150 (.fork 1149 (.one 1149 Edges.chunk01149)
    (.one 1150 Edges.chunk01150)) (.one 1172 Edges.chunk01172)) (.fork 1174 (.fork 1173 (.one 1173 Edges.chunk01173)
    (.one 1174 Edges.chunk01174)) (.one 1175 Edges.chunk01175)))) (.fork 1181 (.fork 1178 (.fork 1177 (.fork 1176
    (.one 1176 Edges.chunk01176) (.one 1177 Edges.chunk01177)) (.one 1178 Edges.chunk01178)) (.fork 1180 (.fork 1179
    (.one 1179 Edges.chunk01179) (.one 1180 Edges.chunk01180)) (.one 1181 Edges.chunk01181))) (.fork 1185 (.fork 1184
    (.fork 1183 (.one 1183 Edges.chunk01183) (.one 1184 Edges.chunk01184)) (.one 1185 Edges.chunk01185)) (.fork 1186
    (.one 1186 Edges.chunk01186) (.one 1187 Edges.chunk01187)))))
  gauge := ChunkTree.get (.one 296 Gauges.chunk00296)
  start := ChunkTree.get (.fork 143 (.fork 104 (.fork 103 (.one 103 OutputStarts.chunk00103) (.one 104
    OutputStarts.chunk00104)) (.one 143 OutputStarts.chunk00143)) (.fork 147 (.fork 146 (.one 146
    OutputStarts.chunk00146) (.one 147 OutputStarts.chunk00147)) (.one 148 OutputStarts.chunk00148)))
  out := ChunkTree.get (.fork 11013 (.fork 10961 (.fork 10938 (.fork 10922 (.fork 10914 (.fork 10910 (.fork 10909
    (.fork 10908 (.one 10908 Outputs.chunk10908) (.one 10909 Outputs.chunk10909)) (.one 10910 Outputs.chunk10910))
    (.fork 10913 (.fork 10911 (.one 10911 Outputs.chunk10911) (.one 10913 Outputs.chunk10913)) (.one 10914
    Outputs.chunk10914))) (.fork 10918 (.fork 10916 (.fork 10915 (.one 10915 Outputs.chunk10915) (.one 10916
    Outputs.chunk10916)) (.one 10918 Outputs.chunk10918)) (.fork 10921 (.fork 10920 (.one 10920 Outputs.chunk10920)
    (.one 10921 Outputs.chunk10921)) (.one 10922 Outputs.chunk10922)))) (.fork 10932 (.fork 10925 (.fork 10924
    (.fork 10923 (.one 10923 Outputs.chunk10923) (.one 10924 Outputs.chunk10924)) (.one 10925 Outputs.chunk10925))
    (.fork 10931 (.fork 10930 (.one 10930 Outputs.chunk10930) (.one 10931 Outputs.chunk10931)) (.one 10932
    Outputs.chunk10932))) (.fork 10935 (.fork 10934 (.fork 10933 (.one 10933 Outputs.chunk10933) (.one 10934
    Outputs.chunk10934)) (.one 10935 Outputs.chunk10935)) (.fork 10937 (.fork 10936 (.one 10936 Outputs.chunk10936)
    (.one 10937 Outputs.chunk10937)) (.one 10938 Outputs.chunk10938))))) (.fork 10950 (.fork 10944 (.fork 10941
    (.fork 10940 (.fork 10939 (.one 10939 Outputs.chunk10939) (.one 10940 Outputs.chunk10940)) (.one 10941
    Outputs.chunk10941)) (.fork 10943 (.fork 10942 (.one 10942 Outputs.chunk10942) (.one 10943 Outputs.chunk10943))
    (.one 10944 Outputs.chunk10944))) (.fork 10947 (.fork 10946 (.fork 10945 (.one 10945 Outputs.chunk10945)
    (.one 10946 Outputs.chunk10946)) (.one 10947 Outputs.chunk10947)) (.fork 10949 (.fork 10948 (.one 10948
    Outputs.chunk10948) (.one 10949 Outputs.chunk10949)) (.one 10950 Outputs.chunk10950)))) (.fork 10956 (.fork 10953
    (.fork 10952 (.fork 10951 (.one 10951 Outputs.chunk10951) (.one 10952 Outputs.chunk10952)) (.one 10953
    Outputs.chunk10953)) (.fork 10955 (.fork 10954 (.one 10954 Outputs.chunk10954) (.one 10955 Outputs.chunk10955))
    (.one 10956 Outputs.chunk10956))) (.fork 10959 (.fork 10958 (.fork 10957 (.one 10957 Outputs.chunk10957)
    (.one 10958 Outputs.chunk10958)) (.one 10959 Outputs.chunk10959)) (.fork 10960 (.one 10960 Outputs.chunk10960)
    (.one 10961 Outputs.chunk10961)))))) (.fork 10990 (.fork 10973 (.fork 10967 (.fork 10964 (.fork 10963
    (.fork 10962 (.one 10962 Outputs.chunk10962) (.one 10963 Outputs.chunk10963)) (.one 10964 Outputs.chunk10964))
    (.fork 10966 (.fork 10965 (.one 10965 Outputs.chunk10965) (.one 10966 Outputs.chunk10966)) (.one 10967
    Outputs.chunk10967))) (.fork 10970 (.fork 10969 (.fork 10968 (.one 10968 Outputs.chunk10968) (.one 10969
    Outputs.chunk10969)) (.one 10970 Outputs.chunk10970)) (.fork 10972 (.fork 10971 (.one 10971 Outputs.chunk10971)
    (.one 10972 Outputs.chunk10972)) (.one 10973 Outputs.chunk10973)))) (.fork 10985 (.fork 10976 (.fork 10975
    (.fork 10974 (.one 10974 Outputs.chunk10974) (.one 10975 Outputs.chunk10975)) (.one 10976 Outputs.chunk10976))
    (.fork 10978 (.fork 10977 (.one 10977 Outputs.chunk10977) (.one 10978 Outputs.chunk10978)) (.one 10985
    Outputs.chunk10985))) (.fork 10988 (.fork 10987 (.fork 10986 (.one 10986 Outputs.chunk10986) (.one 10987
    Outputs.chunk10987)) (.one 10988 Outputs.chunk10988)) (.fork 10989 (.one 10989 Outputs.chunk10989) (.one 10990
    Outputs.chunk10990))))) (.fork 11002 (.fork 10996 (.fork 10993 (.fork 10992 (.fork 10991 (.one 10991
    Outputs.chunk10991) (.one 10992 Outputs.chunk10992)) (.one 10993 Outputs.chunk10993)) (.fork 10995 (.fork 10994
    (.one 10994 Outputs.chunk10994) (.one 10995 Outputs.chunk10995)) (.one 10996 Outputs.chunk10996))) (.fork 10999
    (.fork 10998 (.fork 10997 (.one 10997 Outputs.chunk10997) (.one 10998 Outputs.chunk10998)) (.one 10999
    Outputs.chunk10999)) (.fork 11001 (.fork 11000 (.one 11000 Outputs.chunk11000) (.one 11001 Outputs.chunk11001))
    (.one 11002 Outputs.chunk11002)))) (.fork 11008 (.fork 11005 (.fork 11004 (.fork 11003 (.one 11003
    Outputs.chunk11003) (.one 11004 Outputs.chunk11004)) (.one 11005 Outputs.chunk11005)) (.fork 11007 (.fork 11006
    (.one 11006 Outputs.chunk11006) (.one 11007 Outputs.chunk11007)) (.one 11008 Outputs.chunk11008))) (.fork 11011
    (.fork 11010 (.fork 11009 (.one 11009 Outputs.chunk11009) (.one 11010 Outputs.chunk11010)) (.one 11011
    Outputs.chunk11011)) (.fork 11012 (.one 11012 Outputs.chunk11012) (.one 11013 Outputs.chunk11013)))))))
    (.fork 13984 (.fork 13949 (.fork 13741 (.fork 13735 (.fork 11016 (.fork 11015 (.fork 11014 (.one 11014
    Outputs.chunk11014) (.one 11015 Outputs.chunk11015)) (.one 11016 Outputs.chunk11016)) (.fork 13734 (.fork 11017
    (.one 11017 Outputs.chunk11017) (.one 13734 Outputs.chunk13734)) (.one 13735 Outputs.chunk13735))) (.fork 13738
    (.fork 13737 (.fork 13736 (.one 13736 Outputs.chunk13736) (.one 13737 Outputs.chunk13737)) (.one 13738
    Outputs.chunk13738)) (.fork 13740 (.fork 13739 (.one 13739 Outputs.chunk13739) (.one 13740 Outputs.chunk13740))
    (.one 13741 Outputs.chunk13741)))) (.fork 13943 (.fork 13745 (.fork 13744 (.fork 13743 (.one 13743
    Outputs.chunk13743) (.one 13744 Outputs.chunk13744)) (.one 13745 Outputs.chunk13745)) (.fork 13747 (.fork 13746
    (.one 13746 Outputs.chunk13746) (.one 13747 Outputs.chunk13747)) (.one 13943 Outputs.chunk13943))) (.fork 13946
    (.fork 13945 (.fork 13944 (.one 13944 Outputs.chunk13944) (.one 13945 Outputs.chunk13945)) (.one 13946
    Outputs.chunk13946)) (.fork 13948 (.fork 13947 (.one 13947 Outputs.chunk13947) (.one 13948 Outputs.chunk13948))
    (.one 13949 Outputs.chunk13949))))) (.fork 13967 (.fork 13958 (.fork 13953 (.fork 13952 (.fork 13950 (.one 13950
    Outputs.chunk13950) (.one 13952 Outputs.chunk13952)) (.one 13953 Outputs.chunk13953)) (.fork 13956 (.fork 13954
    (.one 13954 Outputs.chunk13954) (.one 13956 Outputs.chunk13956)) (.one 13958 Outputs.chunk13958))) (.fork 13963
    (.fork 13961 (.fork 13960 (.one 13960 Outputs.chunk13960) (.one 13961 Outputs.chunk13961)) (.one 13963
    Outputs.chunk13963)) (.fork 13965 (.fork 13964 (.one 13964 Outputs.chunk13964) (.one 13965 Outputs.chunk13965))
    (.one 13967 Outputs.chunk13967)))) (.fork 13978 (.fork 13970 (.fork 13969 (.fork 13968 (.one 13968
    Outputs.chunk13968) (.one 13969 Outputs.chunk13969)) (.one 13970 Outputs.chunk13970)) (.fork 13976 (.fork 13974
    (.one 13974 Outputs.chunk13974) (.one 13976 Outputs.chunk13976)) (.one 13978 Outputs.chunk13978))) (.fork 13982
    (.fork 13980 (.fork 13979 (.one 13979 Outputs.chunk13979) (.one 13980 Outputs.chunk13980)) (.one 13982
    Outputs.chunk13982)) (.fork 13983 (.one 13983 Outputs.chunk13983) (.one 13984 Outputs.chunk13984))))))
    (.fork 14029 (.fork 14002 (.fork 13995 (.fork 13987 (.fork 13986 (.fork 13985 (.one 13985 Outputs.chunk13985)
    (.one 13986 Outputs.chunk13986)) (.one 13987 Outputs.chunk13987)) (.fork 13991 (.fork 13989 (.one 13989
    Outputs.chunk13989) (.one 13991 Outputs.chunk13991)) (.one 13995 Outputs.chunk13995))) (.fork 13998 (.fork 13997
    (.fork 13996 (.one 13996 Outputs.chunk13996) (.one 13997 Outputs.chunk13997)) (.one 13998 Outputs.chunk13998))
    (.fork 14000 (.fork 13999 (.one 13999 Outputs.chunk13999) (.one 14000 Outputs.chunk14000)) (.one 14002
    Outputs.chunk14002)))) (.fork 14024 (.fork 14021 (.fork 14020 (.fork 14004 (.one 14004 Outputs.chunk14004)
    (.one 14020 Outputs.chunk14020)) (.one 14021 Outputs.chunk14021)) (.fork 14023 (.fork 14022 (.one 14022
    Outputs.chunk14022) (.one 14023 Outputs.chunk14023)) (.one 14024 Outputs.chunk14024))) (.fork 14027 (.fork 14026
    (.fork 14025 (.one 14025 Outputs.chunk14025) (.one 14026 Outputs.chunk14026)) (.one 14027 Outputs.chunk14027))
    (.fork 14028 (.one 14028 Outputs.chunk14028) (.one 14029 Outputs.chunk14029))))) (.fork 14041 (.fork 14035
    (.fork 14032 (.fork 14031 (.fork 14030 (.one 14030 Outputs.chunk14030) (.one 14031 Outputs.chunk14031))
    (.one 14032 Outputs.chunk14032)) (.fork 14034 (.fork 14033 (.one 14033 Outputs.chunk14033) (.one 14034
    Outputs.chunk14034)) (.one 14035 Outputs.chunk14035))) (.fork 14038 (.fork 14037 (.fork 14036 (.one 14036
    Outputs.chunk14036) (.one 14037 Outputs.chunk14037)) (.one 14038 Outputs.chunk14038)) (.fork 14040 (.fork 14039
    (.one 14039 Outputs.chunk14039) (.one 14040 Outputs.chunk14040)) (.one 14041 Outputs.chunk14041)))) (.fork 14047
    (.fork 14044 (.fork 14043 (.fork 14042 (.one 14042 Outputs.chunk14042) (.one 14043 Outputs.chunk14043))
    (.one 14044 Outputs.chunk14044)) (.fork 14046 (.fork 14045 (.one 14045 Outputs.chunk14045) (.one 14046
    Outputs.chunk14046)) (.one 14047 Outputs.chunk14047))) (.fork 14050 (.fork 14049 (.fork 14048 (.one 14048
    Outputs.chunk14048) (.one 14049 Outputs.chunk14049)) (.one 14050 Outputs.chunk14050)) (.fork 14051 (.one 14051
    Outputs.chunk14051) (.one 14052 Outputs.chunk14052))))))))
  cstart := ChunkTree.get (.fork 143 (.fork 104 (.fork 103 (.one 103 CopyStarts.chunk00103) (.one 104
    CopyStarts.chunk00104)) (.one 143 CopyStarts.chunk00143)) (.fork 147 (.fork 146 (.one 146 CopyStarts.chunk00146)
    (.one 147 CopyStarts.chunk00147)) (.one 148 CopyStarts.chunk00148)))
  copy := ChunkTree.get (.fork 947 (.fork 769 (.fork 766 (.fork 765 (.fork 764 (.one 764 Copies.chunk00764) (.one 765
    Copies.chunk00765)) (.one 766 Copies.chunk00766)) (.fork 768 (.fork 767 (.one 767 Copies.chunk00767) (.one 768
    Copies.chunk00768)) (.one 769 Copies.chunk00769))) (.fork 772 (.fork 771 (.fork 770 (.one 770 Copies.chunk00770)
    (.one 771 Copies.chunk00771)) (.one 772 Copies.chunk00772)) (.fork 774 (.fork 773 (.one 773 Copies.chunk00773)
    (.one 774 Copies.chunk00774)) (.one 947 Copies.chunk00947)))) (.fork 978 (.fork 975 (.fork 974 (.fork 973
    (.one 973 Copies.chunk00973) (.one 974 Copies.chunk00974)) (.one 975 Copies.chunk00975)) (.fork 977 (.fork 976
    (.one 976 Copies.chunk00976) (.one 977 Copies.chunk00977)) (.one 978 Copies.chunk00978))) (.fork 983 (.fork 980
    (.fork 979 (.one 979 Copies.chunk00979) (.one 980 Copies.chunk00980)) (.one 983 Copies.chunk00983)) (.fork 984
    (.one 984 Copies.chunk00984) (.one 985 Copies.chunk00985)))))
  label := ChunkTree.get (.one 63 Labels.chunk00063)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 303104 to 303111. -/
theorem rows000 : run test 303104 8 = true := by decide +kernel
/-- Rows 303112 to 303119. -/
theorem rows001 : run test 303112 8 = true := by decide +kernel
/-- Rows 303120 to 303127. -/
theorem rows002 : run test 303120 8 = true := by decide +kernel
/-- Rows 303128 to 303135. -/
theorem rows003 : run test 303128 8 = true := by decide +kernel
/-- Rows 303136 to 303143. -/
theorem rows004 : run test 303136 8 = true := by decide +kernel
/-- Rows 303144 to 303151. -/
theorem rows005 : run test 303144 8 = true := by decide +kernel
/-- Rows 303152 to 303159. -/
theorem rows006 : run test 303152 8 = true := by decide +kernel
/-- Rows 303160 to 303167. -/
theorem rows007 : run test 303160 8 = true := by decide +kernel
/-- Rows 303168 to 303175. -/
theorem rows008 : run test 303168 8 = true := by decide +kernel
/-- Rows 303176 to 303183. -/
theorem rows009 : run test 303176 8 = true := by decide +kernel
/-- Rows 303184 to 303191. -/
theorem rows010 : run test 303184 8 = true := by decide +kernel
/-- Rows 303192 to 303199. -/
theorem rows011 : run test 303192 8 = true := by decide +kernel
/-- Rows 303200 to 303207. -/
theorem rows012 : run test 303200 8 = true := by decide +kernel
/-- Rows 303208 to 303215. -/
theorem rows013 : run test 303208 8 = true := by decide +kernel
/-- Rows 303216 to 303223. -/
theorem rows014 : run test 303216 8 = true := by decide +kernel
/-- Rows 303224 to 303231. -/
theorem rows015 : run test 303224 8 = true := by decide +kernel
/-- Rows 303232 to 303239. -/
theorem rows016 : run test 303232 8 = true := by decide +kernel
/-- Rows 303240 to 303247. -/
theorem rows017 : run test 303240 8 = true := by decide +kernel
/-- Rows 303248 to 303255. -/
theorem rows018 : run test 303248 8 = true := by decide +kernel
/-- Rows 303256 to 303263. -/
theorem rows019 : run test 303256 8 = true := by decide +kernel
/-- Rows 303264 to 303271. -/
theorem rows020 : run test 303264 8 = true := by decide +kernel
/-- Rows 303272 to 303279. -/
theorem rows021 : run test 303272 8 = true := by decide +kernel
/-- Rows 303280 to 303287. -/
theorem rows022 : run test 303280 8 = true := by decide +kernel
/-- Rows 303288 to 303295. -/
theorem rows023 : run test 303288 8 = true := by decide +kernel
/-- Rows 303296 to 303303. -/
theorem rows024 : run test 303296 8 = true := by decide +kernel
/-- Rows 303304 to 303311. -/
theorem rows025 : run test 303304 8 = true := by decide +kernel
/-- Rows 303312 to 303319. -/
theorem rows026 : run test 303312 8 = true := by decide +kernel
/-- Rows 303320 to 303327. -/
theorem rows027 : run test 303320 8 = true := by decide +kernel
/-- Rows 303328 to 303335. -/
theorem rows028 : run test 303328 8 = true := by decide +kernel
/-- Rows 303336 to 303343. -/
theorem rows029 : run test 303336 8 = true := by decide +kernel
/-- Rows 303344 to 303351. -/
theorem rows030 : run test 303344 8 = true := by decide +kernel
/-- Rows 303352 to 303359. -/
theorem rows031 : run test 303352 8 = true := by decide +kernel
/-- Rows 303360 to 303367. -/
theorem rows032 : run test 303360 8 = true := by decide +kernel
/-- Rows 303368 to 303375. -/
theorem rows033 : run test 303368 8 = true := by decide +kernel
/-- Rows 303376 to 303383. -/
theorem rows034 : run test 303376 8 = true := by decide +kernel
/-- Rows 303384 to 303391. -/
theorem rows035 : run test 303384 8 = true := by decide +kernel
/-- Rows 303392 to 303399. -/
theorem rows036 : run test 303392 8 = true := by decide +kernel
/-- Rows 303400 to 303407. -/
theorem rows037 : run test 303400 8 = true := by decide +kernel
/-- Rows 303408 to 303415. -/
theorem rows038 : run test 303408 8 = true := by decide +kernel
/-- Rows 303416 to 303423. -/
theorem rows039 : run test 303416 8 = true := by decide +kernel
/-- Rows 303424 to 303431. -/
theorem rows040 : run test 303424 8 = true := by decide +kernel
/-- Rows 303432 to 303439. -/
theorem rows041 : run test 303432 8 = true := by decide +kernel
/-- Rows 303440 to 303447. -/
theorem rows042 : run test 303440 8 = true := by decide +kernel
/-- Rows 303448 to 303455. -/
theorem rows043 : run test 303448 8 = true := by decide +kernel
/-- Rows 303456 to 303463. -/
theorem rows044 : run test 303456 8 = true := by decide +kernel
/-- Rows 303464 to 303471. -/
theorem rows045 : run test 303464 8 = true := by decide +kernel
/-- Rows 303472 to 303479. -/
theorem rows046 : run test 303472 8 = true := by decide +kernel
/-- Rows 303480 to 303487. -/
theorem rows047 : run test 303480 8 = true := by decide +kernel
/-- Rows 303488 to 303495. -/
theorem rows048 : run test 303488 8 = true := by decide +kernel
/-- Rows 303496 to 303503. -/
theorem rows049 : run test 303496 8 = true := by decide +kernel
/-- Rows 303504 to 303511. -/
theorem rows050 : run test 303504 8 = true := by decide +kernel
/-- Rows 303512 to 303519. -/
theorem rows051 : run test 303512 8 = true := by decide +kernel
/-- Rows 303520 to 303527. -/
theorem rows052 : run test 303520 8 = true := by decide +kernel
/-- Rows 303528 to 303535. -/
theorem rows053 : run test 303528 8 = true := by decide +kernel
/-- Rows 303536 to 303543. -/
theorem rows054 : run test 303536 8 = true := by decide +kernel
/-- Rows 303544 to 303551. -/
theorem rows055 : run test 303544 8 = true := by decide +kernel
/-- Rows 303552 to 303559. -/
theorem rows056 : run test 303552 8 = true := by decide +kernel
/-- Rows 303560 to 303567. -/
theorem rows057 : run test 303560 8 = true := by decide +kernel
/-- Rows 303568 to 303575. -/
theorem rows058 : run test 303568 8 = true := by decide +kernel
/-- Rows 303576 to 303583. -/
theorem rows059 : run test 303576 8 = true := by decide +kernel
/-- Rows 303584 to 303591. -/
theorem rows060 : run test 303584 8 = true := by decide +kernel
/-- Rows 303592 to 303599. -/
theorem rows061 : run test 303592 8 = true := by decide +kernel
/-- Rows 303600 to 303607. -/
theorem rows062 : run test 303600 8 = true := by decide +kernel
/-- Rows 303608 to 303615. -/
theorem rows063 : run test 303608 8 = true := by decide +kernel
/-- Rows 303616 to 303623. -/
theorem rows064 : run test 303616 8 = true := by decide +kernel
/-- Rows 303624 to 303631. -/
theorem rows065 : run test 303624 8 = true := by decide +kernel
/-- Rows 303632 to 303639. -/
theorem rows066 : run test 303632 8 = true := by decide +kernel
/-- Rows 303640 to 303647. -/
theorem rows067 : run test 303640 8 = true := by decide +kernel
/-- Rows 303648 to 303655. -/
theorem rows068 : run test 303648 8 = true := by decide +kernel
/-- Rows 303656 to 303663. -/
theorem rows069 : run test 303656 8 = true := by decide +kernel
/-- Rows 303664 to 303671. -/
theorem rows070 : run test 303664 8 = true := by decide +kernel
/-- Rows 303672 to 303679. -/
theorem rows071 : run test 303672 8 = true := by decide +kernel
/-- Rows 303680 to 303687. -/
theorem rows072 : run test 303680 8 = true := by decide +kernel
/-- Rows 303688 to 303695. -/
theorem rows073 : run test 303688 8 = true := by decide +kernel
/-- Rows 303696 to 303703. -/
theorem rows074 : run test 303696 8 = true := by decide +kernel
/-- Rows 303704 to 303711. -/
theorem rows075 : run test 303704 8 = true := by decide +kernel
/-- Rows 303712 to 303719. -/
theorem rows076 : run test 303712 8 = true := by decide +kernel
/-- Rows 303720 to 303727. -/
theorem rows077 : run test 303720 8 = true := by decide +kernel
/-- Rows 303728 to 303735. -/
theorem rows078 : run test 303728 8 = true := by decide +kernel
/-- Rows 303736 to 303743. -/
theorem rows079 : run test 303736 8 = true := by decide +kernel
/-- Rows 303744 to 303751. -/
theorem rows080 : run test 303744 8 = true := by decide +kernel
/-- Rows 303752 to 303759. -/
theorem rows081 : run test 303752 8 = true := by decide +kernel
/-- Rows 303760 to 303767. -/
theorem rows082 : run test 303760 8 = true := by decide +kernel
/-- Rows 303768 to 303775. -/
theorem rows083 : run test 303768 8 = true := by decide +kernel
/-- Rows 303776 to 303783. -/
theorem rows084 : run test 303776 8 = true := by decide +kernel
/-- Rows 303784 to 303791. -/
theorem rows085 : run test 303784 8 = true := by decide +kernel
/-- Rows 303792 to 303799. -/
theorem rows086 : run test 303792 8 = true := by decide +kernel
/-- Rows 303800 to 303807. -/
theorem rows087 : run test 303800 8 = true := by decide +kernel
/-- Rows 303808 to 303815. -/
theorem rows088 : run test 303808 8 = true := by decide +kernel
/-- Rows 303816 to 303823. -/
theorem rows089 : run test 303816 8 = true := by decide +kernel
/-- Rows 303824 to 303831. -/
theorem rows090 : run test 303824 8 = true := by decide +kernel
/-- Rows 303832 to 303839. -/
theorem rows091 : run test 303832 8 = true := by decide +kernel
/-- Rows 303840 to 303847. -/
theorem rows092 : run test 303840 8 = true := by decide +kernel
/-- Rows 303848 to 303855. -/
theorem rows093 : run test 303848 8 = true := by decide +kernel
/-- Rows 303856 to 303863. -/
theorem rows094 : run test 303856 8 = true := by decide +kernel
/-- Rows 303864 to 303871. -/
theorem rows095 : run test 303864 8 = true := by decide +kernel
/-- Rows 303872 to 303879. -/
theorem rows096 : run test 303872 8 = true := by decide +kernel
/-- Rows 303880 to 303887. -/
theorem rows097 : run test 303880 8 = true := by decide +kernel
/-- Rows 303888 to 303895. -/
theorem rows098 : run test 303888 8 = true := by decide +kernel
/-- Rows 303896 to 303903. -/
theorem rows099 : run test 303896 8 = true := by decide +kernel
/-- Rows 303904 to 303911. -/
theorem rows100 : run test 303904 8 = true := by decide +kernel
/-- Rows 303912 to 303919. -/
theorem rows101 : run test 303912 8 = true := by decide +kernel
/-- Rows 303920 to 303927. -/
theorem rows102 : run test 303920 8 = true := by decide +kernel
/-- Rows 303928 to 303935. -/
theorem rows103 : run test 303928 8 = true := by decide +kernel
/-- Rows 303936 to 303943. -/
theorem rows104 : run test 303936 8 = true := by decide +kernel
/-- Rows 303944 to 303951. -/
theorem rows105 : run test 303944 8 = true := by decide +kernel
/-- Rows 303952 to 303959. -/
theorem rows106 : run test 303952 8 = true := by decide +kernel
/-- Rows 303960 to 303967. -/
theorem rows107 : run test 303960 8 = true := by decide +kernel
/-- Rows 303968 to 303975. -/
theorem rows108 : run test 303968 8 = true := by decide +kernel
/-- Rows 303976 to 303983. -/
theorem rows109 : run test 303976 8 = true := by decide +kernel
/-- Rows 303984 to 303991. -/
theorem rows110 : run test 303984 8 = true := by decide +kernel
/-- Rows 303992 to 303999. -/
theorem rows111 : run test 303992 8 = true := by decide +kernel
/-- Rows 304000 to 304007. -/
theorem rows112 : run test 304000 8 = true := by decide +kernel
/-- Rows 304008 to 304015. -/
theorem rows113 : run test 304008 8 = true := by decide +kernel
/-- Rows 304016 to 304023. -/
theorem rows114 : run test 304016 8 = true := by decide +kernel
/-- Rows 304024 to 304031. -/
theorem rows115 : run test 304024 8 = true := by decide +kernel
/-- Rows 304032 to 304039. -/
theorem rows116 : run test 304032 8 = true := by decide +kernel
/-- Rows 304040 to 304047. -/
theorem rows117 : run test 304040 8 = true := by decide +kernel
/-- Rows 304048 to 304055. -/
theorem rows118 : run test 304048 8 = true := by decide +kernel
/-- Rows 304056 to 304063. -/
theorem rows119 : run test 304056 8 = true := by decide +kernel
/-- Rows 304064 to 304071. -/
theorem rows120 : run test 304064 8 = true := by decide +kernel
/-- Rows 304072 to 304079. -/
theorem rows121 : run test 304072 8 = true := by decide +kernel
/-- Rows 304080 to 304087. -/
theorem rows122 : run test 304080 8 = true := by decide +kernel
/-- Rows 304088 to 304095. -/
theorem rows123 : run test 304088 8 = true := by decide +kernel
/-- Rows 304096 to 304103. -/
theorem rows124 : run test 304096 8 = true := by decide +kernel
/-- Rows 304104 to 304111. -/
theorem rows125 : run test 304104 8 = true := by decide +kernel
/-- Rows 304112 to 304119. -/
theorem rows126 : run test 304112 8 = true := by decide +kernel
/-- Rows 304120 to 304127. -/
theorem rows127 : run test 304120 8 = true := by decide +kernel

/-- Rows 303104 to 303231 pass. -/
theorem upto0016 : Upto test 303104 128 :=
  Upto.nil (p := test) (a := 303104) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 303104 to 303359 pass. -/
theorem upto0032 : Upto test 303104 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 303104 to 303487 pass. -/
theorem upto0048 : Upto test 303104 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 303104 to 303615 pass. -/
theorem upto0064 : Upto test 303104 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 303104 to 303743 pass. -/
theorem upto0080 : Upto test 303104 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 303104 to 303871 pass. -/
theorem upto0096 : Upto test 303104 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 303104 to 303999 pass. -/
theorem upto0112 : Upto test 303104 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 303104 to 304127 pass. -/
theorem rows : Upto test 303104 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part296
