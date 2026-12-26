import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part040
import Growth1324.Upper.Data.Rows.Outputs.Part041
import Growth1324.Upper.Data.Rows.Outputs.Part120
import Growth1324.Upper.Data.Rows.Outputs.Part140
import Growth1324.Upper.Data.Rows.Outputs.Part141

/-! Rows 212992 to 214015 of the row test, window 208 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part208` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part208
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[295,296,297,298,691,692,831,832,833,834,835],[208],[36,37,86,103,
    104],[3175,3176,3177,3178,3179,3180,3195,3196,3201,3206,3207,3217,3218,3221,3222,3226,3227,3228,3232,3233,3234,
    3235,3236,3237,9403,9404,9405,9406,9407,9408,9410,9411,9413,9415,9416,9417,9418,9420,9422,9423,9424,9425,9426,
    9427,9428,10966,10967,10968,10969,10970,10971,10973,10974,10975,10976,10977,10978,10979,10980,10981,10982,10983,
    10984,10985,10986,10987,10988,10989,10990,10991,10992,10993,10994,10995,10996,10997,10998,10999,11000,11001,11002,
    11003,11004,11005,11006,11007,11008,11009,11010,11011,11012,11013,11014,11015,11016,11017,11018,11019,11020,11021,
    11022,11023,11024,11025,11026,11027,11028,11029,11030,11031,11032,11033,11034,11035,11036,11037,11038],[37,86,103,
    104],[275,276,278,281,282,286,288,289,290,649,650,651,772],[34,35],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 692 (.fork 297 (.fork 296 (.fork 295 (.one 295 Edges.chunk00295) (.one 296
    Edges.chunk00296)) (.one 297 Edges.chunk00297)) (.fork 691 (.fork 298 (.one 298 Edges.chunk00298) (.one 691
    Edges.chunk00691)) (.one 692 Edges.chunk00692))) (.fork 833 (.fork 832 (.fork 831 (.one 831 Edges.chunk00831)
    (.one 832 Edges.chunk00832)) (.one 833 Edges.chunk00833)) (.fork 834 (.one 834 Edges.chunk00834) (.one 835
    Edges.chunk00835))))
  gauge := ChunkTree.get (.one 208 Gauges.chunk00208)
  start := ChunkTree.get (.fork 86 (.fork 37 (.fork 36 (.one 36 OutputStarts.chunk00036) (.one 37
    OutputStarts.chunk00037)) (.one 86 OutputStarts.chunk00086)) (.fork 103 (.one 103 OutputStarts.chunk00103)
    (.one 104 OutputStarts.chunk00104)))
  out := ChunkTree.get (.fork 10980 (.fork 9408 (.fork 3222 (.fork 3196 (.fork 3178 (.fork 3176 (.fork 3175
    (.one 3175 Outputs.chunk03175) (.one 3176 Outputs.chunk03176)) (.fork 3177 (.one 3177 Outputs.chunk03177)
    (.one 3178 Outputs.chunk03178))) (.fork 3180 (.fork 3179 (.one 3179 Outputs.chunk03179) (.one 3180
    Outputs.chunk03180)) (.fork 3195 (.one 3195 Outputs.chunk03195) (.one 3196 Outputs.chunk03196)))) (.fork 3217
    (.fork 3206 (.fork 3201 (.one 3201 Outputs.chunk03201) (.one 3206 Outputs.chunk03206)) (.fork 3207 (.one 3207
    Outputs.chunk03207) (.one 3217 Outputs.chunk03217))) (.fork 3221 (.fork 3218 (.one 3218 Outputs.chunk03218)
    (.one 3221 Outputs.chunk03221)) (.one 3222 Outputs.chunk03222)))) (.fork 3236 (.fork 3232 (.fork 3227 (.fork 3226
    (.one 3226 Outputs.chunk03226) (.one 3227 Outputs.chunk03227)) (.fork 3228 (.one 3228 Outputs.chunk03228)
    (.one 3232 Outputs.chunk03232))) (.fork 3234 (.fork 3233 (.one 3233 Outputs.chunk03233) (.one 3234
    Outputs.chunk03234)) (.fork 3235 (.one 3235 Outputs.chunk03235) (.one 3236 Outputs.chunk03236)))) (.fork 9405
    (.fork 9403 (.fork 3237 (.one 3237 Outputs.chunk03237) (.one 9403 Outputs.chunk09403)) (.fork 9404 (.one 9404
    Outputs.chunk09404) (.one 9405 Outputs.chunk09405))) (.fork 9407 (.fork 9406 (.one 9406 Outputs.chunk09406)
    (.one 9407 Outputs.chunk09407)) (.one 9408 Outputs.chunk09408))))) (.fork 9428 (.fork 9420 (.fork 9415
    (.fork 9411 (.fork 9410 (.one 9410 Outputs.chunk09410) (.one 9411 Outputs.chunk09411)) (.fork 9413 (.one 9413
    Outputs.chunk09413) (.one 9415 Outputs.chunk09415))) (.fork 9417 (.fork 9416 (.one 9416 Outputs.chunk09416)
    (.one 9417 Outputs.chunk09417)) (.fork 9418 (.one 9418 Outputs.chunk09418) (.one 9420 Outputs.chunk09420))))
    (.fork 9425 (.fork 9423 (.fork 9422 (.one 9422 Outputs.chunk09422) (.one 9423 Outputs.chunk09423)) (.fork 9424
    (.one 9424 Outputs.chunk09424) (.one 9425 Outputs.chunk09425))) (.fork 9427 (.fork 9426 (.one 9426
    Outputs.chunk09426) (.one 9427 Outputs.chunk09427)) (.one 9428 Outputs.chunk09428)))) (.fork 10973 (.fork 10969
    (.fork 10967 (.fork 10966 (.one 10966 Outputs.chunk10966) (.one 10967 Outputs.chunk10967)) (.fork 10968
    (.one 10968 Outputs.chunk10968) (.one 10969 Outputs.chunk10969))) (.fork 10971 (.fork 10970 (.one 10970
    Outputs.chunk10970) (.one 10971 Outputs.chunk10971)) (.one 10973 Outputs.chunk10973))) (.fork 10977 (.fork 10975
    (.fork 10974 (.one 10974 Outputs.chunk10974) (.one 10975 Outputs.chunk10975)) (.fork 10976 (.one 10976
    Outputs.chunk10976) (.one 10977 Outputs.chunk10977))) (.fork 10979 (.fork 10978 (.one 10978 Outputs.chunk10978)
    (.one 10979 Outputs.chunk10979)) (.one 10980 Outputs.chunk10980)))))) (.fork 11009 (.fork 10995 (.fork 10988
    (.fork 10984 (.fork 10982 (.fork 10981 (.one 10981 Outputs.chunk10981) (.one 10982 Outputs.chunk10982))
    (.fork 10983 (.one 10983 Outputs.chunk10983) (.one 10984 Outputs.chunk10984))) (.fork 10986 (.fork 10985
    (.one 10985 Outputs.chunk10985) (.one 10986 Outputs.chunk10986)) (.fork 10987 (.one 10987 Outputs.chunk10987)
    (.one 10988 Outputs.chunk10988)))) (.fork 10992 (.fork 10990 (.fork 10989 (.one 10989 Outputs.chunk10989)
    (.one 10990 Outputs.chunk10990)) (.fork 10991 (.one 10991 Outputs.chunk10991) (.one 10992 Outputs.chunk10992)))
    (.fork 10994 (.fork 10993 (.one 10993 Outputs.chunk10993) (.one 10994 Outputs.chunk10994)) (.one 10995
    Outputs.chunk10995)))) (.fork 11002 (.fork 10999 (.fork 10997 (.fork 10996 (.one 10996 Outputs.chunk10996)
    (.one 10997 Outputs.chunk10997)) (.fork 10998 (.one 10998 Outputs.chunk10998) (.one 10999 Outputs.chunk10999)))
    (.fork 11001 (.fork 11000 (.one 11000 Outputs.chunk11000) (.one 11001 Outputs.chunk11001)) (.one 11002
    Outputs.chunk11002))) (.fork 11006 (.fork 11004 (.fork 11003 (.one 11003 Outputs.chunk11003) (.one 11004
    Outputs.chunk11004)) (.fork 11005 (.one 11005 Outputs.chunk11005) (.one 11006 Outputs.chunk11006))) (.fork 11008
    (.fork 11007 (.one 11007 Outputs.chunk11007) (.one 11008 Outputs.chunk11008)) (.one 11009 Outputs.chunk11009)))))
    (.fork 11024 (.fork 11017 (.fork 11013 (.fork 11011 (.fork 11010 (.one 11010 Outputs.chunk11010) (.one 11011
    Outputs.chunk11011)) (.fork 11012 (.one 11012 Outputs.chunk11012) (.one 11013 Outputs.chunk11013))) (.fork 11015
    (.fork 11014 (.one 11014 Outputs.chunk11014) (.one 11015 Outputs.chunk11015)) (.fork 11016 (.one 11016
    Outputs.chunk11016) (.one 11017 Outputs.chunk11017)))) (.fork 11021 (.fork 11019 (.fork 11018 (.one 11018
    Outputs.chunk11018) (.one 11019 Outputs.chunk11019)) (.fork 11020 (.one 11020 Outputs.chunk11020) (.one 11021
    Outputs.chunk11021))) (.fork 11023 (.fork 11022 (.one 11022 Outputs.chunk11022) (.one 11023 Outputs.chunk11023))
    (.one 11024 Outputs.chunk11024)))) (.fork 11031 (.fork 11028 (.fork 11026 (.fork 11025 (.one 11025
    Outputs.chunk11025) (.one 11026 Outputs.chunk11026)) (.fork 11027 (.one 11027 Outputs.chunk11027) (.one 11028
    Outputs.chunk11028))) (.fork 11030 (.fork 11029 (.one 11029 Outputs.chunk11029) (.one 11030 Outputs.chunk11030))
    (.one 11031 Outputs.chunk11031))) (.fork 11035 (.fork 11033 (.fork 11032 (.one 11032 Outputs.chunk11032)
    (.one 11033 Outputs.chunk11033)) (.fork 11034 (.one 11034 Outputs.chunk11034) (.one 11035 Outputs.chunk11035)))
    (.fork 11037 (.fork 11036 (.one 11036 Outputs.chunk11036) (.one 11037 Outputs.chunk11037)) (.one 11038
    Outputs.chunk11038)))))))
  cstart := ChunkTree.get (.fork 86 (.fork 37 (.one 37 CopyStarts.chunk00037) (.one 86 CopyStarts.chunk00086))
    (.fork 103 (.one 103 CopyStarts.chunk00103) (.one 104 CopyStarts.chunk00104)))
  copy := ChunkTree.get (.fork 288 (.fork 281 (.fork 276 (.fork 275 (.one 275 Copies.chunk00275) (.one 276
    Copies.chunk00276)) (.fork 278 (.one 278 Copies.chunk00278) (.one 281 Copies.chunk00281))) (.fork 286 (.fork 282
    (.one 282 Copies.chunk00282) (.one 286 Copies.chunk00286)) (.one 288 Copies.chunk00288))) (.fork 649 (.fork 290
    (.fork 289 (.one 289 Copies.chunk00289) (.one 290 Copies.chunk00290)) (.one 649 Copies.chunk00649)) (.fork 651
    (.fork 650 (.one 650 Copies.chunk00650) (.one 651 Copies.chunk00651)) (.one 772 Copies.chunk00772))))
  label := ChunkTree.get (.fork 34 (.one 34 Labels.chunk00034) (.one 35 Labels.chunk00035))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 212992 to 212999. -/
theorem rows000 : run test 212992 8 = true := by decide +kernel
/-- Rows 213000 to 213007. -/
theorem rows001 : run test 213000 8 = true := by decide +kernel
/-- Rows 213008 to 213015. -/
theorem rows002 : run test 213008 8 = true := by decide +kernel
/-- Rows 213016 to 213023. -/
theorem rows003 : run test 213016 8 = true := by decide +kernel
/-- Rows 213024 to 213031. -/
theorem rows004 : run test 213024 8 = true := by decide +kernel
/-- Rows 213032 to 213039. -/
theorem rows005 : run test 213032 8 = true := by decide +kernel
/-- Rows 213040 to 213047. -/
theorem rows006 : run test 213040 8 = true := by decide +kernel
/-- Rows 213048 to 213055. -/
theorem rows007 : run test 213048 8 = true := by decide +kernel
/-- Rows 213056 to 213063. -/
theorem rows008 : run test 213056 8 = true := by decide +kernel
/-- Rows 213064 to 213071. -/
theorem rows009 : run test 213064 8 = true := by decide +kernel
/-- Rows 213072 to 213079. -/
theorem rows010 : run test 213072 8 = true := by decide +kernel
/-- Rows 213080 to 213087. -/
theorem rows011 : run test 213080 8 = true := by decide +kernel
/-- Rows 213088 to 213095. -/
theorem rows012 : run test 213088 8 = true := by decide +kernel
/-- Rows 213096 to 213103. -/
theorem rows013 : run test 213096 8 = true := by decide +kernel
/-- Rows 213104 to 213111. -/
theorem rows014 : run test 213104 8 = true := by decide +kernel
/-- Rows 213112 to 213119. -/
theorem rows015 : run test 213112 8 = true := by decide +kernel
/-- Rows 213120 to 213127. -/
theorem rows016 : run test 213120 8 = true := by decide +kernel
/-- Rows 213128 to 213135. -/
theorem rows017 : run test 213128 8 = true := by decide +kernel
/-- Rows 213136 to 213143. -/
theorem rows018 : run test 213136 8 = true := by decide +kernel
/-- Rows 213144 to 213151. -/
theorem rows019 : run test 213144 8 = true := by decide +kernel
/-- Rows 213152 to 213159. -/
theorem rows020 : run test 213152 8 = true := by decide +kernel
/-- Rows 213160 to 213167. -/
theorem rows021 : run test 213160 8 = true := by decide +kernel
/-- Rows 213168 to 213175. -/
theorem rows022 : run test 213168 8 = true := by decide +kernel
/-- Rows 213176 to 213183. -/
theorem rows023 : run test 213176 8 = true := by decide +kernel
/-- Rows 213184 to 213191. -/
theorem rows024 : run test 213184 8 = true := by decide +kernel
/-- Rows 213192 to 213199. -/
theorem rows025 : run test 213192 8 = true := by decide +kernel
/-- Rows 213200 to 213207. -/
theorem rows026 : run test 213200 8 = true := by decide +kernel
/-- Rows 213208 to 213215. -/
theorem rows027 : run test 213208 8 = true := by decide +kernel
/-- Rows 213216 to 213223. -/
theorem rows028 : run test 213216 8 = true := by decide +kernel
/-- Rows 213224 to 213231. -/
theorem rows029 : run test 213224 8 = true := by decide +kernel
/-- Rows 213232 to 213239. -/
theorem rows030 : run test 213232 8 = true := by decide +kernel
/-- Rows 213240 to 213247. -/
theorem rows031 : run test 213240 8 = true := by decide +kernel
/-- Rows 213248 to 213255. -/
theorem rows032 : run test 213248 8 = true := by decide +kernel
/-- Rows 213256 to 213263. -/
theorem rows033 : run test 213256 8 = true := by decide +kernel
/-- Rows 213264 to 213271. -/
theorem rows034 : run test 213264 8 = true := by decide +kernel
/-- Rows 213272 to 213279. -/
theorem rows035 : run test 213272 8 = true := by decide +kernel
/-- Rows 213280 to 213287. -/
theorem rows036 : run test 213280 8 = true := by decide +kernel
/-- Rows 213288 to 213295. -/
theorem rows037 : run test 213288 8 = true := by decide +kernel
/-- Rows 213296 to 213303. -/
theorem rows038 : run test 213296 8 = true := by decide +kernel
/-- Rows 213304 to 213311. -/
theorem rows039 : run test 213304 8 = true := by decide +kernel
/-- Rows 213312 to 213319. -/
theorem rows040 : run test 213312 8 = true := by decide +kernel
/-- Rows 213320 to 213327. -/
theorem rows041 : run test 213320 8 = true := by decide +kernel
/-- Rows 213328 to 213335. -/
theorem rows042 : run test 213328 8 = true := by decide +kernel
/-- Rows 213336 to 213343. -/
theorem rows043 : run test 213336 8 = true := by decide +kernel
/-- Rows 213344 to 213351. -/
theorem rows044 : run test 213344 8 = true := by decide +kernel
/-- Rows 213352 to 213359. -/
theorem rows045 : run test 213352 8 = true := by decide +kernel
/-- Rows 213360 to 213367. -/
theorem rows046 : run test 213360 8 = true := by decide +kernel
/-- Rows 213368 to 213375. -/
theorem rows047 : run test 213368 8 = true := by decide +kernel
/-- Rows 213376 to 213383. -/
theorem rows048 : run test 213376 8 = true := by decide +kernel
/-- Rows 213384 to 213391. -/
theorem rows049 : run test 213384 8 = true := by decide +kernel
/-- Rows 213392 to 213399. -/
theorem rows050 : run test 213392 8 = true := by decide +kernel
/-- Rows 213400 to 213407. -/
theorem rows051 : run test 213400 8 = true := by decide +kernel
/-- Rows 213408 to 213415. -/
theorem rows052 : run test 213408 8 = true := by decide +kernel
/-- Rows 213416 to 213423. -/
theorem rows053 : run test 213416 8 = true := by decide +kernel
/-- Rows 213424 to 213431. -/
theorem rows054 : run test 213424 8 = true := by decide +kernel
/-- Rows 213432 to 213439. -/
theorem rows055 : run test 213432 8 = true := by decide +kernel
/-- Rows 213440 to 213447. -/
theorem rows056 : run test 213440 8 = true := by decide +kernel
/-- Rows 213448 to 213455. -/
theorem rows057 : run test 213448 8 = true := by decide +kernel
/-- Rows 213456 to 213463. -/
theorem rows058 : run test 213456 8 = true := by decide +kernel
/-- Rows 213464 to 213471. -/
theorem rows059 : run test 213464 8 = true := by decide +kernel
/-- Rows 213472 to 213479. -/
theorem rows060 : run test 213472 8 = true := by decide +kernel
/-- Rows 213480 to 213487. -/
theorem rows061 : run test 213480 8 = true := by decide +kernel
/-- Rows 213488 to 213495. -/
theorem rows062 : run test 213488 8 = true := by decide +kernel
/-- Rows 213496 to 213503. -/
theorem rows063 : run test 213496 8 = true := by decide +kernel
/-- Rows 213504 to 213511. -/
theorem rows064 : run test 213504 8 = true := by decide +kernel
/-- Rows 213512 to 213519. -/
theorem rows065 : run test 213512 8 = true := by decide +kernel
/-- Rows 213520 to 213527. -/
theorem rows066 : run test 213520 8 = true := by decide +kernel
/-- Rows 213528 to 213535. -/
theorem rows067 : run test 213528 8 = true := by decide +kernel
/-- Rows 213536 to 213543. -/
theorem rows068 : run test 213536 8 = true := by decide +kernel
/-- Rows 213544 to 213551. -/
theorem rows069 : run test 213544 8 = true := by decide +kernel
/-- Rows 213552 to 213559. -/
theorem rows070 : run test 213552 8 = true := by decide +kernel
/-- Rows 213560 to 213567. -/
theorem rows071 : run test 213560 8 = true := by decide +kernel
/-- Rows 213568 to 213575. -/
theorem rows072 : run test 213568 8 = true := by decide +kernel
/-- Rows 213576 to 213583. -/
theorem rows073 : run test 213576 8 = true := by decide +kernel
/-- Rows 213584 to 213591. -/
theorem rows074 : run test 213584 8 = true := by decide +kernel
/-- Rows 213592 to 213599. -/
theorem rows075 : run test 213592 8 = true := by decide +kernel
/-- Rows 213600 to 213607. -/
theorem rows076 : run test 213600 8 = true := by decide +kernel
/-- Rows 213608 to 213615. -/
theorem rows077 : run test 213608 8 = true := by decide +kernel
/-- Rows 213616 to 213623. -/
theorem rows078 : run test 213616 8 = true := by decide +kernel
/-- Rows 213624 to 213631. -/
theorem rows079 : run test 213624 8 = true := by decide +kernel
/-- Rows 213632 to 213639. -/
theorem rows080 : run test 213632 8 = true := by decide +kernel
/-- Rows 213640 to 213647. -/
theorem rows081 : run test 213640 8 = true := by decide +kernel
/-- Rows 213648 to 213655. -/
theorem rows082 : run test 213648 8 = true := by decide +kernel
/-- Rows 213656 to 213663. -/
theorem rows083 : run test 213656 8 = true := by decide +kernel
/-- Rows 213664 to 213671. -/
theorem rows084 : run test 213664 8 = true := by decide +kernel
/-- Rows 213672 to 213679. -/
theorem rows085 : run test 213672 8 = true := by decide +kernel
/-- Rows 213680 to 213687. -/
theorem rows086 : run test 213680 8 = true := by decide +kernel
/-- Rows 213688 to 213695. -/
theorem rows087 : run test 213688 8 = true := by decide +kernel
/-- Rows 213696 to 213703. -/
theorem rows088 : run test 213696 8 = true := by decide +kernel
/-- Rows 213704 to 213711. -/
theorem rows089 : run test 213704 8 = true := by decide +kernel
/-- Rows 213712 to 213719. -/
theorem rows090 : run test 213712 8 = true := by decide +kernel
/-- Rows 213720 to 213727. -/
theorem rows091 : run test 213720 8 = true := by decide +kernel
/-- Rows 213728 to 213735. -/
theorem rows092 : run test 213728 8 = true := by decide +kernel
/-- Rows 213736 to 213743. -/
theorem rows093 : run test 213736 8 = true := by decide +kernel
/-- Rows 213744 to 213751. -/
theorem rows094 : run test 213744 8 = true := by decide +kernel
/-- Rows 213752 to 213759. -/
theorem rows095 : run test 213752 8 = true := by decide +kernel
/-- Rows 213760 to 213767. -/
theorem rows096 : run test 213760 8 = true := by decide +kernel
/-- Rows 213768 to 213775. -/
theorem rows097 : run test 213768 8 = true := by decide +kernel
/-- Rows 213776 to 213783. -/
theorem rows098 : run test 213776 8 = true := by decide +kernel
/-- Rows 213784 to 213791. -/
theorem rows099 : run test 213784 8 = true := by decide +kernel
/-- Rows 213792 to 213799. -/
theorem rows100 : run test 213792 8 = true := by decide +kernel
/-- Rows 213800 to 213807. -/
theorem rows101 : run test 213800 8 = true := by decide +kernel
/-- Rows 213808 to 213815. -/
theorem rows102 : run test 213808 8 = true := by decide +kernel
/-- Rows 213816 to 213823. -/
theorem rows103 : run test 213816 8 = true := by decide +kernel
/-- Rows 213824 to 213831. -/
theorem rows104 : run test 213824 8 = true := by decide +kernel
/-- Rows 213832 to 213839. -/
theorem rows105 : run test 213832 8 = true := by decide +kernel
/-- Rows 213840 to 213847. -/
theorem rows106 : run test 213840 8 = true := by decide +kernel
/-- Rows 213848 to 213855. -/
theorem rows107 : run test 213848 8 = true := by decide +kernel
/-- Rows 213856 to 213863. -/
theorem rows108 : run test 213856 8 = true := by decide +kernel
/-- Rows 213864 to 213871. -/
theorem rows109 : run test 213864 8 = true := by decide +kernel
/-- Rows 213872 to 213879. -/
theorem rows110 : run test 213872 8 = true := by decide +kernel
/-- Rows 213880 to 213887. -/
theorem rows111 : run test 213880 8 = true := by decide +kernel
/-- Rows 213888 to 213895. -/
theorem rows112 : run test 213888 8 = true := by decide +kernel
/-- Rows 213896 to 213903. -/
theorem rows113 : run test 213896 8 = true := by decide +kernel
/-- Rows 213904 to 213911. -/
theorem rows114 : run test 213904 8 = true := by decide +kernel
/-- Rows 213912 to 213919. -/
theorem rows115 : run test 213912 8 = true := by decide +kernel
/-- Rows 213920 to 213927. -/
theorem rows116 : run test 213920 8 = true := by decide +kernel
/-- Rows 213928 to 213935. -/
theorem rows117 : run test 213928 8 = true := by decide +kernel
/-- Rows 213936 to 213943. -/
theorem rows118 : run test 213936 8 = true := by decide +kernel
/-- Rows 213944 to 213951. -/
theorem rows119 : run test 213944 8 = true := by decide +kernel
/-- Rows 213952 to 213959. -/
theorem rows120 : run test 213952 8 = true := by decide +kernel
/-- Rows 213960 to 213967. -/
theorem rows121 : run test 213960 8 = true := by decide +kernel
/-- Rows 213968 to 213975. -/
theorem rows122 : run test 213968 8 = true := by decide +kernel
/-- Rows 213976 to 213983. -/
theorem rows123 : run test 213976 8 = true := by decide +kernel
/-- Rows 213984 to 213991. -/
theorem rows124 : run test 213984 8 = true := by decide +kernel
/-- Rows 213992 to 213999. -/
theorem rows125 : run test 213992 8 = true := by decide +kernel
/-- Rows 214000 to 214007. -/
theorem rows126 : run test 214000 8 = true := by decide +kernel
/-- Rows 214008 to 214015. -/
theorem rows127 : run test 214008 8 = true := by decide +kernel

/-- Rows 212992 to 213119 pass. -/
theorem upto0016 : Upto test 212992 128 :=
  Upto.nil (p := test) (a := 212992) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 212992 to 213247 pass. -/
theorem upto0032 : Upto test 212992 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 212992 to 213375 pass. -/
theorem upto0048 : Upto test 212992 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 212992 to 213503 pass. -/
theorem upto0064 : Upto test 212992 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 212992 to 213631 pass. -/
theorem upto0080 : Upto test 212992 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 212992 to 213759 pass. -/
theorem upto0096 : Upto test 212992 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 212992 to 213887 pass. -/
theorem upto0112 : Upto test 212992 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 212992 to 214015 pass. -/
theorem rows : Upto test 212992 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part208
