import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part076
import Growth1324.Upper.Data.Rows.Outputs.Part077
import Growth1324.Upper.Data.Rows.Outputs.Part082

/-! Rows 115712 to 116735 of the row test, window 113 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part113` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part113
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[425,426,427,428,429,430,451,452,453,454,455],[113],[53,56,57],[5932,
    5933,5934,5935,5936,5937,5938,5939,5940,5941,5942,5943,5944,5945,5946,5947,5948,5949,5950,5951,5952,5953,5954,
    5955,5956,5957,5958,5959,5960,5961,5962,5963,5964,5965,5966,5967,5968,5969,5970,5971,5972,5973,5974,5975,5976,
    5977,5978,5979,5980,5981,5982,5983,5984,5985,5986,5987,5988,5990,5991,5992,5993,5994,5995,5996,5997,5998,6000,
    6001,6002,6003,6004,6005,6006,6007,6008,6009,6010,6011,6012,6013,6014,6015,6016,6017,6019,6020,6021,6022,6023,
    6024,6025,6026,6027,6028,6029,6030,6031,6032,6033,6034,6035,6036,6037,6038,6039,6040,6041,6042,6043,6044,6045,
    6046,6047,6048,6049,6050,6051,6052,6053,6054,6055,6056,6057,6058,6059,6060,6061,6396,6397,6398,6399,6400,6401,
    6402,6403,6404,6405,6406,6407,6408,6409,6410,6411,6412,6413,6414,6415,6416,6417,6418,6419,6420,6421,6422,6423,
    6424,6425,6426,6427,6428,6429,6430,6431,6432,6433,6434,6435,6436,6437,6438,6439,6440,6441,6442,6443,6444,6445,
    6446,6447,6448,6449,6450,6451,6452,6453],[53,56,57],[509,510,511,512,513,514,524],[14],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 430 (.fork 427 (.fork 426 (.fork 425 (.one 425 Edges.chunk00425) (.one 426
    Edges.chunk00426)) (.one 427 Edges.chunk00427)) (.fork 429 (.fork 428 (.one 428 Edges.chunk00428) (.one 429
    Edges.chunk00429)) (.one 430 Edges.chunk00430))) (.fork 453 (.fork 452 (.fork 451 (.one 451 Edges.chunk00451)
    (.one 452 Edges.chunk00452)) (.one 453 Edges.chunk00453)) (.fork 454 (.one 454 Edges.chunk00454) (.one 455
    Edges.chunk00455))))
  gauge := ChunkTree.get (.one 113 Gauges.chunk00113)
  start := ChunkTree.get (.fork 56 (.fork 53 (.one 53 OutputStarts.chunk00053) (.one 56 OutputStarts.chunk00056))
    (.one 57 OutputStarts.chunk00057))
  out := ChunkTree.get (.fork 6027 (.fork 5978 (.fork 5955 (.fork 5943 (.fork 5937 (.fork 5934 (.fork 5933
    (.fork 5932 (.one 5932 Outputs.chunk05932) (.one 5933 Outputs.chunk05933)) (.one 5934 Outputs.chunk05934))
    (.fork 5936 (.fork 5935 (.one 5935 Outputs.chunk05935) (.one 5936 Outputs.chunk05936)) (.one 5937
    Outputs.chunk05937))) (.fork 5940 (.fork 5939 (.fork 5938 (.one 5938 Outputs.chunk05938) (.one 5939
    Outputs.chunk05939)) (.one 5940 Outputs.chunk05940)) (.fork 5942 (.fork 5941 (.one 5941 Outputs.chunk05941)
    (.one 5942 Outputs.chunk05942)) (.one 5943 Outputs.chunk05943)))) (.fork 5949 (.fork 5946 (.fork 5945 (.fork 5944
    (.one 5944 Outputs.chunk05944) (.one 5945 Outputs.chunk05945)) (.one 5946 Outputs.chunk05946)) (.fork 5948
    (.fork 5947 (.one 5947 Outputs.chunk05947) (.one 5948 Outputs.chunk05948)) (.one 5949 Outputs.chunk05949)))
    (.fork 5952 (.fork 5951 (.fork 5950 (.one 5950 Outputs.chunk05950) (.one 5951 Outputs.chunk05951)) (.one 5952
    Outputs.chunk05952)) (.fork 5954 (.fork 5953 (.one 5953 Outputs.chunk05953) (.one 5954 Outputs.chunk05954))
    (.one 5955 Outputs.chunk05955))))) (.fork 5967 (.fork 5961 (.fork 5958 (.fork 5957 (.fork 5956 (.one 5956
    Outputs.chunk05956) (.one 5957 Outputs.chunk05957)) (.one 5958 Outputs.chunk05958)) (.fork 5960 (.fork 5959
    (.one 5959 Outputs.chunk05959) (.one 5960 Outputs.chunk05960)) (.one 5961 Outputs.chunk05961))) (.fork 5964
    (.fork 5963 (.fork 5962 (.one 5962 Outputs.chunk05962) (.one 5963 Outputs.chunk05963)) (.one 5964
    Outputs.chunk05964)) (.fork 5966 (.fork 5965 (.one 5965 Outputs.chunk05965) (.one 5966 Outputs.chunk05966))
    (.one 5967 Outputs.chunk05967)))) (.fork 5973 (.fork 5970 (.fork 5969 (.fork 5968 (.one 5968 Outputs.chunk05968)
    (.one 5969 Outputs.chunk05969)) (.one 5970 Outputs.chunk05970)) (.fork 5972 (.fork 5971 (.one 5971
    Outputs.chunk05971) (.one 5972 Outputs.chunk05972)) (.one 5973 Outputs.chunk05973))) (.fork 5976 (.fork 5975
    (.fork 5974 (.one 5974 Outputs.chunk05974) (.one 5975 Outputs.chunk05975)) (.one 5976 Outputs.chunk05976))
    (.fork 5977 (.one 5977 Outputs.chunk05977) (.one 5978 Outputs.chunk05978)))))) (.fork 6003 (.fork 5991
    (.fork 5984 (.fork 5981 (.fork 5980 (.fork 5979 (.one 5979 Outputs.chunk05979) (.one 5980 Outputs.chunk05980))
    (.one 5981 Outputs.chunk05981)) (.fork 5983 (.fork 5982 (.one 5982 Outputs.chunk05982) (.one 5983
    Outputs.chunk05983)) (.one 5984 Outputs.chunk05984))) (.fork 5987 (.fork 5986 (.fork 5985 (.one 5985
    Outputs.chunk05985) (.one 5986 Outputs.chunk05986)) (.one 5987 Outputs.chunk05987)) (.fork 5990 (.fork 5988
    (.one 5988 Outputs.chunk05988) (.one 5990 Outputs.chunk05990)) (.one 5991 Outputs.chunk05991)))) (.fork 5997
    (.fork 5994 (.fork 5993 (.fork 5992 (.one 5992 Outputs.chunk05992) (.one 5993 Outputs.chunk05993)) (.one 5994
    Outputs.chunk05994)) (.fork 5996 (.fork 5995 (.one 5995 Outputs.chunk05995) (.one 5996 Outputs.chunk05996))
    (.one 5997 Outputs.chunk05997))) (.fork 6001 (.fork 6000 (.fork 5998 (.one 5998 Outputs.chunk05998) (.one 6000
    Outputs.chunk06000)) (.one 6001 Outputs.chunk06001)) (.fork 6002 (.one 6002 Outputs.chunk06002) (.one 6003
    Outputs.chunk06003))))) (.fork 6015 (.fork 6009 (.fork 6006 (.fork 6005 (.fork 6004 (.one 6004
    Outputs.chunk06004) (.one 6005 Outputs.chunk06005)) (.one 6006 Outputs.chunk06006)) (.fork 6008 (.fork 6007
    (.one 6007 Outputs.chunk06007) (.one 6008 Outputs.chunk06008)) (.one 6009 Outputs.chunk06009))) (.fork 6012
    (.fork 6011 (.fork 6010 (.one 6010 Outputs.chunk06010) (.one 6011 Outputs.chunk06011)) (.one 6012
    Outputs.chunk06012)) (.fork 6014 (.fork 6013 (.one 6013 Outputs.chunk06013) (.one 6014 Outputs.chunk06014))
    (.one 6015 Outputs.chunk06015)))) (.fork 6022 (.fork 6019 (.fork 6017 (.fork 6016 (.one 6016 Outputs.chunk06016)
    (.one 6017 Outputs.chunk06017)) (.one 6019 Outputs.chunk06019)) (.fork 6021 (.fork 6020 (.one 6020
    Outputs.chunk06020) (.one 6021 Outputs.chunk06021)) (.one 6022 Outputs.chunk06022))) (.fork 6025 (.fork 6024
    (.fork 6023 (.one 6023 Outputs.chunk06023) (.one 6024 Outputs.chunk06024)) (.one 6025 Outputs.chunk06025))
    (.fork 6026 (.one 6026 Outputs.chunk06026) (.one 6027 Outputs.chunk06027))))))) (.fork 6407 (.fork 6050
    (.fork 6039 (.fork 6033 (.fork 6030 (.fork 6029 (.fork 6028 (.one 6028 Outputs.chunk06028) (.one 6029
    Outputs.chunk06029)) (.one 6030 Outputs.chunk06030)) (.fork 6032 (.fork 6031 (.one 6031 Outputs.chunk06031)
    (.one 6032 Outputs.chunk06032)) (.one 6033 Outputs.chunk06033))) (.fork 6036 (.fork 6035 (.fork 6034 (.one 6034
    Outputs.chunk06034) (.one 6035 Outputs.chunk06035)) (.one 6036 Outputs.chunk06036)) (.fork 6038 (.fork 6037
    (.one 6037 Outputs.chunk06037) (.one 6038 Outputs.chunk06038)) (.one 6039 Outputs.chunk06039)))) (.fork 6045
    (.fork 6042 (.fork 6041 (.fork 6040 (.one 6040 Outputs.chunk06040) (.one 6041 Outputs.chunk06041)) (.one 6042
    Outputs.chunk06042)) (.fork 6044 (.fork 6043 (.one 6043 Outputs.chunk06043) (.one 6044 Outputs.chunk06044))
    (.one 6045 Outputs.chunk06045))) (.fork 6048 (.fork 6047 (.fork 6046 (.one 6046 Outputs.chunk06046) (.one 6047
    Outputs.chunk06047)) (.one 6048 Outputs.chunk06048)) (.fork 6049 (.one 6049 Outputs.chunk06049) (.one 6050
    Outputs.chunk06050))))) (.fork 6396 (.fork 6056 (.fork 6053 (.fork 6052 (.fork 6051 (.one 6051
    Outputs.chunk06051) (.one 6052 Outputs.chunk06052)) (.one 6053 Outputs.chunk06053)) (.fork 6055 (.fork 6054
    (.one 6054 Outputs.chunk06054) (.one 6055 Outputs.chunk06055)) (.one 6056 Outputs.chunk06056))) (.fork 6059
    (.fork 6058 (.fork 6057 (.one 6057 Outputs.chunk06057) (.one 6058 Outputs.chunk06058)) (.one 6059
    Outputs.chunk06059)) (.fork 6061 (.fork 6060 (.one 6060 Outputs.chunk06060) (.one 6061 Outputs.chunk06061))
    (.one 6396 Outputs.chunk06396)))) (.fork 6402 (.fork 6399 (.fork 6398 (.fork 6397 (.one 6397 Outputs.chunk06397)
    (.one 6398 Outputs.chunk06398)) (.one 6399 Outputs.chunk06399)) (.fork 6401 (.fork 6400 (.one 6400
    Outputs.chunk06400) (.one 6401 Outputs.chunk06401)) (.one 6402 Outputs.chunk06402))) (.fork 6405 (.fork 6404
    (.fork 6403 (.one 6403 Outputs.chunk06403) (.one 6404 Outputs.chunk06404)) (.one 6405 Outputs.chunk06405))
    (.fork 6406 (.one 6406 Outputs.chunk06406) (.one 6407 Outputs.chunk06407)))))) (.fork 6430 (.fork 6419
    (.fork 6413 (.fork 6410 (.fork 6409 (.fork 6408 (.one 6408 Outputs.chunk06408) (.one 6409 Outputs.chunk06409))
    (.one 6410 Outputs.chunk06410)) (.fork 6412 (.fork 6411 (.one 6411 Outputs.chunk06411) (.one 6412
    Outputs.chunk06412)) (.one 6413 Outputs.chunk06413))) (.fork 6416 (.fork 6415 (.fork 6414 (.one 6414
    Outputs.chunk06414) (.one 6415 Outputs.chunk06415)) (.one 6416 Outputs.chunk06416)) (.fork 6418 (.fork 6417
    (.one 6417 Outputs.chunk06417) (.one 6418 Outputs.chunk06418)) (.one 6419 Outputs.chunk06419)))) (.fork 6425
    (.fork 6422 (.fork 6421 (.fork 6420 (.one 6420 Outputs.chunk06420) (.one 6421 Outputs.chunk06421)) (.one 6422
    Outputs.chunk06422)) (.fork 6424 (.fork 6423 (.one 6423 Outputs.chunk06423) (.one 6424 Outputs.chunk06424))
    (.one 6425 Outputs.chunk06425))) (.fork 6428 (.fork 6427 (.fork 6426 (.one 6426 Outputs.chunk06426) (.one 6427
    Outputs.chunk06427)) (.one 6428 Outputs.chunk06428)) (.fork 6429 (.one 6429 Outputs.chunk06429) (.one 6430
    Outputs.chunk06430))))) (.fork 6442 (.fork 6436 (.fork 6433 (.fork 6432 (.fork 6431 (.one 6431
    Outputs.chunk06431) (.one 6432 Outputs.chunk06432)) (.one 6433 Outputs.chunk06433)) (.fork 6435 (.fork 6434
    (.one 6434 Outputs.chunk06434) (.one 6435 Outputs.chunk06435)) (.one 6436 Outputs.chunk06436))) (.fork 6439
    (.fork 6438 (.fork 6437 (.one 6437 Outputs.chunk06437) (.one 6438 Outputs.chunk06438)) (.one 6439
    Outputs.chunk06439)) (.fork 6441 (.fork 6440 (.one 6440 Outputs.chunk06440) (.one 6441 Outputs.chunk06441))
    (.one 6442 Outputs.chunk06442)))) (.fork 6448 (.fork 6445 (.fork 6444 (.fork 6443 (.one 6443 Outputs.chunk06443)
    (.one 6444 Outputs.chunk06444)) (.one 6445 Outputs.chunk06445)) (.fork 6447 (.fork 6446 (.one 6446
    Outputs.chunk06446) (.one 6447 Outputs.chunk06447)) (.one 6448 Outputs.chunk06448))) (.fork 6451 (.fork 6450
    (.fork 6449 (.one 6449 Outputs.chunk06449) (.one 6450 Outputs.chunk06450)) (.one 6451 Outputs.chunk06451))
    (.fork 6452 (.one 6452 Outputs.chunk06452) (.one 6453 Outputs.chunk06453))))))))
  cstart := ChunkTree.get (.fork 56 (.fork 53 (.one 53 CopyStarts.chunk00053) (.one 56 CopyStarts.chunk00056))
    (.one 57 CopyStarts.chunk00057))
  copy := ChunkTree.get (.fork 512 (.fork 510 (.fork 509 (.one 509 Copies.chunk00509) (.one 510 Copies.chunk00510))
    (.fork 511 (.one 511 Copies.chunk00511) (.one 512 Copies.chunk00512))) (.fork 514 (.fork 513 (.one 513
    Copies.chunk00513) (.one 514 Copies.chunk00514)) (.one 524 Copies.chunk00524)))
  label := ChunkTree.get (.one 14 Labels.chunk00014)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 115712 to 115719. -/
theorem rows000 : run test 115712 8 = true := by decide +kernel
/-- Rows 115720 to 115727. -/
theorem rows001 : run test 115720 8 = true := by decide +kernel
/-- Rows 115728 to 115735. -/
theorem rows002 : run test 115728 8 = true := by decide +kernel
/-- Rows 115736 to 115743. -/
theorem rows003 : run test 115736 8 = true := by decide +kernel
/-- Rows 115744 to 115751. -/
theorem rows004 : run test 115744 8 = true := by decide +kernel
/-- Rows 115752 to 115759. -/
theorem rows005 : run test 115752 8 = true := by decide +kernel
/-- Rows 115760 to 115767. -/
theorem rows006 : run test 115760 8 = true := by decide +kernel
/-- Rows 115768 to 115775. -/
theorem rows007 : run test 115768 8 = true := by decide +kernel
/-- Rows 115776 to 115783. -/
theorem rows008 : run test 115776 8 = true := by decide +kernel
/-- Rows 115784 to 115791. -/
theorem rows009 : run test 115784 8 = true := by decide +kernel
/-- Rows 115792 to 115799. -/
theorem rows010 : run test 115792 8 = true := by decide +kernel
/-- Rows 115800 to 115807. -/
theorem rows011 : run test 115800 8 = true := by decide +kernel
/-- Rows 115808 to 115815. -/
theorem rows012 : run test 115808 8 = true := by decide +kernel
/-- Rows 115816 to 115823. -/
theorem rows013 : run test 115816 8 = true := by decide +kernel
/-- Rows 115824 to 115831. -/
theorem rows014 : run test 115824 8 = true := by decide +kernel
/-- Rows 115832 to 115839. -/
theorem rows015 : run test 115832 8 = true := by decide +kernel
/-- Rows 115840 to 115847. -/
theorem rows016 : run test 115840 8 = true := by decide +kernel
/-- Rows 115848 to 115855. -/
theorem rows017 : run test 115848 8 = true := by decide +kernel
/-- Rows 115856 to 115863. -/
theorem rows018 : run test 115856 8 = true := by decide +kernel
/-- Rows 115864 to 115871. -/
theorem rows019 : run test 115864 8 = true := by decide +kernel
/-- Rows 115872 to 115879. -/
theorem rows020 : run test 115872 8 = true := by decide +kernel
/-- Rows 115880 to 115887. -/
theorem rows021 : run test 115880 8 = true := by decide +kernel
/-- Rows 115888 to 115895. -/
theorem rows022 : run test 115888 8 = true := by decide +kernel
/-- Rows 115896 to 115903. -/
theorem rows023 : run test 115896 8 = true := by decide +kernel
/-- Rows 115904 to 115911. -/
theorem rows024 : run test 115904 8 = true := by decide +kernel
/-- Rows 115912 to 115919. -/
theorem rows025 : run test 115912 8 = true := by decide +kernel
/-- Rows 115920 to 115927. -/
theorem rows026 : run test 115920 8 = true := by decide +kernel
/-- Rows 115928 to 115935. -/
theorem rows027 : run test 115928 8 = true := by decide +kernel
/-- Rows 115936 to 115943. -/
theorem rows028 : run test 115936 8 = true := by decide +kernel
/-- Rows 115944 to 115951. -/
theorem rows029 : run test 115944 8 = true := by decide +kernel
/-- Rows 115952 to 115959. -/
theorem rows030 : run test 115952 8 = true := by decide +kernel
/-- Rows 115960 to 115967. -/
theorem rows031 : run test 115960 8 = true := by decide +kernel
/-- Rows 115968 to 115975. -/
theorem rows032 : run test 115968 8 = true := by decide +kernel
/-- Rows 115976 to 115983. -/
theorem rows033 : run test 115976 8 = true := by decide +kernel
/-- Rows 115984 to 115991. -/
theorem rows034 : run test 115984 8 = true := by decide +kernel
/-- Rows 115992 to 115999. -/
theorem rows035 : run test 115992 8 = true := by decide +kernel
/-- Rows 116000 to 116007. -/
theorem rows036 : run test 116000 8 = true := by decide +kernel
/-- Rows 116008 to 116015. -/
theorem rows037 : run test 116008 8 = true := by decide +kernel
/-- Rows 116016 to 116023. -/
theorem rows038 : run test 116016 8 = true := by decide +kernel
/-- Rows 116024 to 116031. -/
theorem rows039 : run test 116024 8 = true := by decide +kernel
/-- Rows 116032 to 116039. -/
theorem rows040 : run test 116032 8 = true := by decide +kernel
/-- Rows 116040 to 116047. -/
theorem rows041 : run test 116040 8 = true := by decide +kernel
/-- Rows 116048 to 116055. -/
theorem rows042 : run test 116048 8 = true := by decide +kernel
/-- Rows 116056 to 116063. -/
theorem rows043 : run test 116056 8 = true := by decide +kernel
/-- Rows 116064 to 116071. -/
theorem rows044 : run test 116064 8 = true := by decide +kernel
/-- Rows 116072 to 116079. -/
theorem rows045 : run test 116072 8 = true := by decide +kernel
/-- Rows 116080 to 116087. -/
theorem rows046 : run test 116080 8 = true := by decide +kernel
/-- Rows 116088 to 116095. -/
theorem rows047 : run test 116088 8 = true := by decide +kernel
/-- Rows 116096 to 116103. -/
theorem rows048 : run test 116096 8 = true := by decide +kernel
/-- Rows 116104 to 116111. -/
theorem rows049 : run test 116104 8 = true := by decide +kernel
/-- Rows 116112 to 116119. -/
theorem rows050 : run test 116112 8 = true := by decide +kernel
/-- Rows 116120 to 116127. -/
theorem rows051 : run test 116120 8 = true := by decide +kernel
/-- Rows 116128 to 116135. -/
theorem rows052 : run test 116128 8 = true := by decide +kernel
/-- Rows 116136 to 116143. -/
theorem rows053 : run test 116136 8 = true := by decide +kernel
/-- Rows 116144 to 116151. -/
theorem rows054 : run test 116144 8 = true := by decide +kernel
/-- Rows 116152 to 116159. -/
theorem rows055 : run test 116152 8 = true := by decide +kernel
/-- Rows 116160 to 116167. -/
theorem rows056 : run test 116160 8 = true := by decide +kernel
/-- Rows 116168 to 116175. -/
theorem rows057 : run test 116168 8 = true := by decide +kernel
/-- Rows 116176 to 116183. -/
theorem rows058 : run test 116176 8 = true := by decide +kernel
/-- Rows 116184 to 116191. -/
theorem rows059 : run test 116184 8 = true := by decide +kernel
/-- Rows 116192 to 116199. -/
theorem rows060 : run test 116192 8 = true := by decide +kernel
/-- Rows 116200 to 116207. -/
theorem rows061 : run test 116200 8 = true := by decide +kernel
/-- Rows 116208 to 116215. -/
theorem rows062 : run test 116208 8 = true := by decide +kernel
/-- Rows 116216 to 116223. -/
theorem rows063 : run test 116216 8 = true := by decide +kernel
/-- Rows 116224 to 116231. -/
theorem rows064 : run test 116224 8 = true := by decide +kernel
/-- Rows 116232 to 116239. -/
theorem rows065 : run test 116232 8 = true := by decide +kernel
/-- Rows 116240 to 116247. -/
theorem rows066 : run test 116240 8 = true := by decide +kernel
/-- Rows 116248 to 116255. -/
theorem rows067 : run test 116248 8 = true := by decide +kernel
/-- Rows 116256 to 116263. -/
theorem rows068 : run test 116256 8 = true := by decide +kernel
/-- Rows 116264 to 116271. -/
theorem rows069 : run test 116264 8 = true := by decide +kernel
/-- Rows 116272 to 116279. -/
theorem rows070 : run test 116272 8 = true := by decide +kernel
/-- Rows 116280 to 116287. -/
theorem rows071 : run test 116280 8 = true := by decide +kernel
/-- Rows 116288 to 116295. -/
theorem rows072 : run test 116288 8 = true := by decide +kernel
/-- Rows 116296 to 116303. -/
theorem rows073 : run test 116296 8 = true := by decide +kernel
/-- Rows 116304 to 116311. -/
theorem rows074 : run test 116304 8 = true := by decide +kernel
/-- Rows 116312 to 116319. -/
theorem rows075 : run test 116312 8 = true := by decide +kernel
/-- Rows 116320 to 116327. -/
theorem rows076 : run test 116320 8 = true := by decide +kernel
/-- Rows 116328 to 116335. -/
theorem rows077 : run test 116328 8 = true := by decide +kernel
/-- Rows 116336 to 116343. -/
theorem rows078 : run test 116336 8 = true := by decide +kernel
/-- Rows 116344 to 116351. -/
theorem rows079 : run test 116344 8 = true := by decide +kernel
/-- Rows 116352 to 116359. -/
theorem rows080 : run test 116352 8 = true := by decide +kernel
/-- Rows 116360 to 116367. -/
theorem rows081 : run test 116360 8 = true := by decide +kernel
/-- Rows 116368 to 116375. -/
theorem rows082 : run test 116368 8 = true := by decide +kernel
/-- Rows 116376 to 116383. -/
theorem rows083 : run test 116376 8 = true := by decide +kernel
/-- Rows 116384 to 116391. -/
theorem rows084 : run test 116384 8 = true := by decide +kernel
/-- Rows 116392 to 116399. -/
theorem rows085 : run test 116392 8 = true := by decide +kernel
/-- Rows 116400 to 116407. -/
theorem rows086 : run test 116400 8 = true := by decide +kernel
/-- Rows 116408 to 116415. -/
theorem rows087 : run test 116408 8 = true := by decide +kernel
/-- Rows 116416 to 116423. -/
theorem rows088 : run test 116416 8 = true := by decide +kernel
/-- Rows 116424 to 116431. -/
theorem rows089 : run test 116424 8 = true := by decide +kernel
/-- Rows 116432 to 116439. -/
theorem rows090 : run test 116432 8 = true := by decide +kernel
/-- Rows 116440 to 116447. -/
theorem rows091 : run test 116440 8 = true := by decide +kernel
/-- Rows 116448 to 116455. -/
theorem rows092 : run test 116448 8 = true := by decide +kernel
/-- Rows 116456 to 116463. -/
theorem rows093 : run test 116456 8 = true := by decide +kernel
/-- Rows 116464 to 116471. -/
theorem rows094 : run test 116464 8 = true := by decide +kernel
/-- Rows 116472 to 116479. -/
theorem rows095 : run test 116472 8 = true := by decide +kernel
/-- Rows 116480 to 116487. -/
theorem rows096 : run test 116480 8 = true := by decide +kernel
/-- Rows 116488 to 116495. -/
theorem rows097 : run test 116488 8 = true := by decide +kernel
/-- Rows 116496 to 116503. -/
theorem rows098 : run test 116496 8 = true := by decide +kernel
/-- Rows 116504 to 116511. -/
theorem rows099 : run test 116504 8 = true := by decide +kernel
/-- Rows 116512 to 116519. -/
theorem rows100 : run test 116512 8 = true := by decide +kernel
/-- Rows 116520 to 116527. -/
theorem rows101 : run test 116520 8 = true := by decide +kernel
/-- Rows 116528 to 116535. -/
theorem rows102 : run test 116528 8 = true := by decide +kernel
/-- Rows 116536 to 116543. -/
theorem rows103 : run test 116536 8 = true := by decide +kernel
/-- Rows 116544 to 116551. -/
theorem rows104 : run test 116544 8 = true := by decide +kernel
/-- Rows 116552 to 116559. -/
theorem rows105 : run test 116552 8 = true := by decide +kernel
/-- Rows 116560 to 116567. -/
theorem rows106 : run test 116560 8 = true := by decide +kernel
/-- Rows 116568 to 116575. -/
theorem rows107 : run test 116568 8 = true := by decide +kernel
/-- Rows 116576 to 116583. -/
theorem rows108 : run test 116576 8 = true := by decide +kernel
/-- Rows 116584 to 116591. -/
theorem rows109 : run test 116584 8 = true := by decide +kernel
/-- Rows 116592 to 116599. -/
theorem rows110 : run test 116592 8 = true := by decide +kernel
/-- Rows 116600 to 116607. -/
theorem rows111 : run test 116600 8 = true := by decide +kernel
/-- Rows 116608 to 116615. -/
theorem rows112 : run test 116608 8 = true := by decide +kernel
/-- Rows 116616 to 116623. -/
theorem rows113 : run test 116616 8 = true := by decide +kernel
/-- Rows 116624 to 116631. -/
theorem rows114 : run test 116624 8 = true := by decide +kernel
/-- Rows 116632 to 116639. -/
theorem rows115 : run test 116632 8 = true := by decide +kernel
/-- Rows 116640 to 116647. -/
theorem rows116 : run test 116640 8 = true := by decide +kernel
/-- Rows 116648 to 116655. -/
theorem rows117 : run test 116648 8 = true := by decide +kernel
/-- Rows 116656 to 116663. -/
theorem rows118 : run test 116656 8 = true := by decide +kernel
/-- Rows 116664 to 116671. -/
theorem rows119 : run test 116664 8 = true := by decide +kernel
/-- Rows 116672 to 116679. -/
theorem rows120 : run test 116672 8 = true := by decide +kernel
/-- Rows 116680 to 116687. -/
theorem rows121 : run test 116680 8 = true := by decide +kernel
/-- Rows 116688 to 116695. -/
theorem rows122 : run test 116688 8 = true := by decide +kernel
/-- Rows 116696 to 116703. -/
theorem rows123 : run test 116696 8 = true := by decide +kernel
/-- Rows 116704 to 116711. -/
theorem rows124 : run test 116704 8 = true := by decide +kernel
/-- Rows 116712 to 116719. -/
theorem rows125 : run test 116712 8 = true := by decide +kernel
/-- Rows 116720 to 116727. -/
theorem rows126 : run test 116720 8 = true := by decide +kernel
/-- Rows 116728 to 116735. -/
theorem rows127 : run test 116728 8 = true := by decide +kernel

/-- Rows 115712 to 115839 pass. -/
theorem upto0016 : Upto test 115712 128 :=
  Upto.nil (p := test) (a := 115712) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 115712 to 115967 pass. -/
theorem upto0032 : Upto test 115712 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 115712 to 116095 pass. -/
theorem upto0048 : Upto test 115712 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 115712 to 116223 pass. -/
theorem upto0064 : Upto test 115712 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 115712 to 116351 pass. -/
theorem upto0080 : Upto test 115712 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 115712 to 116479 pass. -/
theorem upto0096 : Upto test 115712 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 115712 to 116607 pass. -/
theorem upto0112 : Upto test 115712 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 115712 to 116735 pass. -/
theorem rows : Upto test 115712 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part113
