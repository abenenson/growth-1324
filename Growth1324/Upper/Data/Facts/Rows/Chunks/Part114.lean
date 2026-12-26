import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part077
import Growth1324.Upper.Data.Rows.Outputs.Part078
import Growth1324.Upper.Data.Rows.Outputs.Part079
import Growth1324.Upper.Data.Rows.Outputs.Part082
import Growth1324.Upper.Data.Rows.Outputs.Part083

/-! Rows 116736 to 117759 of the row test, window 114 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part114` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part114
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[430,431,432,433,434,454,455,456,457,458,459],[114],[53,54,56,57],
    [6061,6062,6063,6064,6065,6066,6067,6068,6069,6070,6071,6072,6073,6074,6075,6078,6079,6080,6081,6082,6083,6084,
    6085,6087,6088,6089,6090,6091,6092,6093,6094,6095,6096,6097,6098,6099,6100,6101,6102,6103,6104,6105,6106,6107,
    6108,6109,6110,6111,6112,6113,6114,6115,6116,6117,6118,6119,6120,6121,6122,6123,6124,6125,6126,6127,6128,6129,
    6130,6131,6132,6133,6134,6135,6136,6137,6138,6139,6140,6141,6142,6143,6144,6145,6146,6147,6148,6149,6150,6151,
    6152,6153,6154,6155,6156,6157,6158,6159,6160,6161,6162,6163,6164,6165,6166,6167,6168,6169,6170,6171,6172,6173,
    6174,6175,6176,6177,6178,6179,6180,6181,6182,6183,6184,6185,6186,6187,6188,6189,6190,6426,6427,6428,6429,6430,
    6431,6432,6433,6434,6435,6436,6437,6438,6439,6440,6441,6443,6444,6445,6446,6447,6448,6449,6450,6451,6452,6453,
    6454,6455,6456,6457,6458,6459,6460,6461,6462,6463,6464,6465,6466,6467,6468,6469,6470,6471,6472,6473,6474,6475,
    6476,6477,6478,6479,6480,6481,6482,6483,6484,6485,6486,6487,6488,6489],[53,54,56,57],[515,516,517,526,527],[14],
    []]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 454 (.fork 432 (.fork 431 (.fork 430 (.one 430 Edges.chunk00430) (.one 431
    Edges.chunk00431)) (.one 432 Edges.chunk00432)) (.fork 434 (.fork 433 (.one 433 Edges.chunk00433) (.one 434
    Edges.chunk00434)) (.one 454 Edges.chunk00454))) (.fork 457 (.fork 456 (.fork 455 (.one 455 Edges.chunk00455)
    (.one 456 Edges.chunk00456)) (.one 457 Edges.chunk00457)) (.fork 458 (.one 458 Edges.chunk00458) (.one 459
    Edges.chunk00459))))
  gauge := ChunkTree.get (.one 114 Gauges.chunk00114)
  start := ChunkTree.get (.fork 54 (.fork 53 (.one 53 OutputStarts.chunk00053) (.one 54 OutputStarts.chunk00054))
    (.fork 56 (.one 56 OutputStarts.chunk00056) (.one 57 OutputStarts.chunk00057)))
  out := ChunkTree.get (.fork 6158 (.fork 6111 (.fork 6087 (.fork 6072 (.fork 6066 (.fork 6063 (.fork 6062
    (.fork 6061 (.one 6061 Outputs.chunk06061) (.one 6062 Outputs.chunk06062)) (.one 6063 Outputs.chunk06063))
    (.fork 6065 (.fork 6064 (.one 6064 Outputs.chunk06064) (.one 6065 Outputs.chunk06065)) (.one 6066
    Outputs.chunk06066))) (.fork 6069 (.fork 6068 (.fork 6067 (.one 6067 Outputs.chunk06067) (.one 6068
    Outputs.chunk06068)) (.one 6069 Outputs.chunk06069)) (.fork 6071 (.fork 6070 (.one 6070 Outputs.chunk06070)
    (.one 6071 Outputs.chunk06071)) (.one 6072 Outputs.chunk06072)))) (.fork 6080 (.fork 6075 (.fork 6074 (.fork 6073
    (.one 6073 Outputs.chunk06073) (.one 6074 Outputs.chunk06074)) (.one 6075 Outputs.chunk06075)) (.fork 6079
    (.fork 6078 (.one 6078 Outputs.chunk06078) (.one 6079 Outputs.chunk06079)) (.one 6080 Outputs.chunk06080)))
    (.fork 6083 (.fork 6082 (.fork 6081 (.one 6081 Outputs.chunk06081) (.one 6082 Outputs.chunk06082)) (.one 6083
    Outputs.chunk06083)) (.fork 6085 (.fork 6084 (.one 6084 Outputs.chunk06084) (.one 6085 Outputs.chunk06085))
    (.one 6087 Outputs.chunk06087))))) (.fork 6099 (.fork 6093 (.fork 6090 (.fork 6089 (.fork 6088 (.one 6088
    Outputs.chunk06088) (.one 6089 Outputs.chunk06089)) (.one 6090 Outputs.chunk06090)) (.fork 6092 (.fork 6091
    (.one 6091 Outputs.chunk06091) (.one 6092 Outputs.chunk06092)) (.one 6093 Outputs.chunk06093))) (.fork 6096
    (.fork 6095 (.fork 6094 (.one 6094 Outputs.chunk06094) (.one 6095 Outputs.chunk06095)) (.one 6096
    Outputs.chunk06096)) (.fork 6098 (.fork 6097 (.one 6097 Outputs.chunk06097) (.one 6098 Outputs.chunk06098))
    (.one 6099 Outputs.chunk06099)))) (.fork 6105 (.fork 6102 (.fork 6101 (.fork 6100 (.one 6100 Outputs.chunk06100)
    (.one 6101 Outputs.chunk06101)) (.one 6102 Outputs.chunk06102)) (.fork 6104 (.fork 6103 (.one 6103
    Outputs.chunk06103) (.one 6104 Outputs.chunk06104)) (.one 6105 Outputs.chunk06105))) (.fork 6108 (.fork 6107
    (.fork 6106 (.one 6106 Outputs.chunk06106) (.one 6107 Outputs.chunk06107)) (.one 6108 Outputs.chunk06108))
    (.fork 6110 (.fork 6109 (.one 6109 Outputs.chunk06109) (.one 6110 Outputs.chunk06110)) (.one 6111
    Outputs.chunk06111)))))) (.fork 6135 (.fork 6123 (.fork 6117 (.fork 6114 (.fork 6113 (.fork 6112 (.one 6112
    Outputs.chunk06112) (.one 6113 Outputs.chunk06113)) (.one 6114 Outputs.chunk06114)) (.fork 6116 (.fork 6115
    (.one 6115 Outputs.chunk06115) (.one 6116 Outputs.chunk06116)) (.one 6117 Outputs.chunk06117))) (.fork 6120
    (.fork 6119 (.fork 6118 (.one 6118 Outputs.chunk06118) (.one 6119 Outputs.chunk06119)) (.one 6120
    Outputs.chunk06120)) (.fork 6122 (.fork 6121 (.one 6121 Outputs.chunk06121) (.one 6122 Outputs.chunk06122))
    (.one 6123 Outputs.chunk06123)))) (.fork 6129 (.fork 6126 (.fork 6125 (.fork 6124 (.one 6124 Outputs.chunk06124)
    (.one 6125 Outputs.chunk06125)) (.one 6126 Outputs.chunk06126)) (.fork 6128 (.fork 6127 (.one 6127
    Outputs.chunk06127) (.one 6128 Outputs.chunk06128)) (.one 6129 Outputs.chunk06129))) (.fork 6132 (.fork 6131
    (.fork 6130 (.one 6130 Outputs.chunk06130) (.one 6131 Outputs.chunk06131)) (.one 6132 Outputs.chunk06132))
    (.fork 6134 (.fork 6133 (.one 6133 Outputs.chunk06133) (.one 6134 Outputs.chunk06134)) (.one 6135
    Outputs.chunk06135))))) (.fork 6147 (.fork 6141 (.fork 6138 (.fork 6137 (.fork 6136 (.one 6136
    Outputs.chunk06136) (.one 6137 Outputs.chunk06137)) (.one 6138 Outputs.chunk06138)) (.fork 6140 (.fork 6139
    (.one 6139 Outputs.chunk06139) (.one 6140 Outputs.chunk06140)) (.one 6141 Outputs.chunk06141))) (.fork 6144
    (.fork 6143 (.fork 6142 (.one 6142 Outputs.chunk06142) (.one 6143 Outputs.chunk06143)) (.one 6144
    Outputs.chunk06144)) (.fork 6146 (.fork 6145 (.one 6145 Outputs.chunk06145) (.one 6146 Outputs.chunk06146))
    (.one 6147 Outputs.chunk06147)))) (.fork 6153 (.fork 6150 (.fork 6149 (.fork 6148 (.one 6148 Outputs.chunk06148)
    (.one 6149 Outputs.chunk06149)) (.one 6150 Outputs.chunk06150)) (.fork 6152 (.fork 6151 (.one 6151
    Outputs.chunk06151) (.one 6152 Outputs.chunk06152)) (.one 6153 Outputs.chunk06153))) (.fork 6156 (.fork 6155
    (.fork 6154 (.one 6154 Outputs.chunk06154) (.one 6155 Outputs.chunk06155)) (.one 6156 Outputs.chunk06156))
    (.fork 6157 (.one 6157 Outputs.chunk06157) (.one 6158 Outputs.chunk06158))))))) (.fork 6441 (.fork 6182
    (.fork 6170 (.fork 6164 (.fork 6161 (.fork 6160 (.fork 6159 (.one 6159 Outputs.chunk06159) (.one 6160
    Outputs.chunk06160)) (.one 6161 Outputs.chunk06161)) (.fork 6163 (.fork 6162 (.one 6162 Outputs.chunk06162)
    (.one 6163 Outputs.chunk06163)) (.one 6164 Outputs.chunk06164))) (.fork 6167 (.fork 6166 (.fork 6165 (.one 6165
    Outputs.chunk06165) (.one 6166 Outputs.chunk06166)) (.one 6167 Outputs.chunk06167)) (.fork 6169 (.fork 6168
    (.one 6168 Outputs.chunk06168) (.one 6169 Outputs.chunk06169)) (.one 6170 Outputs.chunk06170)))) (.fork 6176
    (.fork 6173 (.fork 6172 (.fork 6171 (.one 6171 Outputs.chunk06171) (.one 6172 Outputs.chunk06172)) (.one 6173
    Outputs.chunk06173)) (.fork 6175 (.fork 6174 (.one 6174 Outputs.chunk06174) (.one 6175 Outputs.chunk06175))
    (.one 6176 Outputs.chunk06176))) (.fork 6179 (.fork 6178 (.fork 6177 (.one 6177 Outputs.chunk06177) (.one 6178
    Outputs.chunk06178)) (.one 6179 Outputs.chunk06179)) (.fork 6181 (.fork 6180 (.one 6180 Outputs.chunk06180)
    (.one 6181 Outputs.chunk06181)) (.one 6182 Outputs.chunk06182))))) (.fork 6429 (.fork 6188 (.fork 6185
    (.fork 6184 (.fork 6183 (.one 6183 Outputs.chunk06183) (.one 6184 Outputs.chunk06184)) (.one 6185
    Outputs.chunk06185)) (.fork 6187 (.fork 6186 (.one 6186 Outputs.chunk06186) (.one 6187 Outputs.chunk06187))
    (.one 6188 Outputs.chunk06188))) (.fork 6426 (.fork 6190 (.fork 6189 (.one 6189 Outputs.chunk06189) (.one 6190
    Outputs.chunk06190)) (.one 6426 Outputs.chunk06426)) (.fork 6428 (.fork 6427 (.one 6427 Outputs.chunk06427)
    (.one 6428 Outputs.chunk06428)) (.one 6429 Outputs.chunk06429)))) (.fork 6435 (.fork 6432 (.fork 6431 (.fork 6430
    (.one 6430 Outputs.chunk06430) (.one 6431 Outputs.chunk06431)) (.one 6432 Outputs.chunk06432)) (.fork 6434
    (.fork 6433 (.one 6433 Outputs.chunk06433) (.one 6434 Outputs.chunk06434)) (.one 6435 Outputs.chunk06435)))
    (.fork 6438 (.fork 6437 (.fork 6436 (.one 6436 Outputs.chunk06436) (.one 6437 Outputs.chunk06437)) (.one 6438
    Outputs.chunk06438)) (.fork 6440 (.fork 6439 (.one 6439 Outputs.chunk06439) (.one 6440 Outputs.chunk06440))
    (.one 6441 Outputs.chunk06441)))))) (.fork 6466 (.fork 6454 (.fork 6448 (.fork 6445 (.fork 6444 (.fork 6443
    (.one 6443 Outputs.chunk06443) (.one 6444 Outputs.chunk06444)) (.one 6445 Outputs.chunk06445)) (.fork 6447
    (.fork 6446 (.one 6446 Outputs.chunk06446) (.one 6447 Outputs.chunk06447)) (.one 6448 Outputs.chunk06448)))
    (.fork 6451 (.fork 6450 (.fork 6449 (.one 6449 Outputs.chunk06449) (.one 6450 Outputs.chunk06450)) (.one 6451
    Outputs.chunk06451)) (.fork 6453 (.fork 6452 (.one 6452 Outputs.chunk06452) (.one 6453 Outputs.chunk06453))
    (.one 6454 Outputs.chunk06454)))) (.fork 6460 (.fork 6457 (.fork 6456 (.fork 6455 (.one 6455 Outputs.chunk06455)
    (.one 6456 Outputs.chunk06456)) (.one 6457 Outputs.chunk06457)) (.fork 6459 (.fork 6458 (.one 6458
    Outputs.chunk06458) (.one 6459 Outputs.chunk06459)) (.one 6460 Outputs.chunk06460))) (.fork 6463 (.fork 6462
    (.fork 6461 (.one 6461 Outputs.chunk06461) (.one 6462 Outputs.chunk06462)) (.one 6463 Outputs.chunk06463))
    (.fork 6465 (.fork 6464 (.one 6464 Outputs.chunk06464) (.one 6465 Outputs.chunk06465)) (.one 6466
    Outputs.chunk06466))))) (.fork 6478 (.fork 6472 (.fork 6469 (.fork 6468 (.fork 6467 (.one 6467
    Outputs.chunk06467) (.one 6468 Outputs.chunk06468)) (.one 6469 Outputs.chunk06469)) (.fork 6471 (.fork 6470
    (.one 6470 Outputs.chunk06470) (.one 6471 Outputs.chunk06471)) (.one 6472 Outputs.chunk06472))) (.fork 6475
    (.fork 6474 (.fork 6473 (.one 6473 Outputs.chunk06473) (.one 6474 Outputs.chunk06474)) (.one 6475
    Outputs.chunk06475)) (.fork 6477 (.fork 6476 (.one 6476 Outputs.chunk06476) (.one 6477 Outputs.chunk06477))
    (.one 6478 Outputs.chunk06478)))) (.fork 6484 (.fork 6481 (.fork 6480 (.fork 6479 (.one 6479 Outputs.chunk06479)
    (.one 6480 Outputs.chunk06480)) (.one 6481 Outputs.chunk06481)) (.fork 6483 (.fork 6482 (.one 6482
    Outputs.chunk06482) (.one 6483 Outputs.chunk06483)) (.one 6484 Outputs.chunk06484))) (.fork 6487 (.fork 6486
    (.fork 6485 (.one 6485 Outputs.chunk06485) (.one 6486 Outputs.chunk06486)) (.one 6487 Outputs.chunk06487))
    (.fork 6488 (.one 6488 Outputs.chunk06488) (.one 6489 Outputs.chunk06489))))))))
  cstart := ChunkTree.get (.fork 54 (.fork 53 (.one 53 CopyStarts.chunk00053) (.one 54 CopyStarts.chunk00054))
    (.fork 56 (.one 56 CopyStarts.chunk00056) (.one 57 CopyStarts.chunk00057)))
  copy := ChunkTree.get (.fork 517 (.fork 516 (.fork 515 (.one 515 Copies.chunk00515) (.one 516 Copies.chunk00516))
    (.one 517 Copies.chunk00517)) (.fork 526 (.one 526 Copies.chunk00526) (.one 527 Copies.chunk00527)))
  label := ChunkTree.get (.one 14 Labels.chunk00014)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 116736 to 116743. -/
theorem rows000 : run test 116736 8 = true := by decide +kernel
/-- Rows 116744 to 116751. -/
theorem rows001 : run test 116744 8 = true := by decide +kernel
/-- Rows 116752 to 116759. -/
theorem rows002 : run test 116752 8 = true := by decide +kernel
/-- Rows 116760 to 116767. -/
theorem rows003 : run test 116760 8 = true := by decide +kernel
/-- Rows 116768 to 116775. -/
theorem rows004 : run test 116768 8 = true := by decide +kernel
/-- Rows 116776 to 116783. -/
theorem rows005 : run test 116776 8 = true := by decide +kernel
/-- Rows 116784 to 116791. -/
theorem rows006 : run test 116784 8 = true := by decide +kernel
/-- Rows 116792 to 116799. -/
theorem rows007 : run test 116792 8 = true := by decide +kernel
/-- Rows 116800 to 116807. -/
theorem rows008 : run test 116800 8 = true := by decide +kernel
/-- Rows 116808 to 116815. -/
theorem rows009 : run test 116808 8 = true := by decide +kernel
/-- Rows 116816 to 116823. -/
theorem rows010 : run test 116816 8 = true := by decide +kernel
/-- Rows 116824 to 116831. -/
theorem rows011 : run test 116824 8 = true := by decide +kernel
/-- Rows 116832 to 116839. -/
theorem rows012 : run test 116832 8 = true := by decide +kernel
/-- Rows 116840 to 116847. -/
theorem rows013 : run test 116840 8 = true := by decide +kernel
/-- Rows 116848 to 116855. -/
theorem rows014 : run test 116848 8 = true := by decide +kernel
/-- Rows 116856 to 116863. -/
theorem rows015 : run test 116856 8 = true := by decide +kernel
/-- Rows 116864 to 116871. -/
theorem rows016 : run test 116864 8 = true := by decide +kernel
/-- Rows 116872 to 116879. -/
theorem rows017 : run test 116872 8 = true := by decide +kernel
/-- Rows 116880 to 116887. -/
theorem rows018 : run test 116880 8 = true := by decide +kernel
/-- Rows 116888 to 116895. -/
theorem rows019 : run test 116888 8 = true := by decide +kernel
/-- Rows 116896 to 116903. -/
theorem rows020 : run test 116896 8 = true := by decide +kernel
/-- Rows 116904 to 116911. -/
theorem rows021 : run test 116904 8 = true := by decide +kernel
/-- Rows 116912 to 116919. -/
theorem rows022 : run test 116912 8 = true := by decide +kernel
/-- Rows 116920 to 116927. -/
theorem rows023 : run test 116920 8 = true := by decide +kernel
/-- Rows 116928 to 116935. -/
theorem rows024 : run test 116928 8 = true := by decide +kernel
/-- Rows 116936 to 116943. -/
theorem rows025 : run test 116936 8 = true := by decide +kernel
/-- Rows 116944 to 116951. -/
theorem rows026 : run test 116944 8 = true := by decide +kernel
/-- Rows 116952 to 116959. -/
theorem rows027 : run test 116952 8 = true := by decide +kernel
/-- Rows 116960 to 116967. -/
theorem rows028 : run test 116960 8 = true := by decide +kernel
/-- Rows 116968 to 116975. -/
theorem rows029 : run test 116968 8 = true := by decide +kernel
/-- Rows 116976 to 116983. -/
theorem rows030 : run test 116976 8 = true := by decide +kernel
/-- Rows 116984 to 116991. -/
theorem rows031 : run test 116984 8 = true := by decide +kernel
/-- Rows 116992 to 116999. -/
theorem rows032 : run test 116992 8 = true := by decide +kernel
/-- Rows 117000 to 117007. -/
theorem rows033 : run test 117000 8 = true := by decide +kernel
/-- Rows 117008 to 117015. -/
theorem rows034 : run test 117008 8 = true := by decide +kernel
/-- Rows 117016 to 117023. -/
theorem rows035 : run test 117016 8 = true := by decide +kernel
/-- Rows 117024 to 117031. -/
theorem rows036 : run test 117024 8 = true := by decide +kernel
/-- Rows 117032 to 117039. -/
theorem rows037 : run test 117032 8 = true := by decide +kernel
/-- Rows 117040 to 117047. -/
theorem rows038 : run test 117040 8 = true := by decide +kernel
/-- Rows 117048 to 117055. -/
theorem rows039 : run test 117048 8 = true := by decide +kernel
/-- Rows 117056 to 117063. -/
theorem rows040 : run test 117056 8 = true := by decide +kernel
/-- Rows 117064 to 117071. -/
theorem rows041 : run test 117064 8 = true := by decide +kernel
/-- Rows 117072 to 117079. -/
theorem rows042 : run test 117072 8 = true := by decide +kernel
/-- Rows 117080 to 117087. -/
theorem rows043 : run test 117080 8 = true := by decide +kernel
/-- Rows 117088 to 117095. -/
theorem rows044 : run test 117088 8 = true := by decide +kernel
/-- Rows 117096 to 117103. -/
theorem rows045 : run test 117096 8 = true := by decide +kernel
/-- Rows 117104 to 117111. -/
theorem rows046 : run test 117104 8 = true := by decide +kernel
/-- Rows 117112 to 117119. -/
theorem rows047 : run test 117112 8 = true := by decide +kernel
/-- Rows 117120 to 117127. -/
theorem rows048 : run test 117120 8 = true := by decide +kernel
/-- Rows 117128 to 117135. -/
theorem rows049 : run test 117128 8 = true := by decide +kernel
/-- Rows 117136 to 117143. -/
theorem rows050 : run test 117136 8 = true := by decide +kernel
/-- Rows 117144 to 117151. -/
theorem rows051 : run test 117144 8 = true := by decide +kernel
/-- Rows 117152 to 117159. -/
theorem rows052 : run test 117152 8 = true := by decide +kernel
/-- Rows 117160 to 117167. -/
theorem rows053 : run test 117160 8 = true := by decide +kernel
/-- Rows 117168 to 117175. -/
theorem rows054 : run test 117168 8 = true := by decide +kernel
/-- Rows 117176 to 117183. -/
theorem rows055 : run test 117176 8 = true := by decide +kernel
/-- Rows 117184 to 117191. -/
theorem rows056 : run test 117184 8 = true := by decide +kernel
/-- Rows 117192 to 117199. -/
theorem rows057 : run test 117192 8 = true := by decide +kernel
/-- Rows 117200 to 117207. -/
theorem rows058 : run test 117200 8 = true := by decide +kernel
/-- Rows 117208 to 117215. -/
theorem rows059 : run test 117208 8 = true := by decide +kernel
/-- Rows 117216 to 117223. -/
theorem rows060 : run test 117216 8 = true := by decide +kernel
/-- Rows 117224 to 117231. -/
theorem rows061 : run test 117224 8 = true := by decide +kernel
/-- Rows 117232 to 117239. -/
theorem rows062 : run test 117232 8 = true := by decide +kernel
/-- Rows 117240 to 117247. -/
theorem rows063 : run test 117240 8 = true := by decide +kernel
/-- Rows 117248 to 117255. -/
theorem rows064 : run test 117248 8 = true := by decide +kernel
/-- Rows 117256 to 117263. -/
theorem rows065 : run test 117256 8 = true := by decide +kernel
/-- Rows 117264 to 117271. -/
theorem rows066 : run test 117264 8 = true := by decide +kernel
/-- Rows 117272 to 117279. -/
theorem rows067 : run test 117272 8 = true := by decide +kernel
/-- Rows 117280 to 117287. -/
theorem rows068 : run test 117280 8 = true := by decide +kernel
/-- Rows 117288 to 117295. -/
theorem rows069 : run test 117288 8 = true := by decide +kernel
/-- Rows 117296 to 117303. -/
theorem rows070 : run test 117296 8 = true := by decide +kernel
/-- Rows 117304 to 117311. -/
theorem rows071 : run test 117304 8 = true := by decide +kernel
/-- Rows 117312 to 117319. -/
theorem rows072 : run test 117312 8 = true := by decide +kernel
/-- Rows 117320 to 117327. -/
theorem rows073 : run test 117320 8 = true := by decide +kernel
/-- Rows 117328 to 117335. -/
theorem rows074 : run test 117328 8 = true := by decide +kernel
/-- Rows 117336 to 117343. -/
theorem rows075 : run test 117336 8 = true := by decide +kernel
/-- Rows 117344 to 117351. -/
theorem rows076 : run test 117344 8 = true := by decide +kernel
/-- Rows 117352 to 117359. -/
theorem rows077 : run test 117352 8 = true := by decide +kernel
/-- Rows 117360 to 117367. -/
theorem rows078 : run test 117360 8 = true := by decide +kernel
/-- Rows 117368 to 117375. -/
theorem rows079 : run test 117368 8 = true := by decide +kernel
/-- Rows 117376 to 117383. -/
theorem rows080 : run test 117376 8 = true := by decide +kernel
/-- Rows 117384 to 117391. -/
theorem rows081 : run test 117384 8 = true := by decide +kernel
/-- Rows 117392 to 117399. -/
theorem rows082 : run test 117392 8 = true := by decide +kernel
/-- Rows 117400 to 117407. -/
theorem rows083 : run test 117400 8 = true := by decide +kernel
/-- Rows 117408 to 117415. -/
theorem rows084 : run test 117408 8 = true := by decide +kernel
/-- Rows 117416 to 117423. -/
theorem rows085 : run test 117416 8 = true := by decide +kernel
/-- Rows 117424 to 117431. -/
theorem rows086 : run test 117424 8 = true := by decide +kernel
/-- Rows 117432 to 117439. -/
theorem rows087 : run test 117432 8 = true := by decide +kernel
/-- Rows 117440 to 117447. -/
theorem rows088 : run test 117440 8 = true := by decide +kernel
/-- Rows 117448 to 117455. -/
theorem rows089 : run test 117448 8 = true := by decide +kernel
/-- Rows 117456 to 117463. -/
theorem rows090 : run test 117456 8 = true := by decide +kernel
/-- Rows 117464 to 117471. -/
theorem rows091 : run test 117464 8 = true := by decide +kernel
/-- Rows 117472 to 117479. -/
theorem rows092 : run test 117472 8 = true := by decide +kernel
/-- Rows 117480 to 117487. -/
theorem rows093 : run test 117480 8 = true := by decide +kernel
/-- Rows 117488 to 117495. -/
theorem rows094 : run test 117488 8 = true := by decide +kernel
/-- Rows 117496 to 117503. -/
theorem rows095 : run test 117496 8 = true := by decide +kernel
/-- Rows 117504 to 117511. -/
theorem rows096 : run test 117504 8 = true := by decide +kernel
/-- Rows 117512 to 117519. -/
theorem rows097 : run test 117512 8 = true := by decide +kernel
/-- Rows 117520 to 117527. -/
theorem rows098 : run test 117520 8 = true := by decide +kernel
/-- Rows 117528 to 117535. -/
theorem rows099 : run test 117528 8 = true := by decide +kernel
/-- Rows 117536 to 117543. -/
theorem rows100 : run test 117536 8 = true := by decide +kernel
/-- Rows 117544 to 117551. -/
theorem rows101 : run test 117544 8 = true := by decide +kernel
/-- Rows 117552 to 117559. -/
theorem rows102 : run test 117552 8 = true := by decide +kernel
/-- Rows 117560 to 117567. -/
theorem rows103 : run test 117560 8 = true := by decide +kernel
/-- Rows 117568 to 117575. -/
theorem rows104 : run test 117568 8 = true := by decide +kernel
/-- Rows 117576 to 117583. -/
theorem rows105 : run test 117576 8 = true := by decide +kernel
/-- Rows 117584 to 117591. -/
theorem rows106 : run test 117584 8 = true := by decide +kernel
/-- Rows 117592 to 117599. -/
theorem rows107 : run test 117592 8 = true := by decide +kernel
/-- Rows 117600 to 117607. -/
theorem rows108 : run test 117600 8 = true := by decide +kernel
/-- Rows 117608 to 117615. -/
theorem rows109 : run test 117608 8 = true := by decide +kernel
/-- Rows 117616 to 117623. -/
theorem rows110 : run test 117616 8 = true := by decide +kernel
/-- Rows 117624 to 117631. -/
theorem rows111 : run test 117624 8 = true := by decide +kernel
/-- Rows 117632 to 117639. -/
theorem rows112 : run test 117632 8 = true := by decide +kernel
/-- Rows 117640 to 117647. -/
theorem rows113 : run test 117640 8 = true := by decide +kernel
/-- Rows 117648 to 117655. -/
theorem rows114 : run test 117648 8 = true := by decide +kernel
/-- Rows 117656 to 117663. -/
theorem rows115 : run test 117656 8 = true := by decide +kernel
/-- Rows 117664 to 117671. -/
theorem rows116 : run test 117664 8 = true := by decide +kernel
/-- Rows 117672 to 117679. -/
theorem rows117 : run test 117672 8 = true := by decide +kernel
/-- Rows 117680 to 117687. -/
theorem rows118 : run test 117680 8 = true := by decide +kernel
/-- Rows 117688 to 117695. -/
theorem rows119 : run test 117688 8 = true := by decide +kernel
/-- Rows 117696 to 117703. -/
theorem rows120 : run test 117696 8 = true := by decide +kernel
/-- Rows 117704 to 117711. -/
theorem rows121 : run test 117704 8 = true := by decide +kernel
/-- Rows 117712 to 117719. -/
theorem rows122 : run test 117712 8 = true := by decide +kernel
/-- Rows 117720 to 117727. -/
theorem rows123 : run test 117720 8 = true := by decide +kernel
/-- Rows 117728 to 117735. -/
theorem rows124 : run test 117728 8 = true := by decide +kernel
/-- Rows 117736 to 117743. -/
theorem rows125 : run test 117736 8 = true := by decide +kernel
/-- Rows 117744 to 117751. -/
theorem rows126 : run test 117744 8 = true := by decide +kernel
/-- Rows 117752 to 117759. -/
theorem rows127 : run test 117752 8 = true := by decide +kernel

/-- Rows 116736 to 116863 pass. -/
theorem upto0016 : Upto test 116736 128 :=
  Upto.nil (p := test) (a := 116736) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 116736 to 116991 pass. -/
theorem upto0032 : Upto test 116736 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 116736 to 117119 pass. -/
theorem upto0048 : Upto test 116736 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 116736 to 117247 pass. -/
theorem upto0064 : Upto test 116736 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 116736 to 117375 pass. -/
theorem upto0080 : Upto test 116736 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 116736 to 117503 pass. -/
theorem upto0096 : Upto test 116736 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 116736 to 117631 pass. -/
theorem upto0112 : Upto test 116736 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 116736 to 117759 pass. -/
theorem rows : Upto test 116736 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part114
