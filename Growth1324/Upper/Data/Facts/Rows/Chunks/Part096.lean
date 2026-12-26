import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part061
import Growth1324.Upper.Data.Rows.Outputs.Part062
import Growth1324.Upper.Data.Rows.Outputs.Part065
import Growth1324.Upper.Data.Rows.Outputs.Part066
import Growth1324.Upper.Data.Rows.Outputs.Part067
import Growth1324.Upper.Data.Rows.Outputs.Part068

/-! Rows 98304 to 99327 of the row test, window 96 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part096` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part096
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[358,359,360,361,362,369,370,381,382,383,384,385,386,387],[96],[44,45,
    46,47,48],[4774,4775,4776,4777,4778,4779,4780,4781,4782,4785,4786,4787,4788,4789,4790,4791,4792,4795,4796,4797,
    4798,4799,4800,4801,4802,4803,4805,4806,4807,4808,4809,4810,4811,4812,4813,4814,4815,4816,4817,4818,4819,4820,
    4821,4822,4823,4824,4825,4826,4827,4828,4829,4830,4831,4832,4833,4834,4835,4836,4837,4838,4839,4840,4841,4842,
    4843,4844,4845,4846,4847,4848,4849,4850,4851,4852,4853,4854,4855,4856,4857,4858,4859,4860,4861,4862,4863,4864,
    4865,4866,4867,4868,4869,4870,4871,4872,4873,4874,4875,4876,4877,4878,4879,4880,4882,4883,4884,4885,4886,4887,
    5095,5096,5097,5098,5099,5100,5101,5102,5103,5104,5105,5106,5107,5108,5109,5110,5111,5112,5113,5114,5115,5116,
    5117,5118,5119,5120,5121,5122,5123,5124,5125,5126,5127,5128,5129,5130,5131,5132,5133,5134,5135,5136,5137,5138,
    5139,5140,5141,5142,5143,5198,5199,5200,5201,5202,5203,5204,5205,5206,5207,5208,5209,5210,5211,5212,5213,5214,
    5215,5216,5217,5218,5219,5220,5221,5222,5223,5224,5225,5226,5227,5228,5229,5230,5231,5232,5233,5234,5235,5236,
    5237,5238,5239,5240,5241,5242,5243,5244,5245,5246,5247,5248,5249,5250,5251,5252,5253,5254,5255,5256,5257,5258,
    5259,5260,5261,5262,5263,5264,5265,5266,5267,5268,5269,5270,5271,5272,5273,5274,5275,5276,5277,5278,5279,5280,
    5281,5282,5283,5284,5285,5286,5287,5288,5289,5290,5291,5292,5293,5294,5295,5296,5297,5298,5299,5300,5301,5302,
    5303,5304,5305,5306,5307,5308,5309,5310,5311,5312,5313],[44,45,46,47,48],[414,415,416,417,418,419,420,421,422,423,
    424,425,431,432,433,434,435,436],[8],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 370 (.fork 361 (.fork 359 (.fork 358 (.one 358 Edges.chunk00358) (.one 359
    Edges.chunk00359)) (.fork 360 (.one 360 Edges.chunk00360) (.one 361 Edges.chunk00361))) (.fork 369 (.fork 362
    (.one 362 Edges.chunk00362) (.one 369 Edges.chunk00369)) (.one 370 Edges.chunk00370))) (.fork 384 (.fork 382
    (.fork 381 (.one 381 Edges.chunk00381) (.one 382 Edges.chunk00382)) (.fork 383 (.one 383 Edges.chunk00383)
    (.one 384 Edges.chunk00384))) (.fork 386 (.fork 385 (.one 385 Edges.chunk00385) (.one 386 Edges.chunk00386))
    (.one 387 Edges.chunk00387))))
  gauge := ChunkTree.get (.one 96 Gauges.chunk00096)
  start := ChunkTree.get (.fork 46 (.fork 45 (.fork 44 (.one 44 OutputStarts.chunk00044) (.one 45
    OutputStarts.chunk00045)) (.one 46 OutputStarts.chunk00046)) (.fork 47 (.one 47 OutputStarts.chunk00047) (.one 48
    OutputStarts.chunk00048)))
  out := ChunkTree.get (.fork 5123 (.fork 4847 (.fork 4813 (.fork 4795 (.fork 4782 (.fork 4778 (.fork 4776
    (.fork 4775 (.fork 4774 (.one 4774 Outputs.chunk04774) (.one 4775 Outputs.chunk04775)) (.one 4776
    Outputs.chunk04776)) (.fork 4777 (.one 4777 Outputs.chunk04777) (.one 4778 Outputs.chunk04778))) (.fork 4780
    (.fork 4779 (.one 4779 Outputs.chunk04779) (.one 4780 Outputs.chunk04780)) (.fork 4781 (.one 4781
    Outputs.chunk04781) (.one 4782 Outputs.chunk04782)))) (.fork 4789 (.fork 4787 (.fork 4786 (.fork 4785 (.one 4785
    Outputs.chunk04785) (.one 4786 Outputs.chunk04786)) (.one 4787 Outputs.chunk04787)) (.fork 4788 (.one 4788
    Outputs.chunk04788) (.one 4789 Outputs.chunk04789))) (.fork 4791 (.fork 4790 (.one 4790 Outputs.chunk04790)
    (.one 4791 Outputs.chunk04791)) (.fork 4792 (.one 4792 Outputs.chunk04792) (.one 4795 Outputs.chunk04795)))))
    (.fork 4805 (.fork 4800 (.fork 4798 (.fork 4797 (.fork 4796 (.one 4796 Outputs.chunk04796) (.one 4797
    Outputs.chunk04797)) (.one 4798 Outputs.chunk04798)) (.fork 4799 (.one 4799 Outputs.chunk04799) (.one 4800
    Outputs.chunk04800))) (.fork 4802 (.fork 4801 (.one 4801 Outputs.chunk04801) (.one 4802 Outputs.chunk04802))
    (.fork 4803 (.one 4803 Outputs.chunk04803) (.one 4805 Outputs.chunk04805)))) (.fork 4809 (.fork 4807 (.fork 4806
    (.one 4806 Outputs.chunk04806) (.one 4807 Outputs.chunk04807)) (.fork 4808 (.one 4808 Outputs.chunk04808)
    (.one 4809 Outputs.chunk04809))) (.fork 4811 (.fork 4810 (.one 4810 Outputs.chunk04810) (.one 4811
    Outputs.chunk04811)) (.fork 4812 (.one 4812 Outputs.chunk04812) (.one 4813 Outputs.chunk04813)))))) (.fork 4830
    (.fork 4822 (.fork 4818 (.fork 4816 (.fork 4815 (.fork 4814 (.one 4814 Outputs.chunk04814) (.one 4815
    Outputs.chunk04815)) (.one 4816 Outputs.chunk04816)) (.fork 4817 (.one 4817 Outputs.chunk04817) (.one 4818
    Outputs.chunk04818))) (.fork 4820 (.fork 4819 (.one 4819 Outputs.chunk04819) (.one 4820 Outputs.chunk04820))
    (.fork 4821 (.one 4821 Outputs.chunk04821) (.one 4822 Outputs.chunk04822)))) (.fork 4826 (.fork 4824 (.fork 4823
    (.one 4823 Outputs.chunk04823) (.one 4824 Outputs.chunk04824)) (.fork 4825 (.one 4825 Outputs.chunk04825)
    (.one 4826 Outputs.chunk04826))) (.fork 4828 (.fork 4827 (.one 4827 Outputs.chunk04827) (.one 4828
    Outputs.chunk04828)) (.fork 4829 (.one 4829 Outputs.chunk04829) (.one 4830 Outputs.chunk04830))))) (.fork 4839
    (.fork 4835 (.fork 4833 (.fork 4832 (.fork 4831 (.one 4831 Outputs.chunk04831) (.one 4832 Outputs.chunk04832))
    (.one 4833 Outputs.chunk04833)) (.fork 4834 (.one 4834 Outputs.chunk04834) (.one 4835 Outputs.chunk04835)))
    (.fork 4837 (.fork 4836 (.one 4836 Outputs.chunk04836) (.one 4837 Outputs.chunk04837)) (.fork 4838 (.one 4838
    Outputs.chunk04838) (.one 4839 Outputs.chunk04839)))) (.fork 4843 (.fork 4841 (.fork 4840 (.one 4840
    Outputs.chunk04840) (.one 4841 Outputs.chunk04841)) (.fork 4842 (.one 4842 Outputs.chunk04842) (.one 4843
    Outputs.chunk04843))) (.fork 4845 (.fork 4844 (.one 4844 Outputs.chunk04844) (.one 4845 Outputs.chunk04845))
    (.fork 4846 (.one 4846 Outputs.chunk04846) (.one 4847 Outputs.chunk04847))))))) (.fork 4882 (.fork 4864
    (.fork 4856 (.fork 4852 (.fork 4850 (.fork 4849 (.fork 4848 (.one 4848 Outputs.chunk04848) (.one 4849
    Outputs.chunk04849)) (.one 4850 Outputs.chunk04850)) (.fork 4851 (.one 4851 Outputs.chunk04851) (.one 4852
    Outputs.chunk04852))) (.fork 4854 (.fork 4853 (.one 4853 Outputs.chunk04853) (.one 4854 Outputs.chunk04854))
    (.fork 4855 (.one 4855 Outputs.chunk04855) (.one 4856 Outputs.chunk04856)))) (.fork 4860 (.fork 4858 (.fork 4857
    (.one 4857 Outputs.chunk04857) (.one 4858 Outputs.chunk04858)) (.fork 4859 (.one 4859 Outputs.chunk04859)
    (.one 4860 Outputs.chunk04860))) (.fork 4862 (.fork 4861 (.one 4861 Outputs.chunk04861) (.one 4862
    Outputs.chunk04862)) (.fork 4863 (.one 4863 Outputs.chunk04863) (.one 4864 Outputs.chunk04864))))) (.fork 4873
    (.fork 4869 (.fork 4867 (.fork 4866 (.fork 4865 (.one 4865 Outputs.chunk04865) (.one 4866 Outputs.chunk04866))
    (.one 4867 Outputs.chunk04867)) (.fork 4868 (.one 4868 Outputs.chunk04868) (.one 4869 Outputs.chunk04869)))
    (.fork 4871 (.fork 4870 (.one 4870 Outputs.chunk04870) (.one 4871 Outputs.chunk04871)) (.fork 4872 (.one 4872
    Outputs.chunk04872) (.one 4873 Outputs.chunk04873)))) (.fork 4877 (.fork 4875 (.fork 4874 (.one 4874
    Outputs.chunk04874) (.one 4875 Outputs.chunk04875)) (.fork 4876 (.one 4876 Outputs.chunk04876) (.one 4877
    Outputs.chunk04877))) (.fork 4879 (.fork 4878 (.one 4878 Outputs.chunk04878) (.one 4879 Outputs.chunk04879))
    (.fork 4880 (.one 4880 Outputs.chunk04880) (.one 4882 Outputs.chunk04882)))))) (.fork 5106 (.fork 5098
    (.fork 4887 (.fork 4885 (.fork 4884 (.fork 4883 (.one 4883 Outputs.chunk04883) (.one 4884 Outputs.chunk04884))
    (.one 4885 Outputs.chunk04885)) (.fork 4886 (.one 4886 Outputs.chunk04886) (.one 4887 Outputs.chunk04887)))
    (.fork 5096 (.fork 5095 (.one 5095 Outputs.chunk05095) (.one 5096 Outputs.chunk05096)) (.fork 5097 (.one 5097
    Outputs.chunk05097) (.one 5098 Outputs.chunk05098)))) (.fork 5102 (.fork 5100 (.fork 5099 (.one 5099
    Outputs.chunk05099) (.one 5100 Outputs.chunk05100)) (.fork 5101 (.one 5101 Outputs.chunk05101) (.one 5102
    Outputs.chunk05102))) (.fork 5104 (.fork 5103 (.one 5103 Outputs.chunk05103) (.one 5104 Outputs.chunk05104))
    (.fork 5105 (.one 5105 Outputs.chunk05105) (.one 5106 Outputs.chunk05106))))) (.fork 5115 (.fork 5111 (.fork 5109
    (.fork 5108 (.fork 5107 (.one 5107 Outputs.chunk05107) (.one 5108 Outputs.chunk05108)) (.one 5109
    Outputs.chunk05109)) (.fork 5110 (.one 5110 Outputs.chunk05110) (.one 5111 Outputs.chunk05111))) (.fork 5113
    (.fork 5112 (.one 5112 Outputs.chunk05112) (.one 5113 Outputs.chunk05113)) (.fork 5114 (.one 5114
    Outputs.chunk05114) (.one 5115 Outputs.chunk05115)))) (.fork 5119 (.fork 5117 (.fork 5116 (.one 5116
    Outputs.chunk05116) (.one 5117 Outputs.chunk05117)) (.fork 5118 (.one 5118 Outputs.chunk05118) (.one 5119
    Outputs.chunk05119))) (.fork 5121 (.fork 5120 (.one 5120 Outputs.chunk05120) (.one 5121 Outputs.chunk05121))
    (.fork 5122 (.one 5122 Outputs.chunk05122) (.one 5123 Outputs.chunk05123)))))))) (.fork 5245 (.fork 5211
    (.fork 5140 (.fork 5132 (.fork 5128 (.fork 5126 (.fork 5125 (.fork 5124 (.one 5124 Outputs.chunk05124) (.one 5125
    Outputs.chunk05125)) (.one 5126 Outputs.chunk05126)) (.fork 5127 (.one 5127 Outputs.chunk05127) (.one 5128
    Outputs.chunk05128))) (.fork 5130 (.fork 5129 (.one 5129 Outputs.chunk05129) (.one 5130 Outputs.chunk05130))
    (.fork 5131 (.one 5131 Outputs.chunk05131) (.one 5132 Outputs.chunk05132)))) (.fork 5136 (.fork 5134 (.fork 5133
    (.one 5133 Outputs.chunk05133) (.one 5134 Outputs.chunk05134)) (.fork 5135 (.one 5135 Outputs.chunk05135)
    (.one 5136 Outputs.chunk05136))) (.fork 5138 (.fork 5137 (.one 5137 Outputs.chunk05137) (.one 5138
    Outputs.chunk05138)) (.fork 5139 (.one 5139 Outputs.chunk05139) (.one 5140 Outputs.chunk05140))))) (.fork 5203
    (.fork 5199 (.fork 5143 (.fork 5142 (.fork 5141 (.one 5141 Outputs.chunk05141) (.one 5142 Outputs.chunk05142))
    (.one 5143 Outputs.chunk05143)) (.fork 5198 (.one 5198 Outputs.chunk05198) (.one 5199 Outputs.chunk05199)))
    (.fork 5201 (.fork 5200 (.one 5200 Outputs.chunk05200) (.one 5201 Outputs.chunk05201)) (.fork 5202 (.one 5202
    Outputs.chunk05202) (.one 5203 Outputs.chunk05203)))) (.fork 5207 (.fork 5205 (.fork 5204 (.one 5204
    Outputs.chunk05204) (.one 5205 Outputs.chunk05205)) (.fork 5206 (.one 5206 Outputs.chunk05206) (.one 5207
    Outputs.chunk05207))) (.fork 5209 (.fork 5208 (.one 5208 Outputs.chunk05208) (.one 5209 Outputs.chunk05209))
    (.fork 5210 (.one 5210 Outputs.chunk05210) (.one 5211 Outputs.chunk05211)))))) (.fork 5228 (.fork 5220
    (.fork 5216 (.fork 5214 (.fork 5213 (.fork 5212 (.one 5212 Outputs.chunk05212) (.one 5213 Outputs.chunk05213))
    (.one 5214 Outputs.chunk05214)) (.fork 5215 (.one 5215 Outputs.chunk05215) (.one 5216 Outputs.chunk05216)))
    (.fork 5218 (.fork 5217 (.one 5217 Outputs.chunk05217) (.one 5218 Outputs.chunk05218)) (.fork 5219 (.one 5219
    Outputs.chunk05219) (.one 5220 Outputs.chunk05220)))) (.fork 5224 (.fork 5222 (.fork 5221 (.one 5221
    Outputs.chunk05221) (.one 5222 Outputs.chunk05222)) (.fork 5223 (.one 5223 Outputs.chunk05223) (.one 5224
    Outputs.chunk05224))) (.fork 5226 (.fork 5225 (.one 5225 Outputs.chunk05225) (.one 5226 Outputs.chunk05226))
    (.fork 5227 (.one 5227 Outputs.chunk05227) (.one 5228 Outputs.chunk05228))))) (.fork 5237 (.fork 5233 (.fork 5231
    (.fork 5230 (.fork 5229 (.one 5229 Outputs.chunk05229) (.one 5230 Outputs.chunk05230)) (.one 5231
    Outputs.chunk05231)) (.fork 5232 (.one 5232 Outputs.chunk05232) (.one 5233 Outputs.chunk05233))) (.fork 5235
    (.fork 5234 (.one 5234 Outputs.chunk05234) (.one 5235 Outputs.chunk05235)) (.fork 5236 (.one 5236
    Outputs.chunk05236) (.one 5237 Outputs.chunk05237)))) (.fork 5241 (.fork 5239 (.fork 5238 (.one 5238
    Outputs.chunk05238) (.one 5239 Outputs.chunk05239)) (.fork 5240 (.one 5240 Outputs.chunk05240) (.one 5241
    Outputs.chunk05241))) (.fork 5243 (.fork 5242 (.one 5242 Outputs.chunk05242) (.one 5243 Outputs.chunk05243))
    (.fork 5244 (.one 5244 Outputs.chunk05244) (.one 5245 Outputs.chunk05245))))))) (.fork 5279 (.fork 5262
    (.fork 5254 (.fork 5250 (.fork 5248 (.fork 5247 (.fork 5246 (.one 5246 Outputs.chunk05246) (.one 5247
    Outputs.chunk05247)) (.one 5248 Outputs.chunk05248)) (.fork 5249 (.one 5249 Outputs.chunk05249) (.one 5250
    Outputs.chunk05250))) (.fork 5252 (.fork 5251 (.one 5251 Outputs.chunk05251) (.one 5252 Outputs.chunk05252))
    (.fork 5253 (.one 5253 Outputs.chunk05253) (.one 5254 Outputs.chunk05254)))) (.fork 5258 (.fork 5256 (.fork 5255
    (.one 5255 Outputs.chunk05255) (.one 5256 Outputs.chunk05256)) (.fork 5257 (.one 5257 Outputs.chunk05257)
    (.one 5258 Outputs.chunk05258))) (.fork 5260 (.fork 5259 (.one 5259 Outputs.chunk05259) (.one 5260
    Outputs.chunk05260)) (.fork 5261 (.one 5261 Outputs.chunk05261) (.one 5262 Outputs.chunk05262))))) (.fork 5271
    (.fork 5267 (.fork 5265 (.fork 5264 (.fork 5263 (.one 5263 Outputs.chunk05263) (.one 5264 Outputs.chunk05264))
    (.one 5265 Outputs.chunk05265)) (.fork 5266 (.one 5266 Outputs.chunk05266) (.one 5267 Outputs.chunk05267)))
    (.fork 5269 (.fork 5268 (.one 5268 Outputs.chunk05268) (.one 5269 Outputs.chunk05269)) (.fork 5270 (.one 5270
    Outputs.chunk05270) (.one 5271 Outputs.chunk05271)))) (.fork 5275 (.fork 5273 (.fork 5272 (.one 5272
    Outputs.chunk05272) (.one 5273 Outputs.chunk05273)) (.fork 5274 (.one 5274 Outputs.chunk05274) (.one 5275
    Outputs.chunk05275))) (.fork 5277 (.fork 5276 (.one 5276 Outputs.chunk05276) (.one 5277 Outputs.chunk05277))
    (.fork 5278 (.one 5278 Outputs.chunk05278) (.one 5279 Outputs.chunk05279)))))) (.fork 5296 (.fork 5288
    (.fork 5284 (.fork 5282 (.fork 5281 (.fork 5280 (.one 5280 Outputs.chunk05280) (.one 5281 Outputs.chunk05281))
    (.one 5282 Outputs.chunk05282)) (.fork 5283 (.one 5283 Outputs.chunk05283) (.one 5284 Outputs.chunk05284)))
    (.fork 5286 (.fork 5285 (.one 5285 Outputs.chunk05285) (.one 5286 Outputs.chunk05286)) (.fork 5287 (.one 5287
    Outputs.chunk05287) (.one 5288 Outputs.chunk05288)))) (.fork 5292 (.fork 5290 (.fork 5289 (.one 5289
    Outputs.chunk05289) (.one 5290 Outputs.chunk05290)) (.fork 5291 (.one 5291 Outputs.chunk05291) (.one 5292
    Outputs.chunk05292))) (.fork 5294 (.fork 5293 (.one 5293 Outputs.chunk05293) (.one 5294 Outputs.chunk05294))
    (.fork 5295 (.one 5295 Outputs.chunk05295) (.one 5296 Outputs.chunk05296))))) (.fork 5305 (.fork 5301 (.fork 5299
    (.fork 5298 (.fork 5297 (.one 5297 Outputs.chunk05297) (.one 5298 Outputs.chunk05298)) (.one 5299
    Outputs.chunk05299)) (.fork 5300 (.one 5300 Outputs.chunk05300) (.one 5301 Outputs.chunk05301))) (.fork 5303
    (.fork 5302 (.one 5302 Outputs.chunk05302) (.one 5303 Outputs.chunk05303)) (.fork 5304 (.one 5304
    Outputs.chunk05304) (.one 5305 Outputs.chunk05305)))) (.fork 5309 (.fork 5307 (.fork 5306 (.one 5306
    Outputs.chunk05306) (.one 5307 Outputs.chunk05307)) (.fork 5308 (.one 5308 Outputs.chunk05308) (.one 5309
    Outputs.chunk05309))) (.fork 5311 (.fork 5310 (.one 5310 Outputs.chunk05310) (.one 5311 Outputs.chunk05311))
    (.fork 5312 (.one 5312 Outputs.chunk05312) (.one 5313 Outputs.chunk05313)))))))))
  cstart := ChunkTree.get (.fork 46 (.fork 45 (.fork 44 (.one 44 CopyStarts.chunk00044) (.one 45
    CopyStarts.chunk00045)) (.one 46 CopyStarts.chunk00046)) (.fork 47 (.one 47 CopyStarts.chunk00047) (.one 48
    CopyStarts.chunk00048)))
  copy := ChunkTree.get (.fork 422 (.fork 418 (.fork 416 (.fork 415 (.fork 414 (.one 414 Copies.chunk00414) (.one 415
    Copies.chunk00415)) (.one 416 Copies.chunk00416)) (.fork 417 (.one 417 Copies.chunk00417) (.one 418
    Copies.chunk00418))) (.fork 420 (.fork 419 (.one 419 Copies.chunk00419) (.one 420 Copies.chunk00420)) (.fork 421
    (.one 421 Copies.chunk00421) (.one 422 Copies.chunk00422)))) (.fork 432 (.fork 425 (.fork 424 (.fork 423
    (.one 423 Copies.chunk00423) (.one 424 Copies.chunk00424)) (.one 425 Copies.chunk00425)) (.fork 431 (.one 431
    Copies.chunk00431) (.one 432 Copies.chunk00432))) (.fork 434 (.fork 433 (.one 433 Copies.chunk00433) (.one 434
    Copies.chunk00434)) (.fork 435 (.one 435 Copies.chunk00435) (.one 436 Copies.chunk00436)))))
  label := ChunkTree.get (.one 8 Labels.chunk00008)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 98304 to 98311. -/
theorem rows000 : run test 98304 8 = true := by decide +kernel
/-- Rows 98312 to 98319. -/
theorem rows001 : run test 98312 8 = true := by decide +kernel
/-- Rows 98320 to 98327. -/
theorem rows002 : run test 98320 8 = true := by decide +kernel
/-- Rows 98328 to 98335. -/
theorem rows003 : run test 98328 8 = true := by decide +kernel
/-- Rows 98336 to 98343. -/
theorem rows004 : run test 98336 8 = true := by decide +kernel
/-- Rows 98344 to 98351. -/
theorem rows005 : run test 98344 8 = true := by decide +kernel
/-- Rows 98352 to 98359. -/
theorem rows006 : run test 98352 8 = true := by decide +kernel
/-- Rows 98360 to 98367. -/
theorem rows007 : run test 98360 8 = true := by decide +kernel
/-- Rows 98368 to 98375. -/
theorem rows008 : run test 98368 8 = true := by decide +kernel
/-- Rows 98376 to 98383. -/
theorem rows009 : run test 98376 8 = true := by decide +kernel
/-- Rows 98384 to 98391. -/
theorem rows010 : run test 98384 8 = true := by decide +kernel
/-- Rows 98392 to 98399. -/
theorem rows011 : run test 98392 8 = true := by decide +kernel
/-- Rows 98400 to 98407. -/
theorem rows012 : run test 98400 8 = true := by decide +kernel
/-- Rows 98408 to 98415. -/
theorem rows013 : run test 98408 8 = true := by decide +kernel
/-- Rows 98416 to 98423. -/
theorem rows014 : run test 98416 8 = true := by decide +kernel
/-- Rows 98424 to 98431. -/
theorem rows015 : run test 98424 8 = true := by decide +kernel
/-- Rows 98432 to 98439. -/
theorem rows016 : run test 98432 8 = true := by decide +kernel
/-- Rows 98440 to 98447. -/
theorem rows017 : run test 98440 8 = true := by decide +kernel
/-- Rows 98448 to 98455. -/
theorem rows018 : run test 98448 8 = true := by decide +kernel
/-- Rows 98456 to 98463. -/
theorem rows019 : run test 98456 8 = true := by decide +kernel
/-- Rows 98464 to 98471. -/
theorem rows020 : run test 98464 8 = true := by decide +kernel
/-- Rows 98472 to 98479. -/
theorem rows021 : run test 98472 8 = true := by decide +kernel
/-- Rows 98480 to 98487. -/
theorem rows022 : run test 98480 8 = true := by decide +kernel
/-- Rows 98488 to 98495. -/
theorem rows023 : run test 98488 8 = true := by decide +kernel
/-- Rows 98496 to 98503. -/
theorem rows024 : run test 98496 8 = true := by decide +kernel
/-- Rows 98504 to 98511. -/
theorem rows025 : run test 98504 8 = true := by decide +kernel
/-- Rows 98512 to 98519. -/
theorem rows026 : run test 98512 8 = true := by decide +kernel
/-- Rows 98520 to 98527. -/
theorem rows027 : run test 98520 8 = true := by decide +kernel
/-- Rows 98528 to 98535. -/
theorem rows028 : run test 98528 8 = true := by decide +kernel
/-- Rows 98536 to 98543. -/
theorem rows029 : run test 98536 8 = true := by decide +kernel
/-- Rows 98544 to 98551. -/
theorem rows030 : run test 98544 8 = true := by decide +kernel
/-- Rows 98552 to 98559. -/
theorem rows031 : run test 98552 8 = true := by decide +kernel
/-- Rows 98560 to 98567. -/
theorem rows032 : run test 98560 8 = true := by decide +kernel
/-- Rows 98568 to 98575. -/
theorem rows033 : run test 98568 8 = true := by decide +kernel
/-- Rows 98576 to 98583. -/
theorem rows034 : run test 98576 8 = true := by decide +kernel
/-- Rows 98584 to 98591. -/
theorem rows035 : run test 98584 8 = true := by decide +kernel
/-- Rows 98592 to 98599. -/
theorem rows036 : run test 98592 8 = true := by decide +kernel
/-- Rows 98600 to 98607. -/
theorem rows037 : run test 98600 8 = true := by decide +kernel
/-- Rows 98608 to 98615. -/
theorem rows038 : run test 98608 8 = true := by decide +kernel
/-- Rows 98616 to 98623. -/
theorem rows039 : run test 98616 8 = true := by decide +kernel
/-- Rows 98624 to 98631. -/
theorem rows040 : run test 98624 8 = true := by decide +kernel
/-- Rows 98632 to 98639. -/
theorem rows041 : run test 98632 8 = true := by decide +kernel
/-- Rows 98640 to 98647. -/
theorem rows042 : run test 98640 8 = true := by decide +kernel
/-- Rows 98648 to 98655. -/
theorem rows043 : run test 98648 8 = true := by decide +kernel
/-- Rows 98656 to 98663. -/
theorem rows044 : run test 98656 8 = true := by decide +kernel
/-- Rows 98664 to 98671. -/
theorem rows045 : run test 98664 8 = true := by decide +kernel
/-- Rows 98672 to 98679. -/
theorem rows046 : run test 98672 8 = true := by decide +kernel
/-- Rows 98680 to 98687. -/
theorem rows047 : run test 98680 8 = true := by decide +kernel
/-- Rows 98688 to 98695. -/
theorem rows048 : run test 98688 8 = true := by decide +kernel
/-- Rows 98696 to 98703. -/
theorem rows049 : run test 98696 8 = true := by decide +kernel
/-- Rows 98704 to 98711. -/
theorem rows050 : run test 98704 8 = true := by decide +kernel
/-- Rows 98712 to 98719. -/
theorem rows051 : run test 98712 8 = true := by decide +kernel
/-- Rows 98720 to 98727. -/
theorem rows052 : run test 98720 8 = true := by decide +kernel
/-- Rows 98728 to 98735. -/
theorem rows053 : run test 98728 8 = true := by decide +kernel
/-- Rows 98736 to 98743. -/
theorem rows054 : run test 98736 8 = true := by decide +kernel
/-- Rows 98744 to 98751. -/
theorem rows055 : run test 98744 8 = true := by decide +kernel
/-- Rows 98752 to 98759. -/
theorem rows056 : run test 98752 8 = true := by decide +kernel
/-- Rows 98760 to 98767. -/
theorem rows057 : run test 98760 8 = true := by decide +kernel
/-- Rows 98768 to 98775. -/
theorem rows058 : run test 98768 8 = true := by decide +kernel
/-- Rows 98776 to 98783. -/
theorem rows059 : run test 98776 8 = true := by decide +kernel
/-- Rows 98784 to 98791. -/
theorem rows060 : run test 98784 8 = true := by decide +kernel
/-- Rows 98792 to 98799. -/
theorem rows061 : run test 98792 8 = true := by decide +kernel
/-- Rows 98800 to 98807. -/
theorem rows062 : run test 98800 8 = true := by decide +kernel
/-- Rows 98808 to 98815. -/
theorem rows063 : run test 98808 8 = true := by decide +kernel
/-- Rows 98816 to 98823. -/
theorem rows064 : run test 98816 8 = true := by decide +kernel
/-- Rows 98824 to 98831. -/
theorem rows065 : run test 98824 8 = true := by decide +kernel
/-- Rows 98832 to 98839. -/
theorem rows066 : run test 98832 8 = true := by decide +kernel
/-- Rows 98840 to 98847. -/
theorem rows067 : run test 98840 8 = true := by decide +kernel
/-- Rows 98848 to 98855. -/
theorem rows068 : run test 98848 8 = true := by decide +kernel
/-- Rows 98856 to 98863. -/
theorem rows069 : run test 98856 8 = true := by decide +kernel
/-- Rows 98864 to 98871. -/
theorem rows070 : run test 98864 8 = true := by decide +kernel
/-- Rows 98872 to 98879. -/
theorem rows071 : run test 98872 8 = true := by decide +kernel
/-- Rows 98880 to 98887. -/
theorem rows072 : run test 98880 8 = true := by decide +kernel
/-- Rows 98888 to 98895. -/
theorem rows073 : run test 98888 8 = true := by decide +kernel
/-- Rows 98896 to 98903. -/
theorem rows074 : run test 98896 8 = true := by decide +kernel
/-- Rows 98904 to 98911. -/
theorem rows075 : run test 98904 8 = true := by decide +kernel
/-- Rows 98912 to 98919. -/
theorem rows076 : run test 98912 8 = true := by decide +kernel
/-- Rows 98920 to 98927. -/
theorem rows077 : run test 98920 8 = true := by decide +kernel
/-- Rows 98928 to 98935. -/
theorem rows078 : run test 98928 8 = true := by decide +kernel
/-- Rows 98936 to 98943. -/
theorem rows079 : run test 98936 8 = true := by decide +kernel
/-- Rows 98944 to 98951. -/
theorem rows080 : run test 98944 8 = true := by decide +kernel
/-- Rows 98952 to 98959. -/
theorem rows081 : run test 98952 8 = true := by decide +kernel
/-- Rows 98960 to 98967. -/
theorem rows082 : run test 98960 8 = true := by decide +kernel
/-- Rows 98968 to 98975. -/
theorem rows083 : run test 98968 8 = true := by decide +kernel
/-- Rows 98976 to 98983. -/
theorem rows084 : run test 98976 8 = true := by decide +kernel
/-- Rows 98984 to 98991. -/
theorem rows085 : run test 98984 8 = true := by decide +kernel
/-- Rows 98992 to 98999. -/
theorem rows086 : run test 98992 8 = true := by decide +kernel
/-- Rows 99000 to 99007. -/
theorem rows087 : run test 99000 8 = true := by decide +kernel
/-- Rows 99008 to 99015. -/
theorem rows088 : run test 99008 8 = true := by decide +kernel
/-- Rows 99016 to 99023. -/
theorem rows089 : run test 99016 8 = true := by decide +kernel
/-- Rows 99024 to 99031. -/
theorem rows090 : run test 99024 8 = true := by decide +kernel
/-- Rows 99032 to 99039. -/
theorem rows091 : run test 99032 8 = true := by decide +kernel
/-- Rows 99040 to 99047. -/
theorem rows092 : run test 99040 8 = true := by decide +kernel
/-- Rows 99048 to 99055. -/
theorem rows093 : run test 99048 8 = true := by decide +kernel
/-- Rows 99056 to 99063. -/
theorem rows094 : run test 99056 8 = true := by decide +kernel
/-- Rows 99064 to 99071. -/
theorem rows095 : run test 99064 8 = true := by decide +kernel
/-- Rows 99072 to 99079. -/
theorem rows096 : run test 99072 8 = true := by decide +kernel
/-- Rows 99080 to 99087. -/
theorem rows097 : run test 99080 8 = true := by decide +kernel
/-- Rows 99088 to 99095. -/
theorem rows098 : run test 99088 8 = true := by decide +kernel
/-- Rows 99096 to 99103. -/
theorem rows099 : run test 99096 8 = true := by decide +kernel
/-- Rows 99104 to 99111. -/
theorem rows100 : run test 99104 8 = true := by decide +kernel
/-- Rows 99112 to 99119. -/
theorem rows101 : run test 99112 8 = true := by decide +kernel
/-- Rows 99120 to 99127. -/
theorem rows102 : run test 99120 8 = true := by decide +kernel
/-- Rows 99128 to 99135. -/
theorem rows103 : run test 99128 8 = true := by decide +kernel
/-- Rows 99136 to 99143. -/
theorem rows104 : run test 99136 8 = true := by decide +kernel
/-- Rows 99144 to 99151. -/
theorem rows105 : run test 99144 8 = true := by decide +kernel
/-- Rows 99152 to 99159. -/
theorem rows106 : run test 99152 8 = true := by decide +kernel
/-- Rows 99160 to 99167. -/
theorem rows107 : run test 99160 8 = true := by decide +kernel
/-- Rows 99168 to 99175. -/
theorem rows108 : run test 99168 8 = true := by decide +kernel
/-- Rows 99176 to 99183. -/
theorem rows109 : run test 99176 8 = true := by decide +kernel
/-- Rows 99184 to 99191. -/
theorem rows110 : run test 99184 8 = true := by decide +kernel
/-- Rows 99192 to 99199. -/
theorem rows111 : run test 99192 8 = true := by decide +kernel
/-- Rows 99200 to 99207. -/
theorem rows112 : run test 99200 8 = true := by decide +kernel
/-- Rows 99208 to 99215. -/
theorem rows113 : run test 99208 8 = true := by decide +kernel
/-- Rows 99216 to 99223. -/
theorem rows114 : run test 99216 8 = true := by decide +kernel
/-- Rows 99224 to 99231. -/
theorem rows115 : run test 99224 8 = true := by decide +kernel
/-- Rows 99232 to 99239. -/
theorem rows116 : run test 99232 8 = true := by decide +kernel
/-- Rows 99240 to 99247. -/
theorem rows117 : run test 99240 8 = true := by decide +kernel
/-- Rows 99248 to 99255. -/
theorem rows118 : run test 99248 8 = true := by decide +kernel
/-- Rows 99256 to 99263. -/
theorem rows119 : run test 99256 8 = true := by decide +kernel
/-- Rows 99264 to 99271. -/
theorem rows120 : run test 99264 8 = true := by decide +kernel
/-- Rows 99272 to 99279. -/
theorem rows121 : run test 99272 8 = true := by decide +kernel
/-- Rows 99280 to 99287. -/
theorem rows122 : run test 99280 8 = true := by decide +kernel
/-- Rows 99288 to 99295. -/
theorem rows123 : run test 99288 8 = true := by decide +kernel
/-- Rows 99296 to 99303. -/
theorem rows124 : run test 99296 8 = true := by decide +kernel
/-- Rows 99304 to 99311. -/
theorem rows125 : run test 99304 8 = true := by decide +kernel
/-- Rows 99312 to 99319. -/
theorem rows126 : run test 99312 8 = true := by decide +kernel
/-- Rows 99320 to 99327. -/
theorem rows127 : run test 99320 8 = true := by decide +kernel

/-- Rows 98304 to 98431 pass. -/
theorem upto0016 : Upto test 98304 128 :=
  Upto.nil (p := test) (a := 98304) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 98304 to 98559 pass. -/
theorem upto0032 : Upto test 98304 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 98304 to 98687 pass. -/
theorem upto0048 : Upto test 98304 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 98304 to 98815 pass. -/
theorem upto0064 : Upto test 98304 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 98304 to 98943 pass. -/
theorem upto0080 : Upto test 98304 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 98304 to 99071 pass. -/
theorem upto0096 : Upto test 98304 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 98304 to 99199 pass. -/
theorem upto0112 : Upto test 98304 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 98304 to 99327 pass. -/
theorem rows : Upto test 98304 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part096
