import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part052
import Growth1324.Upper.Data.Rows.Outputs.Part053
import Growth1324.Upper.Data.Rows.Outputs.Part054
import Growth1324.Upper.Data.Rows.Outputs.Part062
import Growth1324.Upper.Data.Rows.Outputs.Part063
import Growth1324.Upper.Data.Rows.Outputs.Part064

/-! Rows 93184 to 94207 of the row test, window 91 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part091` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part091
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[334,335,336,337,338,362,363,364,365,366,367],[91],[41,42,45,46],
    [4106,4107,4108,4109,4110,4111,4112,4113,4114,4115,4116,4117,4118,4119,4120,4121,4122,4123,4124,4125,4126,4127,
    4128,4129,4130,4142,4143,4144,4145,4146,4147,4148,4149,4150,4152,4153,4154,4155,4156,4157,4158,4159,4160,4161,
    4162,4163,4164,4165,4166,4167,4168,4169,4170,4171,4172,4173,4174,4175,4176,4177,4178,4179,4180,4181,4182,4183,
    4184,4185,4186,4187,4188,4189,4190,4191,4192,4193,4194,4195,4196,4197,4198,4199,4200,4201,4202,4203,4204,4205,
    4206,4207,4208,4209,4211,4212,4213,4214,4215,4216,4217,4218,4219,4220,4221,4222,4223,4224,4225,4226,4227,4228,
    4229,4230,4231,4232,4233,4234,4235,4893,4896,4897,4898,4899,4900,4902,4906,4907,4908,4909,4911,4912,4913,4914,
    4915,4916,4917,4918,4919,4920,4921,4922,4923,4924,4925,4926,4927,4928,4929,4930,4931,4932,4933,4934,4935,4936,
    4937,4938,4939,4940,4941,4942,4943,4944,4945,4946,4947,4948,4949,4950,4951,4952,4953,4954,4955,4956,4957,4958,
    4959,4960,4961,4962,4963,4964,4965,4966,4967,4968,4969,4970,4971,4972,4973,4974,4975,4976,4977,4978,4979,4980,
    4981,4982,4983,4984,4985,4986,4987,4988,4989,4990,4991,4992,4993,4994,4995,4996,4997,4998,4999,5000,5001,5002,
    5003,5004,5005,5006,5007,5008,5009,5010,5011,5012,5013,5014,5015,5016,5017,5018,5019,5020,5021,5022,5023,5024,
    5025,5026,5027,5028,5029,5030,5031,5032,5033,5034,5035,5036,5037,5038,5039,5040,5041,5042,5043,5044,5045,5046,
    5047,5048,5049,5050,5051,5052,5053,5054,5055,5056,5057,5058,5059,5060],[41,42,45,46],[401,402,403,404,405,406,407,
    426,427,428,429],[7],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 362 (.fork 336 (.fork 335 (.fork 334 (.one 334 Edges.chunk00334) (.one 335
    Edges.chunk00335)) (.one 336 Edges.chunk00336)) (.fork 338 (.fork 337 (.one 337 Edges.chunk00337) (.one 338
    Edges.chunk00338)) (.one 362 Edges.chunk00362))) (.fork 365 (.fork 364 (.fork 363 (.one 363 Edges.chunk00363)
    (.one 364 Edges.chunk00364)) (.one 365 Edges.chunk00365)) (.fork 366 (.one 366 Edges.chunk00366) (.one 367
    Edges.chunk00367))))
  gauge := ChunkTree.get (.one 91 Gauges.chunk00091)
  start := ChunkTree.get (.fork 42 (.fork 41 (.one 41 OutputStarts.chunk00041) (.one 42 OutputStarts.chunk00042))
    (.fork 45 (.one 45 OutputStarts.chunk00045) (.one 46 OutputStarts.chunk00046)))
  out := ChunkTree.get (.fork 4921 (.fork 4187 (.fork 4152 (.fork 4123 (.fork 4114 (.fork 4110 (.fork 4108
    (.fork 4107 (.fork 4106 (.one 4106 Outputs.chunk04106) (.one 4107 Outputs.chunk04107)) (.one 4108
    Outputs.chunk04108)) (.fork 4109 (.one 4109 Outputs.chunk04109) (.one 4110 Outputs.chunk04110))) (.fork 4112
    (.fork 4111 (.one 4111 Outputs.chunk04111) (.one 4112 Outputs.chunk04112)) (.fork 4113 (.one 4113
    Outputs.chunk04113) (.one 4114 Outputs.chunk04114)))) (.fork 4119 (.fork 4117 (.fork 4116 (.fork 4115 (.one 4115
    Outputs.chunk04115) (.one 4116 Outputs.chunk04116)) (.one 4117 Outputs.chunk04117)) (.fork 4118 (.one 4118
    Outputs.chunk04118) (.one 4119 Outputs.chunk04119))) (.fork 4121 (.fork 4120 (.one 4120 Outputs.chunk04120)
    (.one 4121 Outputs.chunk04121)) (.fork 4122 (.one 4122 Outputs.chunk04122) (.one 4123 Outputs.chunk04123)))))
    (.fork 4143 (.fork 4128 (.fork 4126 (.fork 4125 (.fork 4124 (.one 4124 Outputs.chunk04124) (.one 4125
    Outputs.chunk04125)) (.one 4126 Outputs.chunk04126)) (.fork 4127 (.one 4127 Outputs.chunk04127) (.one 4128
    Outputs.chunk04128))) (.fork 4130 (.fork 4129 (.one 4129 Outputs.chunk04129) (.one 4130 Outputs.chunk04130))
    (.fork 4142 (.one 4142 Outputs.chunk04142) (.one 4143 Outputs.chunk04143)))) (.fork 4147 (.fork 4145 (.fork 4144
    (.one 4144 Outputs.chunk04144) (.one 4145 Outputs.chunk04145)) (.fork 4146 (.one 4146 Outputs.chunk04146)
    (.one 4147 Outputs.chunk04147))) (.fork 4149 (.fork 4148 (.one 4148 Outputs.chunk04148) (.one 4149
    Outputs.chunk04149)) (.fork 4150 (.one 4150 Outputs.chunk04150) (.one 4152 Outputs.chunk04152)))))) (.fork 4170
    (.fork 4161 (.fork 4157 (.fork 4155 (.fork 4154 (.fork 4153 (.one 4153 Outputs.chunk04153) (.one 4154
    Outputs.chunk04154)) (.one 4155 Outputs.chunk04155)) (.fork 4156 (.one 4156 Outputs.chunk04156) (.one 4157
    Outputs.chunk04157))) (.fork 4159 (.fork 4158 (.one 4158 Outputs.chunk04158) (.one 4159 Outputs.chunk04159))
    (.fork 4160 (.one 4160 Outputs.chunk04160) (.one 4161 Outputs.chunk04161)))) (.fork 4166 (.fork 4164 (.fork 4163
    (.fork 4162 (.one 4162 Outputs.chunk04162) (.one 4163 Outputs.chunk04163)) (.one 4164 Outputs.chunk04164))
    (.fork 4165 (.one 4165 Outputs.chunk04165) (.one 4166 Outputs.chunk04166))) (.fork 4168 (.fork 4167 (.one 4167
    Outputs.chunk04167) (.one 4168 Outputs.chunk04168)) (.fork 4169 (.one 4169 Outputs.chunk04169) (.one 4170
    Outputs.chunk04170))))) (.fork 4179 (.fork 4175 (.fork 4173 (.fork 4172 (.fork 4171 (.one 4171
    Outputs.chunk04171) (.one 4172 Outputs.chunk04172)) (.one 4173 Outputs.chunk04173)) (.fork 4174 (.one 4174
    Outputs.chunk04174) (.one 4175 Outputs.chunk04175))) (.fork 4177 (.fork 4176 (.one 4176 Outputs.chunk04176)
    (.one 4177 Outputs.chunk04177)) (.fork 4178 (.one 4178 Outputs.chunk04178) (.one 4179 Outputs.chunk04179))))
    (.fork 4183 (.fork 4181 (.fork 4180 (.one 4180 Outputs.chunk04180) (.one 4181 Outputs.chunk04181)) (.fork 4182
    (.one 4182 Outputs.chunk04182) (.one 4183 Outputs.chunk04183))) (.fork 4185 (.fork 4184 (.one 4184
    Outputs.chunk04184) (.one 4185 Outputs.chunk04185)) (.fork 4186 (.one 4186 Outputs.chunk04186) (.one 4187
    Outputs.chunk04187))))))) (.fork 4223 (.fork 4205 (.fork 4196 (.fork 4192 (.fork 4190 (.fork 4189 (.fork 4188
    (.one 4188 Outputs.chunk04188) (.one 4189 Outputs.chunk04189)) (.one 4190 Outputs.chunk04190)) (.fork 4191
    (.one 4191 Outputs.chunk04191) (.one 4192 Outputs.chunk04192))) (.fork 4194 (.fork 4193 (.one 4193
    Outputs.chunk04193) (.one 4194 Outputs.chunk04194)) (.fork 4195 (.one 4195 Outputs.chunk04195) (.one 4196
    Outputs.chunk04196)))) (.fork 4201 (.fork 4199 (.fork 4198 (.fork 4197 (.one 4197 Outputs.chunk04197) (.one 4198
    Outputs.chunk04198)) (.one 4199 Outputs.chunk04199)) (.fork 4200 (.one 4200 Outputs.chunk04200) (.one 4201
    Outputs.chunk04201))) (.fork 4203 (.fork 4202 (.one 4202 Outputs.chunk04202) (.one 4203 Outputs.chunk04203))
    (.fork 4204 (.one 4204 Outputs.chunk04204) (.one 4205 Outputs.chunk04205))))) (.fork 4215 (.fork 4211 (.fork 4208
    (.fork 4207 (.fork 4206 (.one 4206 Outputs.chunk04206) (.one 4207 Outputs.chunk04207)) (.one 4208
    Outputs.chunk04208)) (.fork 4209 (.one 4209 Outputs.chunk04209) (.one 4211 Outputs.chunk04211))) (.fork 4213
    (.fork 4212 (.one 4212 Outputs.chunk04212) (.one 4213 Outputs.chunk04213)) (.fork 4214 (.one 4214
    Outputs.chunk04214) (.one 4215 Outputs.chunk04215)))) (.fork 4219 (.fork 4217 (.fork 4216 (.one 4216
    Outputs.chunk04216) (.one 4217 Outputs.chunk04217)) (.fork 4218 (.one 4218 Outputs.chunk04218) (.one 4219
    Outputs.chunk04219))) (.fork 4221 (.fork 4220 (.one 4220 Outputs.chunk04220) (.one 4221 Outputs.chunk04221))
    (.fork 4222 (.one 4222 Outputs.chunk04222) (.one 4223 Outputs.chunk04223)))))) (.fork 4899 (.fork 4232
    (.fork 4228 (.fork 4226 (.fork 4225 (.fork 4224 (.one 4224 Outputs.chunk04224) (.one 4225 Outputs.chunk04225))
    (.one 4226 Outputs.chunk04226)) (.fork 4227 (.one 4227 Outputs.chunk04227) (.one 4228 Outputs.chunk04228)))
    (.fork 4230 (.fork 4229 (.one 4229 Outputs.chunk04229) (.one 4230 Outputs.chunk04230)) (.fork 4231 (.one 4231
    Outputs.chunk04231) (.one 4232 Outputs.chunk04232)))) (.fork 4893 (.fork 4234 (.fork 4233 (.one 4233
    Outputs.chunk04233) (.one 4234 Outputs.chunk04234)) (.fork 4235 (.one 4235 Outputs.chunk04235) (.one 4893
    Outputs.chunk04893))) (.fork 4897 (.fork 4896 (.one 4896 Outputs.chunk04896) (.one 4897 Outputs.chunk04897))
    (.fork 4898 (.one 4898 Outputs.chunk04898) (.one 4899 Outputs.chunk04899))))) (.fork 4913 (.fork 4908 (.fork 4906
    (.fork 4902 (.fork 4900 (.one 4900 Outputs.chunk04900) (.one 4902 Outputs.chunk04902)) (.one 4906
    Outputs.chunk04906)) (.fork 4907 (.one 4907 Outputs.chunk04907) (.one 4908 Outputs.chunk04908))) (.fork 4911
    (.fork 4909 (.one 4909 Outputs.chunk04909) (.one 4911 Outputs.chunk04911)) (.fork 4912 (.one 4912
    Outputs.chunk04912) (.one 4913 Outputs.chunk04913)))) (.fork 4917 (.fork 4915 (.fork 4914 (.one 4914
    Outputs.chunk04914) (.one 4915 Outputs.chunk04915)) (.fork 4916 (.one 4916 Outputs.chunk04916) (.one 4917
    Outputs.chunk04917))) (.fork 4919 (.fork 4918 (.one 4918 Outputs.chunk04918) (.one 4919 Outputs.chunk04919))
    (.fork 4920 (.one 4920 Outputs.chunk04920) (.one 4921 Outputs.chunk04921)))))))) (.fork 4991 (.fork 4956
    (.fork 4939 (.fork 4930 (.fork 4926 (.fork 4924 (.fork 4923 (.fork 4922 (.one 4922 Outputs.chunk04922) (.one 4923
    Outputs.chunk04923)) (.one 4924 Outputs.chunk04924)) (.fork 4925 (.one 4925 Outputs.chunk04925) (.one 4926
    Outputs.chunk04926))) (.fork 4928 (.fork 4927 (.one 4927 Outputs.chunk04927) (.one 4928 Outputs.chunk04928))
    (.fork 4929 (.one 4929 Outputs.chunk04929) (.one 4930 Outputs.chunk04930)))) (.fork 4935 (.fork 4933 (.fork 4932
    (.fork 4931 (.one 4931 Outputs.chunk04931) (.one 4932 Outputs.chunk04932)) (.one 4933 Outputs.chunk04933))
    (.fork 4934 (.one 4934 Outputs.chunk04934) (.one 4935 Outputs.chunk04935))) (.fork 4937 (.fork 4936 (.one 4936
    Outputs.chunk04936) (.one 4937 Outputs.chunk04937)) (.fork 4938 (.one 4938 Outputs.chunk04938) (.one 4939
    Outputs.chunk04939))))) (.fork 4948 (.fork 4944 (.fork 4942 (.fork 4941 (.fork 4940 (.one 4940
    Outputs.chunk04940) (.one 4941 Outputs.chunk04941)) (.one 4942 Outputs.chunk04942)) (.fork 4943 (.one 4943
    Outputs.chunk04943) (.one 4944 Outputs.chunk04944))) (.fork 4946 (.fork 4945 (.one 4945 Outputs.chunk04945)
    (.one 4946 Outputs.chunk04946)) (.fork 4947 (.one 4947 Outputs.chunk04947) (.one 4948 Outputs.chunk04948))))
    (.fork 4952 (.fork 4950 (.fork 4949 (.one 4949 Outputs.chunk04949) (.one 4950 Outputs.chunk04950)) (.fork 4951
    (.one 4951 Outputs.chunk04951) (.one 4952 Outputs.chunk04952))) (.fork 4954 (.fork 4953 (.one 4953
    Outputs.chunk04953) (.one 4954 Outputs.chunk04954)) (.fork 4955 (.one 4955 Outputs.chunk04955) (.one 4956
    Outputs.chunk04956)))))) (.fork 4974 (.fork 4965 (.fork 4961 (.fork 4959 (.fork 4958 (.fork 4957 (.one 4957
    Outputs.chunk04957) (.one 4958 Outputs.chunk04958)) (.one 4959 Outputs.chunk04959)) (.fork 4960 (.one 4960
    Outputs.chunk04960) (.one 4961 Outputs.chunk04961))) (.fork 4963 (.fork 4962 (.one 4962 Outputs.chunk04962)
    (.one 4963 Outputs.chunk04963)) (.fork 4964 (.one 4964 Outputs.chunk04964) (.one 4965 Outputs.chunk04965))))
    (.fork 4970 (.fork 4968 (.fork 4967 (.fork 4966 (.one 4966 Outputs.chunk04966) (.one 4967 Outputs.chunk04967))
    (.one 4968 Outputs.chunk04968)) (.fork 4969 (.one 4969 Outputs.chunk04969) (.one 4970 Outputs.chunk04970)))
    (.fork 4972 (.fork 4971 (.one 4971 Outputs.chunk04971) (.one 4972 Outputs.chunk04972)) (.fork 4973 (.one 4973
    Outputs.chunk04973) (.one 4974 Outputs.chunk04974))))) (.fork 4983 (.fork 4979 (.fork 4977 (.fork 4976
    (.fork 4975 (.one 4975 Outputs.chunk04975) (.one 4976 Outputs.chunk04976)) (.one 4977 Outputs.chunk04977))
    (.fork 4978 (.one 4978 Outputs.chunk04978) (.one 4979 Outputs.chunk04979))) (.fork 4981 (.fork 4980 (.one 4980
    Outputs.chunk04980) (.one 4981 Outputs.chunk04981)) (.fork 4982 (.one 4982 Outputs.chunk04982) (.one 4983
    Outputs.chunk04983)))) (.fork 4987 (.fork 4985 (.fork 4984 (.one 4984 Outputs.chunk04984) (.one 4985
    Outputs.chunk04985)) (.fork 4986 (.one 4986 Outputs.chunk04986) (.one 4987 Outputs.chunk04987))) (.fork 4989
    (.fork 4988 (.one 4988 Outputs.chunk04988) (.one 4989 Outputs.chunk04989)) (.fork 4990 (.one 4990
    Outputs.chunk04990) (.one 4991 Outputs.chunk04991))))))) (.fork 5026 (.fork 5009 (.fork 5000 (.fork 4996
    (.fork 4994 (.fork 4993 (.fork 4992 (.one 4992 Outputs.chunk04992) (.one 4993 Outputs.chunk04993)) (.one 4994
    Outputs.chunk04994)) (.fork 4995 (.one 4995 Outputs.chunk04995) (.one 4996 Outputs.chunk04996))) (.fork 4998
    (.fork 4997 (.one 4997 Outputs.chunk04997) (.one 4998 Outputs.chunk04998)) (.fork 4999 (.one 4999
    Outputs.chunk04999) (.one 5000 Outputs.chunk05000)))) (.fork 5005 (.fork 5003 (.fork 5002 (.fork 5001 (.one 5001
    Outputs.chunk05001) (.one 5002 Outputs.chunk05002)) (.one 5003 Outputs.chunk05003)) (.fork 5004 (.one 5004
    Outputs.chunk05004) (.one 5005 Outputs.chunk05005))) (.fork 5007 (.fork 5006 (.one 5006 Outputs.chunk05006)
    (.one 5007 Outputs.chunk05007)) (.fork 5008 (.one 5008 Outputs.chunk05008) (.one 5009 Outputs.chunk05009)))))
    (.fork 5018 (.fork 5014 (.fork 5012 (.fork 5011 (.fork 5010 (.one 5010 Outputs.chunk05010) (.one 5011
    Outputs.chunk05011)) (.one 5012 Outputs.chunk05012)) (.fork 5013 (.one 5013 Outputs.chunk05013) (.one 5014
    Outputs.chunk05014))) (.fork 5016 (.fork 5015 (.one 5015 Outputs.chunk05015) (.one 5016 Outputs.chunk05016))
    (.fork 5017 (.one 5017 Outputs.chunk05017) (.one 5018 Outputs.chunk05018)))) (.fork 5022 (.fork 5020 (.fork 5019
    (.one 5019 Outputs.chunk05019) (.one 5020 Outputs.chunk05020)) (.fork 5021 (.one 5021 Outputs.chunk05021)
    (.one 5022 Outputs.chunk05022))) (.fork 5024 (.fork 5023 (.one 5023 Outputs.chunk05023) (.one 5024
    Outputs.chunk05024)) (.fork 5025 (.one 5025 Outputs.chunk05025) (.one 5026 Outputs.chunk05026)))))) (.fork 5043
    (.fork 5035 (.fork 5031 (.fork 5029 (.fork 5028 (.fork 5027 (.one 5027 Outputs.chunk05027) (.one 5028
    Outputs.chunk05028)) (.one 5029 Outputs.chunk05029)) (.fork 5030 (.one 5030 Outputs.chunk05030) (.one 5031
    Outputs.chunk05031))) (.fork 5033 (.fork 5032 (.one 5032 Outputs.chunk05032) (.one 5033 Outputs.chunk05033))
    (.fork 5034 (.one 5034 Outputs.chunk05034) (.one 5035 Outputs.chunk05035)))) (.fork 5039 (.fork 5037 (.fork 5036
    (.one 5036 Outputs.chunk05036) (.one 5037 Outputs.chunk05037)) (.fork 5038 (.one 5038 Outputs.chunk05038)
    (.one 5039 Outputs.chunk05039))) (.fork 5041 (.fork 5040 (.one 5040 Outputs.chunk05040) (.one 5041
    Outputs.chunk05041)) (.fork 5042 (.one 5042 Outputs.chunk05042) (.one 5043 Outputs.chunk05043))))) (.fork 5052
    (.fork 5048 (.fork 5046 (.fork 5045 (.fork 5044 (.one 5044 Outputs.chunk05044) (.one 5045 Outputs.chunk05045))
    (.one 5046 Outputs.chunk05046)) (.fork 5047 (.one 5047 Outputs.chunk05047) (.one 5048 Outputs.chunk05048)))
    (.fork 5050 (.fork 5049 (.one 5049 Outputs.chunk05049) (.one 5050 Outputs.chunk05050)) (.fork 5051 (.one 5051
    Outputs.chunk05051) (.one 5052 Outputs.chunk05052)))) (.fork 5056 (.fork 5054 (.fork 5053 (.one 5053
    Outputs.chunk05053) (.one 5054 Outputs.chunk05054)) (.fork 5055 (.one 5055 Outputs.chunk05055) (.one 5056
    Outputs.chunk05056))) (.fork 5058 (.fork 5057 (.one 5057 Outputs.chunk05057) (.one 5058 Outputs.chunk05058))
    (.fork 5059 (.one 5059 Outputs.chunk05059) (.one 5060 Outputs.chunk05060)))))))))
  cstart := ChunkTree.get (.fork 42 (.fork 41 (.one 41 CopyStarts.chunk00041) (.one 42 CopyStarts.chunk00042))
    (.fork 45 (.one 45 CopyStarts.chunk00045) (.one 46 CopyStarts.chunk00046)))
  copy := ChunkTree.get (.fork 406 (.fork 403 (.fork 402 (.fork 401 (.one 401 Copies.chunk00401) (.one 402
    Copies.chunk00402)) (.one 403 Copies.chunk00403)) (.fork 405 (.fork 404 (.one 404 Copies.chunk00404) (.one 405
    Copies.chunk00405)) (.one 406 Copies.chunk00406))) (.fork 427 (.fork 426 (.fork 407 (.one 407 Copies.chunk00407)
    (.one 426 Copies.chunk00426)) (.one 427 Copies.chunk00427)) (.fork 428 (.one 428 Copies.chunk00428) (.one 429
    Copies.chunk00429))))
  label := ChunkTree.get (.one 7 Labels.chunk00007)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 93184 to 93191. -/
theorem rows000 : run test 93184 8 = true := by decide +kernel
/-- Rows 93192 to 93199. -/
theorem rows001 : run test 93192 8 = true := by decide +kernel
/-- Rows 93200 to 93207. -/
theorem rows002 : run test 93200 8 = true := by decide +kernel
/-- Rows 93208 to 93215. -/
theorem rows003 : run test 93208 8 = true := by decide +kernel
/-- Rows 93216 to 93223. -/
theorem rows004 : run test 93216 8 = true := by decide +kernel
/-- Rows 93224 to 93231. -/
theorem rows005 : run test 93224 8 = true := by decide +kernel
/-- Rows 93232 to 93239. -/
theorem rows006 : run test 93232 8 = true := by decide +kernel
/-- Rows 93240 to 93247. -/
theorem rows007 : run test 93240 8 = true := by decide +kernel
/-- Rows 93248 to 93255. -/
theorem rows008 : run test 93248 8 = true := by decide +kernel
/-- Rows 93256 to 93263. -/
theorem rows009 : run test 93256 8 = true := by decide +kernel
/-- Rows 93264 to 93271. -/
theorem rows010 : run test 93264 8 = true := by decide +kernel
/-- Rows 93272 to 93279. -/
theorem rows011 : run test 93272 8 = true := by decide +kernel
/-- Rows 93280 to 93287. -/
theorem rows012 : run test 93280 8 = true := by decide +kernel
/-- Rows 93288 to 93295. -/
theorem rows013 : run test 93288 8 = true := by decide +kernel
/-- Rows 93296 to 93303. -/
theorem rows014 : run test 93296 8 = true := by decide +kernel
/-- Rows 93304 to 93311. -/
theorem rows015 : run test 93304 8 = true := by decide +kernel
/-- Rows 93312 to 93319. -/
theorem rows016 : run test 93312 8 = true := by decide +kernel
/-- Rows 93320 to 93327. -/
theorem rows017 : run test 93320 8 = true := by decide +kernel
/-- Rows 93328 to 93335. -/
theorem rows018 : run test 93328 8 = true := by decide +kernel
/-- Rows 93336 to 93343. -/
theorem rows019 : run test 93336 8 = true := by decide +kernel
/-- Rows 93344 to 93351. -/
theorem rows020 : run test 93344 8 = true := by decide +kernel
/-- Rows 93352 to 93359. -/
theorem rows021 : run test 93352 8 = true := by decide +kernel
/-- Rows 93360 to 93367. -/
theorem rows022 : run test 93360 8 = true := by decide +kernel
/-- Rows 93368 to 93375. -/
theorem rows023 : run test 93368 8 = true := by decide +kernel
/-- Rows 93376 to 93383. -/
theorem rows024 : run test 93376 8 = true := by decide +kernel
/-- Rows 93384 to 93391. -/
theorem rows025 : run test 93384 8 = true := by decide +kernel
/-- Rows 93392 to 93399. -/
theorem rows026 : run test 93392 8 = true := by decide +kernel
/-- Rows 93400 to 93407. -/
theorem rows027 : run test 93400 8 = true := by decide +kernel
/-- Rows 93408 to 93415. -/
theorem rows028 : run test 93408 8 = true := by decide +kernel
/-- Rows 93416 to 93423. -/
theorem rows029 : run test 93416 8 = true := by decide +kernel
/-- Rows 93424 to 93431. -/
theorem rows030 : run test 93424 8 = true := by decide +kernel
/-- Rows 93432 to 93439. -/
theorem rows031 : run test 93432 8 = true := by decide +kernel
/-- Rows 93440 to 93447. -/
theorem rows032 : run test 93440 8 = true := by decide +kernel
/-- Rows 93448 to 93455. -/
theorem rows033 : run test 93448 8 = true := by decide +kernel
/-- Rows 93456 to 93463. -/
theorem rows034 : run test 93456 8 = true := by decide +kernel
/-- Rows 93464 to 93471. -/
theorem rows035 : run test 93464 8 = true := by decide +kernel
/-- Rows 93472 to 93479. -/
theorem rows036 : run test 93472 8 = true := by decide +kernel
/-- Rows 93480 to 93487. -/
theorem rows037 : run test 93480 8 = true := by decide +kernel
/-- Rows 93488 to 93495. -/
theorem rows038 : run test 93488 8 = true := by decide +kernel
/-- Rows 93496 to 93503. -/
theorem rows039 : run test 93496 8 = true := by decide +kernel
/-- Rows 93504 to 93511. -/
theorem rows040 : run test 93504 8 = true := by decide +kernel
/-- Rows 93512 to 93519. -/
theorem rows041 : run test 93512 8 = true := by decide +kernel
/-- Rows 93520 to 93527. -/
theorem rows042 : run test 93520 8 = true := by decide +kernel
/-- Rows 93528 to 93535. -/
theorem rows043 : run test 93528 8 = true := by decide +kernel
/-- Rows 93536 to 93543. -/
theorem rows044 : run test 93536 8 = true := by decide +kernel
/-- Rows 93544 to 93551. -/
theorem rows045 : run test 93544 8 = true := by decide +kernel
/-- Rows 93552 to 93559. -/
theorem rows046 : run test 93552 8 = true := by decide +kernel
/-- Rows 93560 to 93567. -/
theorem rows047 : run test 93560 8 = true := by decide +kernel
/-- Rows 93568 to 93575. -/
theorem rows048 : run test 93568 8 = true := by decide +kernel
/-- Rows 93576 to 93583. -/
theorem rows049 : run test 93576 8 = true := by decide +kernel
/-- Rows 93584 to 93591. -/
theorem rows050 : run test 93584 8 = true := by decide +kernel
/-- Rows 93592 to 93599. -/
theorem rows051 : run test 93592 8 = true := by decide +kernel
/-- Rows 93600 to 93607. -/
theorem rows052 : run test 93600 8 = true := by decide +kernel
/-- Rows 93608 to 93615. -/
theorem rows053 : run test 93608 8 = true := by decide +kernel
/-- Rows 93616 to 93623. -/
theorem rows054 : run test 93616 8 = true := by decide +kernel
/-- Rows 93624 to 93631. -/
theorem rows055 : run test 93624 8 = true := by decide +kernel
/-- Rows 93632 to 93639. -/
theorem rows056 : run test 93632 8 = true := by decide +kernel
/-- Rows 93640 to 93647. -/
theorem rows057 : run test 93640 8 = true := by decide +kernel
/-- Rows 93648 to 93655. -/
theorem rows058 : run test 93648 8 = true := by decide +kernel
/-- Rows 93656 to 93663. -/
theorem rows059 : run test 93656 8 = true := by decide +kernel
/-- Rows 93664 to 93671. -/
theorem rows060 : run test 93664 8 = true := by decide +kernel
/-- Rows 93672 to 93679. -/
theorem rows061 : run test 93672 8 = true := by decide +kernel
/-- Rows 93680 to 93687. -/
theorem rows062 : run test 93680 8 = true := by decide +kernel
/-- Rows 93688 to 93695. -/
theorem rows063 : run test 93688 8 = true := by decide +kernel
/-- Rows 93696 to 93703. -/
theorem rows064 : run test 93696 8 = true := by decide +kernel
/-- Rows 93704 to 93711. -/
theorem rows065 : run test 93704 8 = true := by decide +kernel
/-- Rows 93712 to 93719. -/
theorem rows066 : run test 93712 8 = true := by decide +kernel
/-- Rows 93720 to 93727. -/
theorem rows067 : run test 93720 8 = true := by decide +kernel
/-- Rows 93728 to 93735. -/
theorem rows068 : run test 93728 8 = true := by decide +kernel
/-- Rows 93736 to 93743. -/
theorem rows069 : run test 93736 8 = true := by decide +kernel
/-- Rows 93744 to 93751. -/
theorem rows070 : run test 93744 8 = true := by decide +kernel
/-- Rows 93752 to 93759. -/
theorem rows071 : run test 93752 8 = true := by decide +kernel
/-- Rows 93760 to 93767. -/
theorem rows072 : run test 93760 8 = true := by decide +kernel
/-- Rows 93768 to 93775. -/
theorem rows073 : run test 93768 8 = true := by decide +kernel
/-- Rows 93776 to 93783. -/
theorem rows074 : run test 93776 8 = true := by decide +kernel
/-- Rows 93784 to 93791. -/
theorem rows075 : run test 93784 8 = true := by decide +kernel
/-- Rows 93792 to 93799. -/
theorem rows076 : run test 93792 8 = true := by decide +kernel
/-- Rows 93800 to 93807. -/
theorem rows077 : run test 93800 8 = true := by decide +kernel
/-- Rows 93808 to 93815. -/
theorem rows078 : run test 93808 8 = true := by decide +kernel
/-- Rows 93816 to 93823. -/
theorem rows079 : run test 93816 8 = true := by decide +kernel
/-- Rows 93824 to 93831. -/
theorem rows080 : run test 93824 8 = true := by decide +kernel
/-- Rows 93832 to 93839. -/
theorem rows081 : run test 93832 8 = true := by decide +kernel
/-- Rows 93840 to 93847. -/
theorem rows082 : run test 93840 8 = true := by decide +kernel
/-- Rows 93848 to 93855. -/
theorem rows083 : run test 93848 8 = true := by decide +kernel
/-- Rows 93856 to 93863. -/
theorem rows084 : run test 93856 8 = true := by decide +kernel
/-- Rows 93864 to 93871. -/
theorem rows085 : run test 93864 8 = true := by decide +kernel
/-- Rows 93872 to 93879. -/
theorem rows086 : run test 93872 8 = true := by decide +kernel
/-- Rows 93880 to 93887. -/
theorem rows087 : run test 93880 8 = true := by decide +kernel
/-- Rows 93888 to 93895. -/
theorem rows088 : run test 93888 8 = true := by decide +kernel
/-- Rows 93896 to 93903. -/
theorem rows089 : run test 93896 8 = true := by decide +kernel
/-- Rows 93904 to 93911. -/
theorem rows090 : run test 93904 8 = true := by decide +kernel
/-- Rows 93912 to 93919. -/
theorem rows091 : run test 93912 8 = true := by decide +kernel
/-- Rows 93920 to 93927. -/
theorem rows092 : run test 93920 8 = true := by decide +kernel
/-- Rows 93928 to 93935. -/
theorem rows093 : run test 93928 8 = true := by decide +kernel
/-- Rows 93936 to 93943. -/
theorem rows094 : run test 93936 8 = true := by decide +kernel
/-- Rows 93944 to 93951. -/
theorem rows095 : run test 93944 8 = true := by decide +kernel
/-- Rows 93952 to 93959. -/
theorem rows096 : run test 93952 8 = true := by decide +kernel
/-- Rows 93960 to 93967. -/
theorem rows097 : run test 93960 8 = true := by decide +kernel
/-- Rows 93968 to 93975. -/
theorem rows098 : run test 93968 8 = true := by decide +kernel
/-- Rows 93976 to 93983. -/
theorem rows099 : run test 93976 8 = true := by decide +kernel
/-- Rows 93984 to 93991. -/
theorem rows100 : run test 93984 8 = true := by decide +kernel
/-- Rows 93992 to 93999. -/
theorem rows101 : run test 93992 8 = true := by decide +kernel
/-- Rows 94000 to 94007. -/
theorem rows102 : run test 94000 8 = true := by decide +kernel
/-- Rows 94008 to 94015. -/
theorem rows103 : run test 94008 8 = true := by decide +kernel
/-- Rows 94016 to 94023. -/
theorem rows104 : run test 94016 8 = true := by decide +kernel
/-- Rows 94024 to 94031. -/
theorem rows105 : run test 94024 8 = true := by decide +kernel
/-- Rows 94032 to 94039. -/
theorem rows106 : run test 94032 8 = true := by decide +kernel
/-- Rows 94040 to 94047. -/
theorem rows107 : run test 94040 8 = true := by decide +kernel
/-- Rows 94048 to 94055. -/
theorem rows108 : run test 94048 8 = true := by decide +kernel
/-- Rows 94056 to 94063. -/
theorem rows109 : run test 94056 8 = true := by decide +kernel
/-- Rows 94064 to 94071. -/
theorem rows110 : run test 94064 8 = true := by decide +kernel
/-- Rows 94072 to 94079. -/
theorem rows111 : run test 94072 8 = true := by decide +kernel
/-- Rows 94080 to 94087. -/
theorem rows112 : run test 94080 8 = true := by decide +kernel
/-- Rows 94088 to 94095. -/
theorem rows113 : run test 94088 8 = true := by decide +kernel
/-- Rows 94096 to 94103. -/
theorem rows114 : run test 94096 8 = true := by decide +kernel
/-- Rows 94104 to 94111. -/
theorem rows115 : run test 94104 8 = true := by decide +kernel
/-- Rows 94112 to 94119. -/
theorem rows116 : run test 94112 8 = true := by decide +kernel
/-- Rows 94120 to 94127. -/
theorem rows117 : run test 94120 8 = true := by decide +kernel
/-- Rows 94128 to 94135. -/
theorem rows118 : run test 94128 8 = true := by decide +kernel
/-- Rows 94136 to 94143. -/
theorem rows119 : run test 94136 8 = true := by decide +kernel
/-- Rows 94144 to 94151. -/
theorem rows120 : run test 94144 8 = true := by decide +kernel
/-- Rows 94152 to 94159. -/
theorem rows121 : run test 94152 8 = true := by decide +kernel
/-- Rows 94160 to 94167. -/
theorem rows122 : run test 94160 8 = true := by decide +kernel
/-- Rows 94168 to 94175. -/
theorem rows123 : run test 94168 8 = true := by decide +kernel
/-- Rows 94176 to 94183. -/
theorem rows124 : run test 94176 8 = true := by decide +kernel
/-- Rows 94184 to 94191. -/
theorem rows125 : run test 94184 8 = true := by decide +kernel
/-- Rows 94192 to 94199. -/
theorem rows126 : run test 94192 8 = true := by decide +kernel
/-- Rows 94200 to 94207. -/
theorem rows127 : run test 94200 8 = true := by decide +kernel

/-- Rows 93184 to 93311 pass. -/
theorem upto0016 : Upto test 93184 128 :=
  Upto.nil (p := test) (a := 93184) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 93184 to 93439 pass. -/
theorem upto0032 : Upto test 93184 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 93184 to 93567 pass. -/
theorem upto0048 : Upto test 93184 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 93184 to 93695 pass. -/
theorem upto0064 : Upto test 93184 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 93184 to 93823 pass. -/
theorem upto0080 : Upto test 93184 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 93184 to 93951 pass. -/
theorem upto0096 : Upto test 93184 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 93184 to 94079 pass. -/
theorem upto0112 : Upto test 93184 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 93184 to 94207 pass. -/
theorem rows : Upto test 93184 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part091
