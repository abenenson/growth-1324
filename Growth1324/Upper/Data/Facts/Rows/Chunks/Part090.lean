import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part051
import Growth1324.Upper.Data.Rows.Outputs.Part052
import Growth1324.Upper.Data.Rows.Outputs.Part061
import Growth1324.Upper.Data.Rows.Outputs.Part062
import Growth1324.Upper.Data.Rows.Outputs.Part063

/-! Rows 92160 to 93183 of the row test, window 90 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part090` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part090
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[329,330,331,332,333,334,359,360,361,362,363],[90],[41,44,45],[3978,
    3979,3980,3981,3982,3983,3984,3985,3986,3987,3988,3989,3990,3991,3992,3993,3994,3995,3996,3997,3998,3999,4000,
    4001,4002,4003,4004,4005,4006,4007,4008,4009,4010,4011,4012,4013,4014,4015,4016,4017,4018,4019,4020,4021,4022,
    4023,4024,4025,4026,4027,4028,4029,4030,4042,4043,4044,4045,4046,4047,4048,4049,4050,4053,4054,4055,4056,4057,
    4058,4059,4060,4063,4064,4065,4066,4067,4068,4069,4070,4071,4073,4074,4075,4076,4077,4078,4079,4080,4081,4082,
    4083,4084,4085,4086,4087,4088,4089,4090,4091,4092,4093,4094,4095,4096,4097,4098,4099,4100,4101,4102,4103,4104,
    4105,4106,4815,4818,4819,4820,4821,4822,4824,4825,4826,4827,4828,4829,4830,4831,4832,4833,4834,4835,4836,4837,
    4838,4839,4840,4841,4842,4843,4844,4845,4846,4847,4848,4849,4850,4851,4852,4853,4854,4855,4856,4857,4858,4859,
    4860,4861,4862,4863,4864,4865,4866,4867,4868,4869,4870,4871,4872,4873,4874,4875,4876,4877,4878,4879,4880,4881,
    4882,4883,4884,4885,4886,4887,4888,4889,4890,4891,4892,4893,4894,4895,4896,4897,4898,4899,4900,4901,4902,4903,
    4904,4905,4906,4907,4908,4909,4910,4911,4912,4913,4914,4915,4916,4917,4918,4919,4920,4921,4922,4923,4924,4925,
    4926,4927,4928,4929,4930,4931,4932,4933,4934,4935,4936,4937,4938,4939,4940,4941,4942,4943],[41,44,45],[389,391,
    392,393,394,395,396,397,398,399,423,424,425,426,427],[7],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 334 (.fork 331 (.fork 330 (.fork 329 (.one 329 Edges.chunk00329) (.one 330
    Edges.chunk00330)) (.one 331 Edges.chunk00331)) (.fork 333 (.fork 332 (.one 332 Edges.chunk00332) (.one 333
    Edges.chunk00333)) (.one 334 Edges.chunk00334))) (.fork 361 (.fork 360 (.fork 359 (.one 359 Edges.chunk00359)
    (.one 360 Edges.chunk00360)) (.one 361 Edges.chunk00361)) (.fork 362 (.one 362 Edges.chunk00362) (.one 363
    Edges.chunk00363))))
  gauge := ChunkTree.get (.one 90 Gauges.chunk00090)
  start := ChunkTree.get (.fork 44 (.fork 41 (.one 41 OutputStarts.chunk00041) (.one 44 OutputStarts.chunk00044))
    (.one 45 OutputStarts.chunk00045))
  out := ChunkTree.get (.fork 4824 (.fork 4048 (.fork 4007 (.fork 3992 (.fork 3985 (.fork 3981 (.fork 3979
    (.fork 3978 (.one 3978 Outputs.chunk03978) (.one 3979 Outputs.chunk03979)) (.fork 3980 (.one 3980
    Outputs.chunk03980) (.one 3981 Outputs.chunk03981))) (.fork 3983 (.fork 3982 (.one 3982 Outputs.chunk03982)
    (.one 3983 Outputs.chunk03983)) (.fork 3984 (.one 3984 Outputs.chunk03984) (.one 3985 Outputs.chunk03985))))
    (.fork 3989 (.fork 3987 (.fork 3986 (.one 3986 Outputs.chunk03986) (.one 3987 Outputs.chunk03987)) (.fork 3988
    (.one 3988 Outputs.chunk03988) (.one 3989 Outputs.chunk03989))) (.fork 3991 (.fork 3990 (.one 3990
    Outputs.chunk03990) (.one 3991 Outputs.chunk03991)) (.one 3992 Outputs.chunk03992)))) (.fork 4000 (.fork 3996
    (.fork 3994 (.fork 3993 (.one 3993 Outputs.chunk03993) (.one 3994 Outputs.chunk03994)) (.fork 3995 (.one 3995
    Outputs.chunk03995) (.one 3996 Outputs.chunk03996))) (.fork 3998 (.fork 3997 (.one 3997 Outputs.chunk03997)
    (.one 3998 Outputs.chunk03998)) (.fork 3999 (.one 3999 Outputs.chunk03999) (.one 4000 Outputs.chunk04000))))
    (.fork 4004 (.fork 4002 (.fork 4001 (.one 4001 Outputs.chunk04001) (.one 4002 Outputs.chunk04002)) (.fork 4003
    (.one 4003 Outputs.chunk04003) (.one 4004 Outputs.chunk04004))) (.fork 4006 (.fork 4005 (.one 4005
    Outputs.chunk04005) (.one 4006 Outputs.chunk04006)) (.one 4007 Outputs.chunk04007))))) (.fork 4022 (.fork 4015
    (.fork 4011 (.fork 4009 (.fork 4008 (.one 4008 Outputs.chunk04008) (.one 4009 Outputs.chunk04009)) (.fork 4010
    (.one 4010 Outputs.chunk04010) (.one 4011 Outputs.chunk04011))) (.fork 4013 (.fork 4012 (.one 4012
    Outputs.chunk04012) (.one 4013 Outputs.chunk04013)) (.fork 4014 (.one 4014 Outputs.chunk04014) (.one 4015
    Outputs.chunk04015)))) (.fork 4019 (.fork 4017 (.fork 4016 (.one 4016 Outputs.chunk04016) (.one 4017
    Outputs.chunk04017)) (.fork 4018 (.one 4018 Outputs.chunk04018) (.one 4019 Outputs.chunk04019))) (.fork 4021
    (.fork 4020 (.one 4020 Outputs.chunk04020) (.one 4021 Outputs.chunk04021)) (.one 4022 Outputs.chunk04022))))
    (.fork 4030 (.fork 4026 (.fork 4024 (.fork 4023 (.one 4023 Outputs.chunk04023) (.one 4024 Outputs.chunk04024))
    (.fork 4025 (.one 4025 Outputs.chunk04025) (.one 4026 Outputs.chunk04026))) (.fork 4028 (.fork 4027 (.one 4027
    Outputs.chunk04027) (.one 4028 Outputs.chunk04028)) (.fork 4029 (.one 4029 Outputs.chunk04029) (.one 4030
    Outputs.chunk04030)))) (.fork 4045 (.fork 4043 (.fork 4042 (.one 4042 Outputs.chunk04042) (.one 4043
    Outputs.chunk04043)) (.fork 4044 (.one 4044 Outputs.chunk04044) (.one 4045 Outputs.chunk04045))) (.fork 4047
    (.fork 4046 (.one 4046 Outputs.chunk04046) (.one 4047 Outputs.chunk04047)) (.one 4048 Outputs.chunk04048))))))
    (.fork 4083 (.fork 4067 (.fork 4058 (.fork 4054 (.fork 4050 (.fork 4049 (.one 4049 Outputs.chunk04049) (.one 4050
    Outputs.chunk04050)) (.fork 4053 (.one 4053 Outputs.chunk04053) (.one 4054 Outputs.chunk04054))) (.fork 4056
    (.fork 4055 (.one 4055 Outputs.chunk04055) (.one 4056 Outputs.chunk04056)) (.fork 4057 (.one 4057
    Outputs.chunk04057) (.one 4058 Outputs.chunk04058)))) (.fork 4064 (.fork 4060 (.fork 4059 (.one 4059
    Outputs.chunk04059) (.one 4060 Outputs.chunk04060)) (.fork 4063 (.one 4063 Outputs.chunk04063) (.one 4064
    Outputs.chunk04064))) (.fork 4066 (.fork 4065 (.one 4065 Outputs.chunk04065) (.one 4066 Outputs.chunk04066))
    (.one 4067 Outputs.chunk04067)))) (.fork 4076 (.fork 4071 (.fork 4069 (.fork 4068 (.one 4068 Outputs.chunk04068)
    (.one 4069 Outputs.chunk04069)) (.fork 4070 (.one 4070 Outputs.chunk04070) (.one 4071 Outputs.chunk04071)))
    (.fork 4074 (.fork 4073 (.one 4073 Outputs.chunk04073) (.one 4074 Outputs.chunk04074)) (.fork 4075 (.one 4075
    Outputs.chunk04075) (.one 4076 Outputs.chunk04076)))) (.fork 4080 (.fork 4078 (.fork 4077 (.one 4077
    Outputs.chunk04077) (.one 4078 Outputs.chunk04078)) (.fork 4079 (.one 4079 Outputs.chunk04079) (.one 4080
    Outputs.chunk04080))) (.fork 4082 (.fork 4081 (.one 4081 Outputs.chunk04081) (.one 4082 Outputs.chunk04082))
    (.one 4083 Outputs.chunk04083))))) (.fork 4098 (.fork 4091 (.fork 4087 (.fork 4085 (.fork 4084 (.one 4084
    Outputs.chunk04084) (.one 4085 Outputs.chunk04085)) (.fork 4086 (.one 4086 Outputs.chunk04086) (.one 4087
    Outputs.chunk04087))) (.fork 4089 (.fork 4088 (.one 4088 Outputs.chunk04088) (.one 4089 Outputs.chunk04089))
    (.fork 4090 (.one 4090 Outputs.chunk04090) (.one 4091 Outputs.chunk04091)))) (.fork 4095 (.fork 4093 (.fork 4092
    (.one 4092 Outputs.chunk04092) (.one 4093 Outputs.chunk04093)) (.fork 4094 (.one 4094 Outputs.chunk04094)
    (.one 4095 Outputs.chunk04095))) (.fork 4097 (.fork 4096 (.one 4096 Outputs.chunk04096) (.one 4097
    Outputs.chunk04097)) (.one 4098 Outputs.chunk04098)))) (.fork 4106 (.fork 4102 (.fork 4100 (.fork 4099 (.one 4099
    Outputs.chunk04099) (.one 4100 Outputs.chunk04100)) (.fork 4101 (.one 4101 Outputs.chunk04101) (.one 4102
    Outputs.chunk04102))) (.fork 4104 (.fork 4103 (.one 4103 Outputs.chunk04103) (.one 4104 Outputs.chunk04104))
    (.fork 4105 (.one 4105 Outputs.chunk04105) (.one 4106 Outputs.chunk04106)))) (.fork 4820 (.fork 4818 (.fork 4815
    (.one 4815 Outputs.chunk04815) (.one 4818 Outputs.chunk04818)) (.fork 4819 (.one 4819 Outputs.chunk04819)
    (.one 4820 Outputs.chunk04820))) (.fork 4822 (.fork 4821 (.one 4821 Outputs.chunk04821) (.one 4822
    Outputs.chunk04822)) (.one 4824 Outputs.chunk04824))))))) (.fork 4884 (.fork 4854 (.fork 4839 (.fork 4832
    (.fork 4828 (.fork 4826 (.fork 4825 (.one 4825 Outputs.chunk04825) (.one 4826 Outputs.chunk04826)) (.fork 4827
    (.one 4827 Outputs.chunk04827) (.one 4828 Outputs.chunk04828))) (.fork 4830 (.fork 4829 (.one 4829
    Outputs.chunk04829) (.one 4830 Outputs.chunk04830)) (.fork 4831 (.one 4831 Outputs.chunk04831) (.one 4832
    Outputs.chunk04832)))) (.fork 4836 (.fork 4834 (.fork 4833 (.one 4833 Outputs.chunk04833) (.one 4834
    Outputs.chunk04834)) (.fork 4835 (.one 4835 Outputs.chunk04835) (.one 4836 Outputs.chunk04836))) (.fork 4838
    (.fork 4837 (.one 4837 Outputs.chunk04837) (.one 4838 Outputs.chunk04838)) (.one 4839 Outputs.chunk04839))))
    (.fork 4847 (.fork 4843 (.fork 4841 (.fork 4840 (.one 4840 Outputs.chunk04840) (.one 4841 Outputs.chunk04841))
    (.fork 4842 (.one 4842 Outputs.chunk04842) (.one 4843 Outputs.chunk04843))) (.fork 4845 (.fork 4844 (.one 4844
    Outputs.chunk04844) (.one 4845 Outputs.chunk04845)) (.fork 4846 (.one 4846 Outputs.chunk04846) (.one 4847
    Outputs.chunk04847)))) (.fork 4851 (.fork 4849 (.fork 4848 (.one 4848 Outputs.chunk04848) (.one 4849
    Outputs.chunk04849)) (.fork 4850 (.one 4850 Outputs.chunk04850) (.one 4851 Outputs.chunk04851))) (.fork 4853
    (.fork 4852 (.one 4852 Outputs.chunk04852) (.one 4853 Outputs.chunk04853)) (.one 4854 Outputs.chunk04854)))))
    (.fork 4869 (.fork 4862 (.fork 4858 (.fork 4856 (.fork 4855 (.one 4855 Outputs.chunk04855) (.one 4856
    Outputs.chunk04856)) (.fork 4857 (.one 4857 Outputs.chunk04857) (.one 4858 Outputs.chunk04858))) (.fork 4860
    (.fork 4859 (.one 4859 Outputs.chunk04859) (.one 4860 Outputs.chunk04860)) (.fork 4861 (.one 4861
    Outputs.chunk04861) (.one 4862 Outputs.chunk04862)))) (.fork 4866 (.fork 4864 (.fork 4863 (.one 4863
    Outputs.chunk04863) (.one 4864 Outputs.chunk04864)) (.fork 4865 (.one 4865 Outputs.chunk04865) (.one 4866
    Outputs.chunk04866))) (.fork 4868 (.fork 4867 (.one 4867 Outputs.chunk04867) (.one 4868 Outputs.chunk04868))
    (.one 4869 Outputs.chunk04869)))) (.fork 4877 (.fork 4873 (.fork 4871 (.fork 4870 (.one 4870 Outputs.chunk04870)
    (.one 4871 Outputs.chunk04871)) (.fork 4872 (.one 4872 Outputs.chunk04872) (.one 4873 Outputs.chunk04873)))
    (.fork 4875 (.fork 4874 (.one 4874 Outputs.chunk04874) (.one 4875 Outputs.chunk04875)) (.fork 4876 (.one 4876
    Outputs.chunk04876) (.one 4877 Outputs.chunk04877)))) (.fork 4881 (.fork 4879 (.fork 4878 (.one 4878
    Outputs.chunk04878) (.one 4879 Outputs.chunk04879)) (.fork 4880 (.one 4880 Outputs.chunk04880) (.one 4881
    Outputs.chunk04881))) (.fork 4883 (.fork 4882 (.one 4882 Outputs.chunk04882) (.one 4883 Outputs.chunk04883))
    (.one 4884 Outputs.chunk04884)))))) (.fork 4914 (.fork 4899 (.fork 4892 (.fork 4888 (.fork 4886 (.fork 4885
    (.one 4885 Outputs.chunk04885) (.one 4886 Outputs.chunk04886)) (.fork 4887 (.one 4887 Outputs.chunk04887)
    (.one 4888 Outputs.chunk04888))) (.fork 4890 (.fork 4889 (.one 4889 Outputs.chunk04889) (.one 4890
    Outputs.chunk04890)) (.fork 4891 (.one 4891 Outputs.chunk04891) (.one 4892 Outputs.chunk04892)))) (.fork 4896
    (.fork 4894 (.fork 4893 (.one 4893 Outputs.chunk04893) (.one 4894 Outputs.chunk04894)) (.fork 4895 (.one 4895
    Outputs.chunk04895) (.one 4896 Outputs.chunk04896))) (.fork 4898 (.fork 4897 (.one 4897 Outputs.chunk04897)
    (.one 4898 Outputs.chunk04898)) (.one 4899 Outputs.chunk04899)))) (.fork 4907 (.fork 4903 (.fork 4901 (.fork 4900
    (.one 4900 Outputs.chunk04900) (.one 4901 Outputs.chunk04901)) (.fork 4902 (.one 4902 Outputs.chunk04902)
    (.one 4903 Outputs.chunk04903))) (.fork 4905 (.fork 4904 (.one 4904 Outputs.chunk04904) (.one 4905
    Outputs.chunk04905)) (.fork 4906 (.one 4906 Outputs.chunk04906) (.one 4907 Outputs.chunk04907)))) (.fork 4911
    (.fork 4909 (.fork 4908 (.one 4908 Outputs.chunk04908) (.one 4909 Outputs.chunk04909)) (.fork 4910 (.one 4910
    Outputs.chunk04910) (.one 4911 Outputs.chunk04911))) (.fork 4913 (.fork 4912 (.one 4912 Outputs.chunk04912)
    (.one 4913 Outputs.chunk04913)) (.one 4914 Outputs.chunk04914))))) (.fork 4929 (.fork 4922 (.fork 4918
    (.fork 4916 (.fork 4915 (.one 4915 Outputs.chunk04915) (.one 4916 Outputs.chunk04916)) (.fork 4917 (.one 4917
    Outputs.chunk04917) (.one 4918 Outputs.chunk04918))) (.fork 4920 (.fork 4919 (.one 4919 Outputs.chunk04919)
    (.one 4920 Outputs.chunk04920)) (.fork 4921 (.one 4921 Outputs.chunk04921) (.one 4922 Outputs.chunk04922))))
    (.fork 4926 (.fork 4924 (.fork 4923 (.one 4923 Outputs.chunk04923) (.one 4924 Outputs.chunk04924)) (.fork 4925
    (.one 4925 Outputs.chunk04925) (.one 4926 Outputs.chunk04926))) (.fork 4928 (.fork 4927 (.one 4927
    Outputs.chunk04927) (.one 4928 Outputs.chunk04928)) (.one 4929 Outputs.chunk04929)))) (.fork 4936 (.fork 4933
    (.fork 4931 (.fork 4930 (.one 4930 Outputs.chunk04930) (.one 4931 Outputs.chunk04931)) (.fork 4932 (.one 4932
    Outputs.chunk04932) (.one 4933 Outputs.chunk04933))) (.fork 4935 (.fork 4934 (.one 4934 Outputs.chunk04934)
    (.one 4935 Outputs.chunk04935)) (.one 4936 Outputs.chunk04936))) (.fork 4940 (.fork 4938 (.fork 4937 (.one 4937
    Outputs.chunk04937) (.one 4938 Outputs.chunk04938)) (.fork 4939 (.one 4939 Outputs.chunk04939) (.one 4940
    Outputs.chunk04940))) (.fork 4942 (.fork 4941 (.one 4941 Outputs.chunk04941) (.one 4942 Outputs.chunk04942))
    (.one 4943 Outputs.chunk04943))))))))
  cstart := ChunkTree.get (.fork 44 (.fork 41 (.one 41 CopyStarts.chunk00041) (.one 44 CopyStarts.chunk00044))
    (.one 45 CopyStarts.chunk00045))
  copy := ChunkTree.get (.fork 397 (.fork 393 (.fork 391 (.fork 389 (.one 389 Copies.chunk00389) (.one 391
    Copies.chunk00391)) (.fork 392 (.one 392 Copies.chunk00392) (.one 393 Copies.chunk00393))) (.fork 395 (.fork 394
    (.one 394 Copies.chunk00394) (.one 395 Copies.chunk00395)) (.fork 396 (.one 396 Copies.chunk00396) (.one 397
    Copies.chunk00397)))) (.fork 424 (.fork 399 (.fork 398 (.one 398 Copies.chunk00398) (.one 399 Copies.chunk00399))
    (.fork 423 (.one 423 Copies.chunk00423) (.one 424 Copies.chunk00424))) (.fork 426 (.fork 425 (.one 425
    Copies.chunk00425) (.one 426 Copies.chunk00426)) (.one 427 Copies.chunk00427))))
  label := ChunkTree.get (.one 7 Labels.chunk00007)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 92160 to 92167. -/
theorem rows000 : run test 92160 8 = true := by decide +kernel
/-- Rows 92168 to 92175. -/
theorem rows001 : run test 92168 8 = true := by decide +kernel
/-- Rows 92176 to 92183. -/
theorem rows002 : run test 92176 8 = true := by decide +kernel
/-- Rows 92184 to 92191. -/
theorem rows003 : run test 92184 8 = true := by decide +kernel
/-- Rows 92192 to 92199. -/
theorem rows004 : run test 92192 8 = true := by decide +kernel
/-- Rows 92200 to 92207. -/
theorem rows005 : run test 92200 8 = true := by decide +kernel
/-- Rows 92208 to 92215. -/
theorem rows006 : run test 92208 8 = true := by decide +kernel
/-- Rows 92216 to 92223. -/
theorem rows007 : run test 92216 8 = true := by decide +kernel
/-- Rows 92224 to 92231. -/
theorem rows008 : run test 92224 8 = true := by decide +kernel
/-- Rows 92232 to 92239. -/
theorem rows009 : run test 92232 8 = true := by decide +kernel
/-- Rows 92240 to 92247. -/
theorem rows010 : run test 92240 8 = true := by decide +kernel
/-- Rows 92248 to 92255. -/
theorem rows011 : run test 92248 8 = true := by decide +kernel
/-- Rows 92256 to 92263. -/
theorem rows012 : run test 92256 8 = true := by decide +kernel
/-- Rows 92264 to 92271. -/
theorem rows013 : run test 92264 8 = true := by decide +kernel
/-- Rows 92272 to 92279. -/
theorem rows014 : run test 92272 8 = true := by decide +kernel
/-- Rows 92280 to 92287. -/
theorem rows015 : run test 92280 8 = true := by decide +kernel
/-- Rows 92288 to 92295. -/
theorem rows016 : run test 92288 8 = true := by decide +kernel
/-- Rows 92296 to 92303. -/
theorem rows017 : run test 92296 8 = true := by decide +kernel
/-- Rows 92304 to 92311. -/
theorem rows018 : run test 92304 8 = true := by decide +kernel
/-- Rows 92312 to 92319. -/
theorem rows019 : run test 92312 8 = true := by decide +kernel
/-- Rows 92320 to 92327. -/
theorem rows020 : run test 92320 8 = true := by decide +kernel
/-- Rows 92328 to 92335. -/
theorem rows021 : run test 92328 8 = true := by decide +kernel
/-- Rows 92336 to 92343. -/
theorem rows022 : run test 92336 8 = true := by decide +kernel
/-- Rows 92344 to 92351. -/
theorem rows023 : run test 92344 8 = true := by decide +kernel
/-- Rows 92352 to 92359. -/
theorem rows024 : run test 92352 8 = true := by decide +kernel
/-- Rows 92360 to 92367. -/
theorem rows025 : run test 92360 8 = true := by decide +kernel
/-- Rows 92368 to 92375. -/
theorem rows026 : run test 92368 8 = true := by decide +kernel
/-- Rows 92376 to 92383. -/
theorem rows027 : run test 92376 8 = true := by decide +kernel
/-- Rows 92384 to 92391. -/
theorem rows028 : run test 92384 8 = true := by decide +kernel
/-- Rows 92392 to 92399. -/
theorem rows029 : run test 92392 8 = true := by decide +kernel
/-- Rows 92400 to 92407. -/
theorem rows030 : run test 92400 8 = true := by decide +kernel
/-- Rows 92408 to 92415. -/
theorem rows031 : run test 92408 8 = true := by decide +kernel
/-- Rows 92416 to 92423. -/
theorem rows032 : run test 92416 8 = true := by decide +kernel
/-- Rows 92424 to 92431. -/
theorem rows033 : run test 92424 8 = true := by decide +kernel
/-- Rows 92432 to 92439. -/
theorem rows034 : run test 92432 8 = true := by decide +kernel
/-- Rows 92440 to 92447. -/
theorem rows035 : run test 92440 8 = true := by decide +kernel
/-- Rows 92448 to 92455. -/
theorem rows036 : run test 92448 8 = true := by decide +kernel
/-- Rows 92456 to 92463. -/
theorem rows037 : run test 92456 8 = true := by decide +kernel
/-- Rows 92464 to 92471. -/
theorem rows038 : run test 92464 8 = true := by decide +kernel
/-- Rows 92472 to 92479. -/
theorem rows039 : run test 92472 8 = true := by decide +kernel
/-- Rows 92480 to 92487. -/
theorem rows040 : run test 92480 8 = true := by decide +kernel
/-- Rows 92488 to 92495. -/
theorem rows041 : run test 92488 8 = true := by decide +kernel
/-- Rows 92496 to 92503. -/
theorem rows042 : run test 92496 8 = true := by decide +kernel
/-- Rows 92504 to 92511. -/
theorem rows043 : run test 92504 8 = true := by decide +kernel
/-- Rows 92512 to 92519. -/
theorem rows044 : run test 92512 8 = true := by decide +kernel
/-- Rows 92520 to 92527. -/
theorem rows045 : run test 92520 8 = true := by decide +kernel
/-- Rows 92528 to 92535. -/
theorem rows046 : run test 92528 8 = true := by decide +kernel
/-- Rows 92536 to 92543. -/
theorem rows047 : run test 92536 8 = true := by decide +kernel
/-- Rows 92544 to 92551. -/
theorem rows048 : run test 92544 8 = true := by decide +kernel
/-- Rows 92552 to 92559. -/
theorem rows049 : run test 92552 8 = true := by decide +kernel
/-- Rows 92560 to 92567. -/
theorem rows050 : run test 92560 8 = true := by decide +kernel
/-- Rows 92568 to 92575. -/
theorem rows051 : run test 92568 8 = true := by decide +kernel
/-- Rows 92576 to 92583. -/
theorem rows052 : run test 92576 8 = true := by decide +kernel
/-- Rows 92584 to 92591. -/
theorem rows053 : run test 92584 8 = true := by decide +kernel
/-- Rows 92592 to 92599. -/
theorem rows054 : run test 92592 8 = true := by decide +kernel
/-- Rows 92600 to 92607. -/
theorem rows055 : run test 92600 8 = true := by decide +kernel
/-- Rows 92608 to 92615. -/
theorem rows056 : run test 92608 8 = true := by decide +kernel
/-- Rows 92616 to 92623. -/
theorem rows057 : run test 92616 8 = true := by decide +kernel
/-- Rows 92624 to 92631. -/
theorem rows058 : run test 92624 8 = true := by decide +kernel
/-- Rows 92632 to 92639. -/
theorem rows059 : run test 92632 8 = true := by decide +kernel
/-- Rows 92640 to 92647. -/
theorem rows060 : run test 92640 8 = true := by decide +kernel
/-- Rows 92648 to 92655. -/
theorem rows061 : run test 92648 8 = true := by decide +kernel
/-- Rows 92656 to 92663. -/
theorem rows062 : run test 92656 8 = true := by decide +kernel
/-- Rows 92664 to 92671. -/
theorem rows063 : run test 92664 8 = true := by decide +kernel
/-- Rows 92672 to 92679. -/
theorem rows064 : run test 92672 8 = true := by decide +kernel
/-- Rows 92680 to 92687. -/
theorem rows065 : run test 92680 8 = true := by decide +kernel
/-- Rows 92688 to 92695. -/
theorem rows066 : run test 92688 8 = true := by decide +kernel
/-- Rows 92696 to 92703. -/
theorem rows067 : run test 92696 8 = true := by decide +kernel
/-- Rows 92704 to 92711. -/
theorem rows068 : run test 92704 8 = true := by decide +kernel
/-- Rows 92712 to 92719. -/
theorem rows069 : run test 92712 8 = true := by decide +kernel
/-- Rows 92720 to 92727. -/
theorem rows070 : run test 92720 8 = true := by decide +kernel
/-- Rows 92728 to 92735. -/
theorem rows071 : run test 92728 8 = true := by decide +kernel
/-- Rows 92736 to 92743. -/
theorem rows072 : run test 92736 8 = true := by decide +kernel
/-- Rows 92744 to 92751. -/
theorem rows073 : run test 92744 8 = true := by decide +kernel
/-- Rows 92752 to 92759. -/
theorem rows074 : run test 92752 8 = true := by decide +kernel
/-- Rows 92760 to 92767. -/
theorem rows075 : run test 92760 8 = true := by decide +kernel
/-- Rows 92768 to 92775. -/
theorem rows076 : run test 92768 8 = true := by decide +kernel
/-- Rows 92776 to 92783. -/
theorem rows077 : run test 92776 8 = true := by decide +kernel
/-- Rows 92784 to 92791. -/
theorem rows078 : run test 92784 8 = true := by decide +kernel
/-- Rows 92792 to 92799. -/
theorem rows079 : run test 92792 8 = true := by decide +kernel
/-- Rows 92800 to 92807. -/
theorem rows080 : run test 92800 8 = true := by decide +kernel
/-- Rows 92808 to 92815. -/
theorem rows081 : run test 92808 8 = true := by decide +kernel
/-- Rows 92816 to 92823. -/
theorem rows082 : run test 92816 8 = true := by decide +kernel
/-- Rows 92824 to 92831. -/
theorem rows083 : run test 92824 8 = true := by decide +kernel
/-- Rows 92832 to 92839. -/
theorem rows084 : run test 92832 8 = true := by decide +kernel
/-- Rows 92840 to 92847. -/
theorem rows085 : run test 92840 8 = true := by decide +kernel
/-- Rows 92848 to 92855. -/
theorem rows086 : run test 92848 8 = true := by decide +kernel
/-- Rows 92856 to 92863. -/
theorem rows087 : run test 92856 8 = true := by decide +kernel
/-- Rows 92864 to 92871. -/
theorem rows088 : run test 92864 8 = true := by decide +kernel
/-- Rows 92872 to 92879. -/
theorem rows089 : run test 92872 8 = true := by decide +kernel
/-- Rows 92880 to 92887. -/
theorem rows090 : run test 92880 8 = true := by decide +kernel
/-- Rows 92888 to 92895. -/
theorem rows091 : run test 92888 8 = true := by decide +kernel
/-- Rows 92896 to 92903. -/
theorem rows092 : run test 92896 8 = true := by decide +kernel
/-- Rows 92904 to 92911. -/
theorem rows093 : run test 92904 8 = true := by decide +kernel
/-- Rows 92912 to 92919. -/
theorem rows094 : run test 92912 8 = true := by decide +kernel
/-- Rows 92920 to 92927. -/
theorem rows095 : run test 92920 8 = true := by decide +kernel
/-- Rows 92928 to 92935. -/
theorem rows096 : run test 92928 8 = true := by decide +kernel
/-- Rows 92936 to 92943. -/
theorem rows097 : run test 92936 8 = true := by decide +kernel
/-- Rows 92944 to 92951. -/
theorem rows098 : run test 92944 8 = true := by decide +kernel
/-- Rows 92952 to 92959. -/
theorem rows099 : run test 92952 8 = true := by decide +kernel
/-- Rows 92960 to 92967. -/
theorem rows100 : run test 92960 8 = true := by decide +kernel
/-- Rows 92968 to 92975. -/
theorem rows101 : run test 92968 8 = true := by decide +kernel
/-- Rows 92976 to 92983. -/
theorem rows102 : run test 92976 8 = true := by decide +kernel
/-- Rows 92984 to 92991. -/
theorem rows103 : run test 92984 8 = true := by decide +kernel
/-- Rows 92992 to 92999. -/
theorem rows104 : run test 92992 8 = true := by decide +kernel
/-- Rows 93000 to 93007. -/
theorem rows105 : run test 93000 8 = true := by decide +kernel
/-- Rows 93008 to 93015. -/
theorem rows106 : run test 93008 8 = true := by decide +kernel
/-- Rows 93016 to 93023. -/
theorem rows107 : run test 93016 8 = true := by decide +kernel
/-- Rows 93024 to 93031. -/
theorem rows108 : run test 93024 8 = true := by decide +kernel
/-- Rows 93032 to 93039. -/
theorem rows109 : run test 93032 8 = true := by decide +kernel
/-- Rows 93040 to 93047. -/
theorem rows110 : run test 93040 8 = true := by decide +kernel
/-- Rows 93048 to 93055. -/
theorem rows111 : run test 93048 8 = true := by decide +kernel
/-- Rows 93056 to 93063. -/
theorem rows112 : run test 93056 8 = true := by decide +kernel
/-- Rows 93064 to 93071. -/
theorem rows113 : run test 93064 8 = true := by decide +kernel
/-- Rows 93072 to 93079. -/
theorem rows114 : run test 93072 8 = true := by decide +kernel
/-- Rows 93080 to 93087. -/
theorem rows115 : run test 93080 8 = true := by decide +kernel
/-- Rows 93088 to 93095. -/
theorem rows116 : run test 93088 8 = true := by decide +kernel
/-- Rows 93096 to 93103. -/
theorem rows117 : run test 93096 8 = true := by decide +kernel
/-- Rows 93104 to 93111. -/
theorem rows118 : run test 93104 8 = true := by decide +kernel
/-- Rows 93112 to 93119. -/
theorem rows119 : run test 93112 8 = true := by decide +kernel
/-- Rows 93120 to 93127. -/
theorem rows120 : run test 93120 8 = true := by decide +kernel
/-- Rows 93128 to 93135. -/
theorem rows121 : run test 93128 8 = true := by decide +kernel
/-- Rows 93136 to 93143. -/
theorem rows122 : run test 93136 8 = true := by decide +kernel
/-- Rows 93144 to 93151. -/
theorem rows123 : run test 93144 8 = true := by decide +kernel
/-- Rows 93152 to 93159. -/
theorem rows124 : run test 93152 8 = true := by decide +kernel
/-- Rows 93160 to 93167. -/
theorem rows125 : run test 93160 8 = true := by decide +kernel
/-- Rows 93168 to 93175. -/
theorem rows126 : run test 93168 8 = true := by decide +kernel
/-- Rows 93176 to 93183. -/
theorem rows127 : run test 93176 8 = true := by decide +kernel

/-- Rows 92160 to 92287 pass. -/
theorem upto0016 : Upto test 92160 128 :=
  Upto.nil (p := test) (a := 92160) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 92160 to 92415 pass. -/
theorem upto0032 : Upto test 92160 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 92160 to 92543 pass. -/
theorem upto0048 : Upto test 92160 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 92160 to 92671 pass. -/
theorem upto0064 : Upto test 92160 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 92160 to 92799 pass. -/
theorem upto0080 : Upto test 92160 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 92160 to 92927 pass. -/
theorem upto0096 : Upto test 92160 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 92160 to 93055 pass. -/
theorem upto0112 : Upto test 92160 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 92160 to 93183 pass. -/
theorem rows : Upto test 92160 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part090
