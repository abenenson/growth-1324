import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part059
import Growth1324.Upper.Data.Rows.Outputs.Part060
import Growth1324.Upper.Data.Rows.Outputs.Part063
import Growth1324.Upper.Data.Rows.Outputs.Part064
import Growth1324.Upper.Data.Rows.Outputs.Part065
import Growth1324.Upper.Data.Rows.Outputs.Part066
import Growth1324.Upper.Data.Rows.Outputs.Part067

/-! Rows 97280 to 98303 of the row test, window 95 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part095` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part095
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[350,351,352,353,354,364,365,366,367,368,369,370,372,373,375,376,378,
    379,380,381,382,383],[95],[43,44,45,46,47,48],[4618,4619,4620,4621,4622,4623,4624,4625,4626,4627,4628,4629,4630,
    4631,4632,4633,4634,4635,4636,4637,4638,4639,4640,4641,4642,4643,4644,4645,4646,4647,4648,4649,4650,4651,4652,
    4653,4654,4655,4656,4657,4658,4659,4660,4661,4662,4663,4664,4665,4666,4667,4668,4671,4672,4673,4674,4675,4676,
    4677,4678,4679,4680,4681,4682,4683,4684,4685,4686,4687,4688,4689,4690,4691,4692,4693,4694,4695,4696,4697,4698,
    4699,4700,4701,4702,4703,4704,4705,4706,4707,4708,4709,4710,4711,4712,4713,4714,4715,4716,4717,4718,4719,4720,
    4721,4722,4723,4724,4725,4726,4727,4728,4960,4961,4962,4963,4964,4965,4966,4967,4971,4975,4976,4977,4978,4980,
    4981,4982,4983,4984,4985,4986,4987,4988,4989,4990,4991,4992,4993,4994,4995,4996,4997,4998,4999,5000,5001,5002,
    5003,5004,5005,5006,5007,5008,5009,5010,5011,5012,5013,5014,5015,5016,5017,5018,5019,5020,5021,5022,5023,5024,
    5025,5026,5027,5028,5029,5030,5031,5032,5033,5034,5035,5036,5037,5038,5039,5040,5041,5042,5043,5044,5045,5046,
    5047,5048,5049,5050,5051,5052,5053,5054,5055,5056,5057,5058,5059,5060,5061,5062,5063,5064,5065,5066,5067,5068,
    5069,5070,5071,5072,5073,5074,5075,5076,5077,5078,5079,5080,5081,5082,5083,5084,5085,5086,5087,5088,5089,5090,
    5091,5092,5093,5108,5115,5122,5129,5136,5143,5144,5150,5156,5162,5169,5175,5176,5177,5178,5179,5180,5181,5182,
    5183,5184,5185,5186,5187,5188,5189,5190,5191,5192,5193,5194,5195,5196,5197,5198,5199,5200,5201,5202,5203,5204,
    5205,5206,5207,5208,5209,5210,5211,5212,5213,5214,5215,5216,5217,5218,5219,5220,5221,5222,5223,5224,5225,5226,
    5227,5228,5229,5230,5231,5232,5233,5234,5235,5236,5237,5238,5239,5240,5241,5242,5243,5244,5245,5246,5247,5248,
    5249,5250],[44,45,46,47,48],[409,410,411,429,430,431,432],[7,8],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 369 (.fork 364 (.fork 352 (.fork 351 (.fork 350 (.one 350 Edges.chunk00350) (.one 351
    Edges.chunk00351)) (.one 352 Edges.chunk00352)) (.fork 354 (.fork 353 (.one 353 Edges.chunk00353) (.one 354
    Edges.chunk00354)) (.one 364 Edges.chunk00364))) (.fork 367 (.fork 366 (.fork 365 (.one 365 Edges.chunk00365)
    (.one 366 Edges.chunk00366)) (.one 367 Edges.chunk00367)) (.fork 368 (.one 368 Edges.chunk00368) (.one 369
    Edges.chunk00369)))) (.fork 378 (.fork 373 (.fork 372 (.fork 370 (.one 370 Edges.chunk00370) (.one 372
    Edges.chunk00372)) (.one 373 Edges.chunk00373)) (.fork 376 (.fork 375 (.one 375 Edges.chunk00375) (.one 376
    Edges.chunk00376)) (.one 378 Edges.chunk00378))) (.fork 381 (.fork 380 (.fork 379 (.one 379 Edges.chunk00379)
    (.one 380 Edges.chunk00380)) (.one 381 Edges.chunk00381)) (.fork 382 (.one 382 Edges.chunk00382) (.one 383
    Edges.chunk00383)))))
  gauge := ChunkTree.get (.one 95 Gauges.chunk00095)
  start := ChunkTree.get (.fork 45 (.fork 44 (.fork 43 (.one 43 OutputStarts.chunk00043) (.one 44
    OutputStarts.chunk00044)) (.one 45 OutputStarts.chunk00045)) (.fork 47 (.fork 46 (.one 46
    OutputStarts.chunk00046) (.one 47 OutputStarts.chunk00047)) (.one 48 OutputStarts.chunk00048)))
  out := ChunkTree.get (.fork 5019 (.fork 4700 (.fork 4658 (.fork 4638 (.fork 4628 (.fork 4623 (.fork 4620
    (.fork 4619 (.fork 4618 (.one 4618 Outputs.chunk04618) (.one 4619 Outputs.chunk04619)) (.one 4620
    Outputs.chunk04620)) (.fork 4622 (.fork 4621 (.one 4621 Outputs.chunk04621) (.one 4622 Outputs.chunk04622))
    (.one 4623 Outputs.chunk04623))) (.fork 4626 (.fork 4625 (.fork 4624 (.one 4624 Outputs.chunk04624) (.one 4625
    Outputs.chunk04625)) (.one 4626 Outputs.chunk04626)) (.fork 4627 (.one 4627 Outputs.chunk04627) (.one 4628
    Outputs.chunk04628)))) (.fork 4633 (.fork 4631 (.fork 4630 (.fork 4629 (.one 4629 Outputs.chunk04629) (.one 4630
    Outputs.chunk04630)) (.one 4631 Outputs.chunk04631)) (.fork 4632 (.one 4632 Outputs.chunk04632) (.one 4633
    Outputs.chunk04633))) (.fork 4636 (.fork 4635 (.fork 4634 (.one 4634 Outputs.chunk04634) (.one 4635
    Outputs.chunk04635)) (.one 4636 Outputs.chunk04636)) (.fork 4637 (.one 4637 Outputs.chunk04637) (.one 4638
    Outputs.chunk04638))))) (.fork 4648 (.fork 4643 (.fork 4641 (.fork 4640 (.fork 4639 (.one 4639
    Outputs.chunk04639) (.one 4640 Outputs.chunk04640)) (.one 4641 Outputs.chunk04641)) (.fork 4642 (.one 4642
    Outputs.chunk04642) (.one 4643 Outputs.chunk04643))) (.fork 4646 (.fork 4645 (.fork 4644 (.one 4644
    Outputs.chunk04644) (.one 4645 Outputs.chunk04645)) (.one 4646 Outputs.chunk04646)) (.fork 4647 (.one 4647
    Outputs.chunk04647) (.one 4648 Outputs.chunk04648)))) (.fork 4653 (.fork 4651 (.fork 4650 (.fork 4649 (.one 4649
    Outputs.chunk04649) (.one 4650 Outputs.chunk04650)) (.one 4651 Outputs.chunk04651)) (.fork 4652 (.one 4652
    Outputs.chunk04652) (.one 4653 Outputs.chunk04653))) (.fork 4656 (.fork 4655 (.fork 4654 (.one 4654
    Outputs.chunk04654) (.one 4655 Outputs.chunk04655)) (.one 4656 Outputs.chunk04656)) (.fork 4657 (.one 4657
    Outputs.chunk04657) (.one 4658 Outputs.chunk04658)))))) (.fork 4680 (.fork 4668 (.fork 4663 (.fork 4661
    (.fork 4660 (.fork 4659 (.one 4659 Outputs.chunk04659) (.one 4660 Outputs.chunk04660)) (.one 4661
    Outputs.chunk04661)) (.fork 4662 (.one 4662 Outputs.chunk04662) (.one 4663 Outputs.chunk04663))) (.fork 4666
    (.fork 4665 (.fork 4664 (.one 4664 Outputs.chunk04664) (.one 4665 Outputs.chunk04665)) (.one 4666
    Outputs.chunk04666)) (.fork 4667 (.one 4667 Outputs.chunk04667) (.one 4668 Outputs.chunk04668)))) (.fork 4675
    (.fork 4673 (.fork 4672 (.fork 4671 (.one 4671 Outputs.chunk04671) (.one 4672 Outputs.chunk04672)) (.one 4673
    Outputs.chunk04673)) (.fork 4674 (.one 4674 Outputs.chunk04674) (.one 4675 Outputs.chunk04675))) (.fork 4678
    (.fork 4677 (.fork 4676 (.one 4676 Outputs.chunk04676) (.one 4677 Outputs.chunk04677)) (.one 4678
    Outputs.chunk04678)) (.fork 4679 (.one 4679 Outputs.chunk04679) (.one 4680 Outputs.chunk04680))))) (.fork 4690
    (.fork 4685 (.fork 4683 (.fork 4682 (.fork 4681 (.one 4681 Outputs.chunk04681) (.one 4682 Outputs.chunk04682))
    (.one 4683 Outputs.chunk04683)) (.fork 4684 (.one 4684 Outputs.chunk04684) (.one 4685 Outputs.chunk04685)))
    (.fork 4688 (.fork 4687 (.fork 4686 (.one 4686 Outputs.chunk04686) (.one 4687 Outputs.chunk04687)) (.one 4688
    Outputs.chunk04688)) (.fork 4689 (.one 4689 Outputs.chunk04689) (.one 4690 Outputs.chunk04690)))) (.fork 4695
    (.fork 4693 (.fork 4692 (.fork 4691 (.one 4691 Outputs.chunk04691) (.one 4692 Outputs.chunk04692)) (.one 4693
    Outputs.chunk04693)) (.fork 4694 (.one 4694 Outputs.chunk04694) (.one 4695 Outputs.chunk04695))) (.fork 4698
    (.fork 4697 (.fork 4696 (.one 4696 Outputs.chunk04696) (.one 4697 Outputs.chunk04697)) (.one 4698
    Outputs.chunk04698)) (.fork 4699 (.one 4699 Outputs.chunk04699) (.one 4700 Outputs.chunk04700))))))) (.fork 4978
    (.fork 4721 (.fork 4711 (.fork 4706 (.fork 4703 (.fork 4702 (.fork 4701 (.one 4701 Outputs.chunk04701) (.one 4702
    Outputs.chunk04702)) (.one 4703 Outputs.chunk04703)) (.fork 4705 (.fork 4704 (.one 4704 Outputs.chunk04704)
    (.one 4705 Outputs.chunk04705)) (.one 4706 Outputs.chunk04706))) (.fork 4709 (.fork 4708 (.fork 4707 (.one 4707
    Outputs.chunk04707) (.one 4708 Outputs.chunk04708)) (.one 4709 Outputs.chunk04709)) (.fork 4710 (.one 4710
    Outputs.chunk04710) (.one 4711 Outputs.chunk04711)))) (.fork 4716 (.fork 4714 (.fork 4713 (.fork 4712 (.one 4712
    Outputs.chunk04712) (.one 4713 Outputs.chunk04713)) (.one 4714 Outputs.chunk04714)) (.fork 4715 (.one 4715
    Outputs.chunk04715) (.one 4716 Outputs.chunk04716))) (.fork 4719 (.fork 4718 (.fork 4717 (.one 4717
    Outputs.chunk04717) (.one 4718 Outputs.chunk04718)) (.one 4719 Outputs.chunk04719)) (.fork 4720 (.one 4720
    Outputs.chunk04720) (.one 4721 Outputs.chunk04721))))) (.fork 4962 (.fork 4726 (.fork 4724 (.fork 4723
    (.fork 4722 (.one 4722 Outputs.chunk04722) (.one 4723 Outputs.chunk04723)) (.one 4724 Outputs.chunk04724))
    (.fork 4725 (.one 4725 Outputs.chunk04725) (.one 4726 Outputs.chunk04726))) (.fork 4960 (.fork 4728 (.fork 4727
    (.one 4727 Outputs.chunk04727) (.one 4728 Outputs.chunk04728)) (.one 4960 Outputs.chunk04960)) (.fork 4961
    (.one 4961 Outputs.chunk04961) (.one 4962 Outputs.chunk04962)))) (.fork 4967 (.fork 4965 (.fork 4964 (.fork 4963
    (.one 4963 Outputs.chunk04963) (.one 4964 Outputs.chunk04964)) (.one 4965 Outputs.chunk04965)) (.fork 4966
    (.one 4966 Outputs.chunk04966) (.one 4967 Outputs.chunk04967))) (.fork 4976 (.fork 4975 (.fork 4971 (.one 4971
    Outputs.chunk04971) (.one 4975 Outputs.chunk04975)) (.one 4976 Outputs.chunk04976)) (.fork 4977 (.one 4977
    Outputs.chunk04977) (.one 4978 Outputs.chunk04978)))))) (.fork 4999 (.fork 4989 (.fork 4984 (.fork 4982
    (.fork 4981 (.fork 4980 (.one 4980 Outputs.chunk04980) (.one 4981 Outputs.chunk04981)) (.one 4982
    Outputs.chunk04982)) (.fork 4983 (.one 4983 Outputs.chunk04983) (.one 4984 Outputs.chunk04984))) (.fork 4987
    (.fork 4986 (.fork 4985 (.one 4985 Outputs.chunk04985) (.one 4986 Outputs.chunk04986)) (.one 4987
    Outputs.chunk04987)) (.fork 4988 (.one 4988 Outputs.chunk04988) (.one 4989 Outputs.chunk04989)))) (.fork 4994
    (.fork 4992 (.fork 4991 (.fork 4990 (.one 4990 Outputs.chunk04990) (.one 4991 Outputs.chunk04991)) (.one 4992
    Outputs.chunk04992)) (.fork 4993 (.one 4993 Outputs.chunk04993) (.one 4994 Outputs.chunk04994))) (.fork 4997
    (.fork 4996 (.fork 4995 (.one 4995 Outputs.chunk04995) (.one 4996 Outputs.chunk04996)) (.one 4997
    Outputs.chunk04997)) (.fork 4998 (.one 4998 Outputs.chunk04998) (.one 4999 Outputs.chunk04999))))) (.fork 5009
    (.fork 5004 (.fork 5002 (.fork 5001 (.fork 5000 (.one 5000 Outputs.chunk05000) (.one 5001 Outputs.chunk05001))
    (.one 5002 Outputs.chunk05002)) (.fork 5003 (.one 5003 Outputs.chunk05003) (.one 5004 Outputs.chunk05004)))
    (.fork 5007 (.fork 5006 (.fork 5005 (.one 5005 Outputs.chunk05005) (.one 5006 Outputs.chunk05006)) (.one 5007
    Outputs.chunk05007)) (.fork 5008 (.one 5008 Outputs.chunk05008) (.one 5009 Outputs.chunk05009)))) (.fork 5014
    (.fork 5012 (.fork 5011 (.fork 5010 (.one 5010 Outputs.chunk05010) (.one 5011 Outputs.chunk05011)) (.one 5012
    Outputs.chunk05012)) (.fork 5013 (.one 5013 Outputs.chunk05013) (.one 5014 Outputs.chunk05014))) (.fork 5017
    (.fork 5016 (.fork 5015 (.one 5015 Outputs.chunk05015) (.one 5016 Outputs.chunk05016)) (.one 5017
    Outputs.chunk05017)) (.fork 5018 (.one 5018 Outputs.chunk05018) (.one 5019 Outputs.chunk05019)))))))) (.fork 5144
    (.fork 5060 (.fork 5040 (.fork 5030 (.fork 5025 (.fork 5022 (.fork 5021 (.fork 5020 (.one 5020
    Outputs.chunk05020) (.one 5021 Outputs.chunk05021)) (.one 5022 Outputs.chunk05022)) (.fork 5024 (.fork 5023
    (.one 5023 Outputs.chunk05023) (.one 5024 Outputs.chunk05024)) (.one 5025 Outputs.chunk05025))) (.fork 5028
    (.fork 5027 (.fork 5026 (.one 5026 Outputs.chunk05026) (.one 5027 Outputs.chunk05027)) (.one 5028
    Outputs.chunk05028)) (.fork 5029 (.one 5029 Outputs.chunk05029) (.one 5030 Outputs.chunk05030)))) (.fork 5035
    (.fork 5033 (.fork 5032 (.fork 5031 (.one 5031 Outputs.chunk05031) (.one 5032 Outputs.chunk05032)) (.one 5033
    Outputs.chunk05033)) (.fork 5034 (.one 5034 Outputs.chunk05034) (.one 5035 Outputs.chunk05035))) (.fork 5038
    (.fork 5037 (.fork 5036 (.one 5036 Outputs.chunk05036) (.one 5037 Outputs.chunk05037)) (.one 5038
    Outputs.chunk05038)) (.fork 5039 (.one 5039 Outputs.chunk05039) (.one 5040 Outputs.chunk05040))))) (.fork 5050
    (.fork 5045 (.fork 5043 (.fork 5042 (.fork 5041 (.one 5041 Outputs.chunk05041) (.one 5042 Outputs.chunk05042))
    (.one 5043 Outputs.chunk05043)) (.fork 5044 (.one 5044 Outputs.chunk05044) (.one 5045 Outputs.chunk05045)))
    (.fork 5048 (.fork 5047 (.fork 5046 (.one 5046 Outputs.chunk05046) (.one 5047 Outputs.chunk05047)) (.one 5048
    Outputs.chunk05048)) (.fork 5049 (.one 5049 Outputs.chunk05049) (.one 5050 Outputs.chunk05050)))) (.fork 5055
    (.fork 5053 (.fork 5052 (.fork 5051 (.one 5051 Outputs.chunk05051) (.one 5052 Outputs.chunk05052)) (.one 5053
    Outputs.chunk05053)) (.fork 5054 (.one 5054 Outputs.chunk05054) (.one 5055 Outputs.chunk05055))) (.fork 5058
    (.fork 5057 (.fork 5056 (.one 5056 Outputs.chunk05056) (.one 5057 Outputs.chunk05057)) (.one 5058
    Outputs.chunk05058)) (.fork 5059 (.one 5059 Outputs.chunk05059) (.one 5060 Outputs.chunk05060)))))) (.fork 5080
    (.fork 5070 (.fork 5065 (.fork 5063 (.fork 5062 (.fork 5061 (.one 5061 Outputs.chunk05061) (.one 5062
    Outputs.chunk05062)) (.one 5063 Outputs.chunk05063)) (.fork 5064 (.one 5064 Outputs.chunk05064) (.one 5065
    Outputs.chunk05065))) (.fork 5068 (.fork 5067 (.fork 5066 (.one 5066 Outputs.chunk05066) (.one 5067
    Outputs.chunk05067)) (.one 5068 Outputs.chunk05068)) (.fork 5069 (.one 5069 Outputs.chunk05069) (.one 5070
    Outputs.chunk05070)))) (.fork 5075 (.fork 5073 (.fork 5072 (.fork 5071 (.one 5071 Outputs.chunk05071) (.one 5072
    Outputs.chunk05072)) (.one 5073 Outputs.chunk05073)) (.fork 5074 (.one 5074 Outputs.chunk05074) (.one 5075
    Outputs.chunk05075))) (.fork 5078 (.fork 5077 (.fork 5076 (.one 5076 Outputs.chunk05076) (.one 5077
    Outputs.chunk05077)) (.one 5078 Outputs.chunk05078)) (.fork 5079 (.one 5079 Outputs.chunk05079) (.one 5080
    Outputs.chunk05080))))) (.fork 5090 (.fork 5085 (.fork 5083 (.fork 5082 (.fork 5081 (.one 5081
    Outputs.chunk05081) (.one 5082 Outputs.chunk05082)) (.one 5083 Outputs.chunk05083)) (.fork 5084 (.one 5084
    Outputs.chunk05084) (.one 5085 Outputs.chunk05085))) (.fork 5088 (.fork 5087 (.fork 5086 (.one 5086
    Outputs.chunk05086) (.one 5087 Outputs.chunk05087)) (.one 5088 Outputs.chunk05088)) (.fork 5089 (.one 5089
    Outputs.chunk05089) (.one 5090 Outputs.chunk05090)))) (.fork 5115 (.fork 5093 (.fork 5092 (.fork 5091 (.one 5091
    Outputs.chunk05091) (.one 5092 Outputs.chunk05092)) (.one 5093 Outputs.chunk05093)) (.fork 5108 (.one 5108
    Outputs.chunk05108) (.one 5115 Outputs.chunk05115))) (.fork 5136 (.fork 5129 (.fork 5122 (.one 5122
    Outputs.chunk05122) (.one 5129 Outputs.chunk05129)) (.one 5136 Outputs.chunk05136)) (.fork 5143 (.one 5143
    Outputs.chunk05143) (.one 5144 Outputs.chunk05144))))))) (.fork 5210 (.fork 5190 (.fork 5180 (.fork 5175
    (.fork 5162 (.fork 5156 (.fork 5150 (.one 5150 Outputs.chunk05150) (.one 5156 Outputs.chunk05156)) (.one 5162
    Outputs.chunk05162)) (.fork 5169 (.one 5169 Outputs.chunk05169) (.one 5175 Outputs.chunk05175))) (.fork 5178
    (.fork 5177 (.fork 5176 (.one 5176 Outputs.chunk05176) (.one 5177 Outputs.chunk05177)) (.one 5178
    Outputs.chunk05178)) (.fork 5179 (.one 5179 Outputs.chunk05179) (.one 5180 Outputs.chunk05180)))) (.fork 5185
    (.fork 5183 (.fork 5182 (.fork 5181 (.one 5181 Outputs.chunk05181) (.one 5182 Outputs.chunk05182)) (.one 5183
    Outputs.chunk05183)) (.fork 5184 (.one 5184 Outputs.chunk05184) (.one 5185 Outputs.chunk05185))) (.fork 5188
    (.fork 5187 (.fork 5186 (.one 5186 Outputs.chunk05186) (.one 5187 Outputs.chunk05187)) (.one 5188
    Outputs.chunk05188)) (.fork 5189 (.one 5189 Outputs.chunk05189) (.one 5190 Outputs.chunk05190))))) (.fork 5200
    (.fork 5195 (.fork 5193 (.fork 5192 (.fork 5191 (.one 5191 Outputs.chunk05191) (.one 5192 Outputs.chunk05192))
    (.one 5193 Outputs.chunk05193)) (.fork 5194 (.one 5194 Outputs.chunk05194) (.one 5195 Outputs.chunk05195)))
    (.fork 5198 (.fork 5197 (.fork 5196 (.one 5196 Outputs.chunk05196) (.one 5197 Outputs.chunk05197)) (.one 5198
    Outputs.chunk05198)) (.fork 5199 (.one 5199 Outputs.chunk05199) (.one 5200 Outputs.chunk05200)))) (.fork 5205
    (.fork 5203 (.fork 5202 (.fork 5201 (.one 5201 Outputs.chunk05201) (.one 5202 Outputs.chunk05202)) (.one 5203
    Outputs.chunk05203)) (.fork 5204 (.one 5204 Outputs.chunk05204) (.one 5205 Outputs.chunk05205))) (.fork 5208
    (.fork 5207 (.fork 5206 (.one 5206 Outputs.chunk05206) (.one 5207 Outputs.chunk05207)) (.one 5208
    Outputs.chunk05208)) (.fork 5209 (.one 5209 Outputs.chunk05209) (.one 5210 Outputs.chunk05210)))))) (.fork 5230
    (.fork 5220 (.fork 5215 (.fork 5213 (.fork 5212 (.fork 5211 (.one 5211 Outputs.chunk05211) (.one 5212
    Outputs.chunk05212)) (.one 5213 Outputs.chunk05213)) (.fork 5214 (.one 5214 Outputs.chunk05214) (.one 5215
    Outputs.chunk05215))) (.fork 5218 (.fork 5217 (.fork 5216 (.one 5216 Outputs.chunk05216) (.one 5217
    Outputs.chunk05217)) (.one 5218 Outputs.chunk05218)) (.fork 5219 (.one 5219 Outputs.chunk05219) (.one 5220
    Outputs.chunk05220)))) (.fork 5225 (.fork 5223 (.fork 5222 (.fork 5221 (.one 5221 Outputs.chunk05221) (.one 5222
    Outputs.chunk05222)) (.one 5223 Outputs.chunk05223)) (.fork 5224 (.one 5224 Outputs.chunk05224) (.one 5225
    Outputs.chunk05225))) (.fork 5228 (.fork 5227 (.fork 5226 (.one 5226 Outputs.chunk05226) (.one 5227
    Outputs.chunk05227)) (.one 5228 Outputs.chunk05228)) (.fork 5229 (.one 5229 Outputs.chunk05229) (.one 5230
    Outputs.chunk05230))))) (.fork 5240 (.fork 5235 (.fork 5233 (.fork 5232 (.fork 5231 (.one 5231
    Outputs.chunk05231) (.one 5232 Outputs.chunk05232)) (.one 5233 Outputs.chunk05233)) (.fork 5234 (.one 5234
    Outputs.chunk05234) (.one 5235 Outputs.chunk05235))) (.fork 5238 (.fork 5237 (.fork 5236 (.one 5236
    Outputs.chunk05236) (.one 5237 Outputs.chunk05237)) (.one 5238 Outputs.chunk05238)) (.fork 5239 (.one 5239
    Outputs.chunk05239) (.one 5240 Outputs.chunk05240)))) (.fork 5245 (.fork 5243 (.fork 5242 (.fork 5241 (.one 5241
    Outputs.chunk05241) (.one 5242 Outputs.chunk05242)) (.one 5243 Outputs.chunk05243)) (.fork 5244 (.one 5244
    Outputs.chunk05244) (.one 5245 Outputs.chunk05245))) (.fork 5248 (.fork 5247 (.fork 5246 (.one 5246
    Outputs.chunk05246) (.one 5247 Outputs.chunk05247)) (.one 5248 Outputs.chunk05248)) (.fork 5249 (.one 5249
    Outputs.chunk05249) (.one 5250 Outputs.chunk05250)))))))))
  cstart := ChunkTree.get (.fork 46 (.fork 45 (.fork 44 (.one 44 CopyStarts.chunk00044) (.one 45
    CopyStarts.chunk00045)) (.one 46 CopyStarts.chunk00046)) (.fork 47 (.one 47 CopyStarts.chunk00047) (.one 48
    CopyStarts.chunk00048)))
  copy := ChunkTree.get (.fork 429 (.fork 410 (.fork 409 (.one 409 Copies.chunk00409) (.one 410 Copies.chunk00410))
    (.fork 411 (.one 411 Copies.chunk00411) (.one 429 Copies.chunk00429))) (.fork 431 (.fork 430 (.one 430
    Copies.chunk00430) (.one 431 Copies.chunk00431)) (.one 432 Copies.chunk00432)))
  label := ChunkTree.get (.fork 7 (.one 7 Labels.chunk00007) (.one 8 Labels.chunk00008))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 97280 to 97287. -/
theorem rows000 : run test 97280 8 = true := by decide +kernel
/-- Rows 97288 to 97295. -/
theorem rows001 : run test 97288 8 = true := by decide +kernel
/-- Rows 97296 to 97303. -/
theorem rows002 : run test 97296 8 = true := by decide +kernel
/-- Rows 97304 to 97311. -/
theorem rows003 : run test 97304 8 = true := by decide +kernel
/-- Rows 97312 to 97319. -/
theorem rows004 : run test 97312 8 = true := by decide +kernel
/-- Rows 97320 to 97327. -/
theorem rows005 : run test 97320 8 = true := by decide +kernel
/-- Rows 97328 to 97335. -/
theorem rows006 : run test 97328 8 = true := by decide +kernel
/-- Rows 97336 to 97343. -/
theorem rows007 : run test 97336 8 = true := by decide +kernel
/-- Rows 97344 to 97351. -/
theorem rows008 : run test 97344 8 = true := by decide +kernel
/-- Rows 97352 to 97359. -/
theorem rows009 : run test 97352 8 = true := by decide +kernel
/-- Rows 97360 to 97367. -/
theorem rows010 : run test 97360 8 = true := by decide +kernel
/-- Rows 97368 to 97375. -/
theorem rows011 : run test 97368 8 = true := by decide +kernel
/-- Rows 97376 to 97383. -/
theorem rows012 : run test 97376 8 = true := by decide +kernel
/-- Rows 97384 to 97391. -/
theorem rows013 : run test 97384 8 = true := by decide +kernel
/-- Rows 97392 to 97399. -/
theorem rows014 : run test 97392 8 = true := by decide +kernel
/-- Rows 97400 to 97407. -/
theorem rows015 : run test 97400 8 = true := by decide +kernel
/-- Rows 97408 to 97415. -/
theorem rows016 : run test 97408 8 = true := by decide +kernel
/-- Rows 97416 to 97423. -/
theorem rows017 : run test 97416 8 = true := by decide +kernel
/-- Rows 97424 to 97431. -/
theorem rows018 : run test 97424 8 = true := by decide +kernel
/-- Rows 97432 to 97439. -/
theorem rows019 : run test 97432 8 = true := by decide +kernel
/-- Rows 97440 to 97447. -/
theorem rows020 : run test 97440 8 = true := by decide +kernel
/-- Rows 97448 to 97455. -/
theorem rows021 : run test 97448 8 = true := by decide +kernel
/-- Rows 97456 to 97463. -/
theorem rows022 : run test 97456 8 = true := by decide +kernel
/-- Rows 97464 to 97471. -/
theorem rows023 : run test 97464 8 = true := by decide +kernel
/-- Rows 97472 to 97479. -/
theorem rows024 : run test 97472 8 = true := by decide +kernel
/-- Rows 97480 to 97487. -/
theorem rows025 : run test 97480 8 = true := by decide +kernel
/-- Rows 97488 to 97495. -/
theorem rows026 : run test 97488 8 = true := by decide +kernel
/-- Rows 97496 to 97503. -/
theorem rows027 : run test 97496 8 = true := by decide +kernel
/-- Rows 97504 to 97511. -/
theorem rows028 : run test 97504 8 = true := by decide +kernel
/-- Rows 97512 to 97519. -/
theorem rows029 : run test 97512 8 = true := by decide +kernel
/-- Rows 97520 to 97527. -/
theorem rows030 : run test 97520 8 = true := by decide +kernel
/-- Rows 97528 to 97535. -/
theorem rows031 : run test 97528 8 = true := by decide +kernel
/-- Rows 97536 to 97543. -/
theorem rows032 : run test 97536 8 = true := by decide +kernel
/-- Rows 97544 to 97551. -/
theorem rows033 : run test 97544 8 = true := by decide +kernel
/-- Rows 97552 to 97559. -/
theorem rows034 : run test 97552 8 = true := by decide +kernel
/-- Rows 97560 to 97567. -/
theorem rows035 : run test 97560 8 = true := by decide +kernel
/-- Rows 97568 to 97575. -/
theorem rows036 : run test 97568 8 = true := by decide +kernel
/-- Rows 97576 to 97583. -/
theorem rows037 : run test 97576 8 = true := by decide +kernel
/-- Rows 97584 to 97591. -/
theorem rows038 : run test 97584 8 = true := by decide +kernel
/-- Rows 97592 to 97599. -/
theorem rows039 : run test 97592 8 = true := by decide +kernel
/-- Rows 97600 to 97607. -/
theorem rows040 : run test 97600 8 = true := by decide +kernel
/-- Rows 97608 to 97615. -/
theorem rows041 : run test 97608 8 = true := by decide +kernel
/-- Rows 97616 to 97623. -/
theorem rows042 : run test 97616 8 = true := by decide +kernel
/-- Rows 97624 to 97631. -/
theorem rows043 : run test 97624 8 = true := by decide +kernel
/-- Rows 97632 to 97639. -/
theorem rows044 : run test 97632 8 = true := by decide +kernel
/-- Rows 97640 to 97647. -/
theorem rows045 : run test 97640 8 = true := by decide +kernel
/-- Rows 97648 to 97655. -/
theorem rows046 : run test 97648 8 = true := by decide +kernel
/-- Rows 97656 to 97663. -/
theorem rows047 : run test 97656 8 = true := by decide +kernel
/-- Rows 97664 to 97671. -/
theorem rows048 : run test 97664 8 = true := by decide +kernel
/-- Rows 97672 to 97679. -/
theorem rows049 : run test 97672 8 = true := by decide +kernel
/-- Rows 97680 to 97687. -/
theorem rows050 : run test 97680 8 = true := by decide +kernel
/-- Rows 97688 to 97695. -/
theorem rows051 : run test 97688 8 = true := by decide +kernel
/-- Rows 97696 to 97703. -/
theorem rows052 : run test 97696 8 = true := by decide +kernel
/-- Rows 97704 to 97711. -/
theorem rows053 : run test 97704 8 = true := by decide +kernel
/-- Rows 97712 to 97719. -/
theorem rows054 : run test 97712 8 = true := by decide +kernel
/-- Rows 97720 to 97727. -/
theorem rows055 : run test 97720 8 = true := by decide +kernel
/-- Rows 97728 to 97735. -/
theorem rows056 : run test 97728 8 = true := by decide +kernel
/-- Rows 97736 to 97743. -/
theorem rows057 : run test 97736 8 = true := by decide +kernel
/-- Rows 97744 to 97751. -/
theorem rows058 : run test 97744 8 = true := by decide +kernel
/-- Rows 97752 to 97759. -/
theorem rows059 : run test 97752 8 = true := by decide +kernel
/-- Rows 97760 to 97767. -/
theorem rows060 : run test 97760 8 = true := by decide +kernel
/-- Rows 97768 to 97775. -/
theorem rows061 : run test 97768 8 = true := by decide +kernel
/-- Rows 97776 to 97783. -/
theorem rows062 : run test 97776 8 = true := by decide +kernel
/-- Rows 97784 to 97791. -/
theorem rows063 : run test 97784 8 = true := by decide +kernel
/-- Rows 97792 to 97799. -/
theorem rows064 : run test 97792 8 = true := by decide +kernel
/-- Rows 97800 to 97807. -/
theorem rows065 : run test 97800 8 = true := by decide +kernel
/-- Rows 97808 to 97815. -/
theorem rows066 : run test 97808 8 = true := by decide +kernel
/-- Rows 97816 to 97823. -/
theorem rows067 : run test 97816 8 = true := by decide +kernel
/-- Rows 97824 to 97831. -/
theorem rows068 : run test 97824 8 = true := by decide +kernel
/-- Rows 97832 to 97839. -/
theorem rows069 : run test 97832 8 = true := by decide +kernel
/-- Rows 97840 to 97847. -/
theorem rows070 : run test 97840 8 = true := by decide +kernel
/-- Rows 97848 to 97855. -/
theorem rows071 : run test 97848 8 = true := by decide +kernel
/-- Rows 97856 to 97863. -/
theorem rows072 : run test 97856 8 = true := by decide +kernel
/-- Rows 97864 to 97871. -/
theorem rows073 : run test 97864 8 = true := by decide +kernel
/-- Rows 97872 to 97879. -/
theorem rows074 : run test 97872 8 = true := by decide +kernel
/-- Rows 97880 to 97887. -/
theorem rows075 : run test 97880 8 = true := by decide +kernel
/-- Rows 97888 to 97895. -/
theorem rows076 : run test 97888 8 = true := by decide +kernel
/-- Rows 97896 to 97903. -/
theorem rows077 : run test 97896 8 = true := by decide +kernel
/-- Rows 97904 to 97911. -/
theorem rows078 : run test 97904 8 = true := by decide +kernel
/-- Rows 97912 to 97919. -/
theorem rows079 : run test 97912 8 = true := by decide +kernel
/-- Rows 97920 to 97927. -/
theorem rows080 : run test 97920 8 = true := by decide +kernel
/-- Rows 97928 to 97935. -/
theorem rows081 : run test 97928 8 = true := by decide +kernel
/-- Rows 97936 to 97943. -/
theorem rows082 : run test 97936 8 = true := by decide +kernel
/-- Rows 97944 to 97951. -/
theorem rows083 : run test 97944 8 = true := by decide +kernel
/-- Rows 97952 to 97959. -/
theorem rows084 : run test 97952 8 = true := by decide +kernel
/-- Rows 97960 to 97967. -/
theorem rows085 : run test 97960 8 = true := by decide +kernel
/-- Rows 97968 to 97975. -/
theorem rows086 : run test 97968 8 = true := by decide +kernel
/-- Rows 97976 to 97983. -/
theorem rows087 : run test 97976 8 = true := by decide +kernel
/-- Rows 97984 to 97991. -/
theorem rows088 : run test 97984 8 = true := by decide +kernel
/-- Rows 97992 to 97999. -/
theorem rows089 : run test 97992 8 = true := by decide +kernel
/-- Rows 98000 to 98007. -/
theorem rows090 : run test 98000 8 = true := by decide +kernel
/-- Rows 98008 to 98015. -/
theorem rows091 : run test 98008 8 = true := by decide +kernel
/-- Rows 98016 to 98023. -/
theorem rows092 : run test 98016 8 = true := by decide +kernel
/-- Rows 98024 to 98031. -/
theorem rows093 : run test 98024 8 = true := by decide +kernel
/-- Rows 98032 to 98039. -/
theorem rows094 : run test 98032 8 = true := by decide +kernel
/-- Rows 98040 to 98047. -/
theorem rows095 : run test 98040 8 = true := by decide +kernel
/-- Rows 98048 to 98055. -/
theorem rows096 : run test 98048 8 = true := by decide +kernel
/-- Rows 98056 to 98063. -/
theorem rows097 : run test 98056 8 = true := by decide +kernel
/-- Rows 98064 to 98071. -/
theorem rows098 : run test 98064 8 = true := by decide +kernel
/-- Rows 98072 to 98079. -/
theorem rows099 : run test 98072 8 = true := by decide +kernel
/-- Rows 98080 to 98087. -/
theorem rows100 : run test 98080 8 = true := by decide +kernel
/-- Rows 98088 to 98095. -/
theorem rows101 : run test 98088 8 = true := by decide +kernel
/-- Rows 98096 to 98103. -/
theorem rows102 : run test 98096 8 = true := by decide +kernel
/-- Rows 98104 to 98111. -/
theorem rows103 : run test 98104 8 = true := by decide +kernel
/-- Rows 98112 to 98119. -/
theorem rows104 : run test 98112 8 = true := by decide +kernel
/-- Rows 98120 to 98127. -/
theorem rows105 : run test 98120 8 = true := by decide +kernel
/-- Rows 98128 to 98135. -/
theorem rows106 : run test 98128 8 = true := by decide +kernel
/-- Rows 98136 to 98143. -/
theorem rows107 : run test 98136 8 = true := by decide +kernel
/-- Rows 98144 to 98151. -/
theorem rows108 : run test 98144 8 = true := by decide +kernel
/-- Rows 98152 to 98159. -/
theorem rows109 : run test 98152 8 = true := by decide +kernel
/-- Rows 98160 to 98167. -/
theorem rows110 : run test 98160 8 = true := by decide +kernel
/-- Rows 98168 to 98175. -/
theorem rows111 : run test 98168 8 = true := by decide +kernel
/-- Rows 98176 to 98183. -/
theorem rows112 : run test 98176 8 = true := by decide +kernel
/-- Rows 98184 to 98191. -/
theorem rows113 : run test 98184 8 = true := by decide +kernel
/-- Rows 98192 to 98199. -/
theorem rows114 : run test 98192 8 = true := by decide +kernel
/-- Rows 98200 to 98207. -/
theorem rows115 : run test 98200 8 = true := by decide +kernel
/-- Rows 98208 to 98215. -/
theorem rows116 : run test 98208 8 = true := by decide +kernel
/-- Rows 98216 to 98223. -/
theorem rows117 : run test 98216 8 = true := by decide +kernel
/-- Rows 98224 to 98231. -/
theorem rows118 : run test 98224 8 = true := by decide +kernel
/-- Rows 98232 to 98239. -/
theorem rows119 : run test 98232 8 = true := by decide +kernel
/-- Rows 98240 to 98247. -/
theorem rows120 : run test 98240 8 = true := by decide +kernel
/-- Rows 98248 to 98255. -/
theorem rows121 : run test 98248 8 = true := by decide +kernel
/-- Rows 98256 to 98263. -/
theorem rows122 : run test 98256 8 = true := by decide +kernel
/-- Rows 98264 to 98271. -/
theorem rows123 : run test 98264 8 = true := by decide +kernel
/-- Rows 98272 to 98279. -/
theorem rows124 : run test 98272 8 = true := by decide +kernel
/-- Rows 98280 to 98287. -/
theorem rows125 : run test 98280 8 = true := by decide +kernel
/-- Rows 98288 to 98295. -/
theorem rows126 : run test 98288 8 = true := by decide +kernel
/-- Rows 98296 to 98303. -/
theorem rows127 : run test 98296 8 = true := by decide +kernel

/-- Rows 97280 to 97407 pass. -/
theorem upto0016 : Upto test 97280 128 :=
  Upto.nil (p := test) (a := 97280) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 97280 to 97535 pass. -/
theorem upto0032 : Upto test 97280 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 97280 to 97663 pass. -/
theorem upto0048 : Upto test 97280 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 97280 to 97791 pass. -/
theorem upto0064 : Upto test 97280 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 97280 to 97919 pass. -/
theorem upto0080 : Upto test 97280 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 97280 to 98047 pass. -/
theorem upto0096 : Upto test 97280 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 97280 to 98175 pass. -/
theorem upto0112 : Upto test 97280 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 97280 to 98303 pass. -/
theorem rows : Upto test 97280 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part095
