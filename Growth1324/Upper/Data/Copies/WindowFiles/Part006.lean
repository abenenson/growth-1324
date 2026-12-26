import Growth1324.Upper.Data.Copies.Windows.Part005
import Growth1324.Upper.Data.Copies.Windows.Part006
import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Check.Rows.Decode.RowDecoder

/-! The record files of the copy windows 25 to 26. A chunk that a window does not read is blank there, and
`partNN` lists the chunks with real records. -/
namespace SharedRead.Family
open PayTab (Tab)
open PacketJoin (fileOf mapsFile)
open WindowRaw
noncomputable section

def edge25 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00400) (.leaf edge00401)) (.node (.leaf edge00402) (.leaf edge00403))) (.node (.node (.leaf edge00404) (.leaf edge00405)) (.node (.leaf edge00406) (.leaf edge00407)))) (.node (.node (.node (.leaf edge00408) (.leaf edge00409)) (.node (.leaf edge00410) (.leaf edge00411))) (.node (.node (.leaf edge00412) (.leaf edge00413)) (.node (.leaf edge00414) (.leaf edge00415)))))) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0)

def start25 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf start00050) (.leaf start00051))) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0)

def cstart25 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf cstart00050) (.leaf cstart00051))) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0)

def out25 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out05430) (.leaf out05431)))) (.node (.node (.node (.leaf out05432) (.leaf 0)) (.node (.leaf out05434) (.leaf 0))) (.node (.node (.leaf out05436) (.leaf 0)) (.leaf 0)))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf out05441)) (.node (.leaf out05442) (.leaf out05443))) (.node (.node (.leaf out05444) (.leaf out05445)) (.node (.leaf out05446) (.leaf out05447)))) (.node (.node (.node (.leaf out05448) (.leaf out05449)) (.node (.leaf out05450) (.leaf out05451))) (.node (.node (.leaf out05452) (.leaf 0)) (.node (.leaf out05454) (.leaf out05455))))) (.node (.node (.node (.node (.leaf out05456) (.leaf out05457)) (.node (.leaf out05458) (.leaf out05459))) (.node (.node (.leaf out05460) (.leaf out05461)) (.node (.leaf out05462) (.leaf 0)))) (.node (.node (.node (.leaf out05464) (.leaf out05465)) (.node (.leaf out05466) (.leaf out05467))) (.node (.node (.leaf out05468) (.leaf out05469)) (.node (.leaf out05470) (.leaf out05471)))))) (.node (.node (.node (.node (.node (.leaf out05472) (.leaf out05473)) (.node (.leaf out05474) (.leaf out05475))) (.node (.node (.leaf out05476) (.leaf out05477)) (.node (.leaf out05478) (.leaf out05479)))) (.node (.node (.node (.leaf out05480) (.leaf 0)) (.leaf 0)) (.node (.node (.leaf 0) (.leaf out05485)) (.node (.leaf out05486) (.leaf out05487))))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out05495)))) (.node (.node (.node (.leaf 0) (.leaf out05497)) (.node (.leaf out05498) (.leaf out05499))) (.node (.node (.leaf out05500) (.leaf out05501)) (.node (.leaf out05502) (.leaf out05503)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf out05504) (.leaf out05505)) (.node (.leaf 0) (.leaf out05507))) (.node (.node (.leaf out05508) (.leaf out05509)) (.node (.leaf out05510) (.leaf out05511)))) (.node (.node (.node (.leaf out05512) (.leaf out05513)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf out05518) (.leaf out05519))))) (.node (.node (.node (.node (.leaf out05520) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out05527)))) (.node (.node (.node (.leaf out05528) (.leaf out05529)) (.node (.leaf out05530) (.leaf out05531))) (.node (.node (.leaf 0) (.leaf out05533)) (.node (.leaf out05534) (.leaf out05535)))))) (.node (.node (.node (.node (.node (.leaf out05536) (.leaf out05537)) (.node (.leaf out05538) (.leaf 0))) (.node (.node (.leaf out05540) (.leaf out05541)) (.node (.leaf out05542) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.leaf out05548) (.leaf out05549)) (.node (.leaf out05550) (.leaf 0))))) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out05557)) (.node (.leaf 0) (.leaf out05559)))) (.node (.node (.node (.leaf out05560) (.leaf out05561)) (.node (.leaf out05562) (.leaf out05563))) (.node (.node (.leaf out05564) (.leaf out05565)) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf out05570) (.leaf out05571))) (.node (.node (.leaf out05572) (.leaf out05573)) (.node (.leaf out05574) (.leaf out05575)))) (.node (.leaf 0) (.node (.node (.leaf out05580) (.leaf out05581)) (.node (.leaf out05582) (.leaf out05583))))) (.node (.node (.node (.node (.leaf out05584) (.leaf 0)) (.leaf 0)) (.node (.node (.leaf out05588) (.leaf 0)) (.leaf 0))) (.leaf 0))) (.leaf 0))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out05638) (.leaf 0)))) (.node (.node (.node (.leaf out05640) (.leaf out05641)) (.node (.leaf out05642) (.leaf out05643))) (.leaf 0))) (.node (.node (.node (.node (.leaf out05648) (.leaf 0)) (.node (.leaf out05650) (.leaf out05651))) (.leaf 0)) (.node (.node (.leaf 0) (.node (.leaf out05658) (.leaf out05659))) (.node (.node (.leaf out05660) (.leaf 0)) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out05667))) (.leaf 0)) (.leaf 0)) (.node (.node (.node (.node (.leaf out05680) (.leaf out05681)) (.leaf 0)) (.leaf 0)) (.node (.node (.node (.leaf out05688) (.leaf out05689)) (.node (.leaf out05690) (.leaf 0))) (.node (.node (.leaf out05692) (.leaf 0)) (.node (.leaf 0) (.leaf out05695))))))) (.node (.node (.node (.node (.node (.node (.leaf out05696) (.leaf out05697)) (.node (.leaf out05698) (.leaf out05699))) (.node (.node (.leaf out05700) (.leaf 0)) (.node (.leaf out05702) (.leaf out05703)))) (.node (.node (.node (.leaf out05704) (.leaf out05705)) (.node (.leaf out05706) (.leaf out05707))) (.node (.node (.leaf out05708) (.leaf out05709)) (.node (.leaf out05710) (.leaf 0))))) (.node (.node (.node (.node (.leaf out05712) (.leaf out05713)) (.node (.leaf out05714) (.leaf out05715))) (.leaf 0)) (.node (.node (.node (.leaf out05720) (.leaf out05721)) (.node (.leaf out05722) (.leaf 0))) (.leaf 0)))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf out05729)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0)))) (.leaf 0))) (.leaf 0)

def copy25 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf copy00442) (.leaf copy00443))) (.node (.node (.leaf copy00444) (.leaf copy00445)) (.node (.leaf copy00446) (.leaf copy00447))))))) (.node (.node (.node (.node (.node (.node (.leaf copy00448) (.leaf copy00449)) (.node (.leaf copy00450) (.leaf copy00451))) (.node (.node (.leaf copy00452) (.leaf copy00453)) (.node (.leaf copy00454) (.leaf copy00455)))) (.node (.node (.node (.leaf copy00456) (.leaf copy00457)) (.node (.leaf copy00458) (.leaf copy00459))) (.node (.node (.leaf copy00460) (.leaf copy00461)) (.node (.leaf copy00462) (.leaf copy00463))))) (.node (.node (.node (.node (.leaf copy00464) (.leaf copy00465)) (.node (.leaf copy00466) (.leaf copy00467))) (.node (.node (.leaf copy00468) (.leaf copy00469)) (.node (.leaf copy00470) (.leaf copy00471)))) (.node (.node (.node (.leaf copy00472) (.leaf copy00473)) (.node (.leaf copy00474) (.leaf copy00475))) (.node (.node (.leaf copy00476) (.leaf copy00477)) (.node (.leaf copy00478) (.leaf copy00479)))))) (.node (.node (.node (.node (.node (.leaf copy00480) (.leaf copy00481)) (.node (.leaf copy00482) (.leaf copy00483))) (.node (.node (.leaf copy00484) (.leaf copy00485)) (.node (.leaf copy00486) (.leaf copy00487)))) (.node (.node (.node (.leaf copy00488) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)))))) (.leaf 0)) (.leaf 0)

def file25 : Decode.Files where
  edge := fileOf 392348 256 11 edge25
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start25
  out := fileOf 1043642 64 14 out25
  cstart := fileOf 392349 2048 8 cstart25
  copy := fileOf 74685 64 11 copy25
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part25 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [400,401,402,403,404,405,406,407,408,409,410,411,412,413,414,415]
  | 2 => [50,51]
  | 3 => [5430,5431,5432,5434,5436,5441,5442,5443,5444,5445,5446,5447,5448,5449,5450,5451,5452,5454,5455,5456,5457,5458,5459,5460,5461,5462,5464,5465,5466,5467,5468,5469,5470,5471,5472,5473,5474,5475,5476,5477,5478,5479,5480,5485,5486,5487,5495,5497,5498,5499,5500,5501,5502,5503,5504,5505,5507,5508,5509,5510,5511,5512,5513,5518,5519,5520,5527,5528,5529,5530,5531,5533,5534,5535,5536,5537,5538,5540,5541,5542,5548,5549,5550,5557,5559,5560,5561,5562,5563,5564,5565,5570,5571,5572,5573,5574,5575,5580,5581,5582,5583,5584,5588,5638,5640,5641,5642,5643,5648,5650,5651,5658,5659,5660,5667,5680,5681,5688,5689,5690,5692,5695,5696,5697,5698,5699,5700,5702,5703,5704,5705,5706,5707,5708,5709,5710,5712,5713,5714,5715,5720,5721,5722,5729]
  | 4 => [50,51]
  | 5 => [442,443,444,445,446,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488]
  | _ => []

def edge26 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf edge00416) (.leaf edge00417)) (.node (.leaf edge00418) (.leaf edge00419))) (.node (.node (.leaf edge00420) (.leaf edge00421)) (.node (.leaf edge00422) (.leaf edge00423)))) (.node (.node (.node (.leaf edge00424) (.leaf edge00425)) (.node (.leaf edge00426) (.leaf edge00427))) (.node (.node (.leaf edge00428) (.leaf edge00429)) (.node (.leaf edge00430) (.leaf edge00431))))) (.leaf 0))) (.leaf 0)))) (.leaf 0)) (.leaf 0)

def start26 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf start00052) (.leaf start00053)) (.leaf 0))) (.leaf 0)))) (.leaf 0)) (.leaf 0)

def cstart26 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf cstart00052) (.leaf cstart00053)) (.leaf 0))) (.leaf 0)))) (.leaf 0)) (.leaf 0)

def out26 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out05731))) (.node (.node (.leaf out05732) (.leaf out05733)) (.node (.leaf 0) (.leaf out05735)))) (.node (.node (.node (.leaf out05736) (.leaf out05737)) (.node (.leaf out05738) (.leaf out05739))) (.node (.node (.leaf out05740) (.leaf out05741)) (.node (.leaf out05742) (.leaf out05743))))) (.node (.node (.node (.node (.leaf out05744) (.leaf 0)) (.leaf 0)) (.node (.node (.leaf 0) (.leaf out05749)) (.node (.leaf out05750) (.leaf out05751)))) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out05759)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf out05761)) (.node (.leaf out05762) (.leaf out05763))) (.node (.node (.leaf out05764) (.leaf out05765)) (.node (.leaf out05766) (.leaf out05767)))) (.node (.leaf 0) (.node (.node (.leaf out05772) (.leaf out05773)) (.node (.leaf out05774) (.leaf out05775))))) (.node (.node (.node (.node (.leaf out05776) (.leaf out05777)) (.leaf 0)) (.node (.node (.leaf 0) (.leaf out05781)) (.node (.leaf 0) (.leaf out05783)))) (.node (.node (.node (.leaf out05784) (.leaf out05785)) (.node (.leaf out05786) (.leaf 0))) (.node (.leaf 0) (.node (.leaf out05790) (.leaf 0)))))) (.leaf 0)) (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf out05840) (.leaf 0)) (.node (.leaf out05842) (.leaf out05843))) (.node (.node (.leaf out05844) (.leaf out05845)) (.node (.leaf out05846) (.leaf 0)))) (.node (.node (.leaf 0) (.node (.leaf out05850) (.leaf out05851))) (.node (.node (.leaf out05852) (.leaf 0)) (.leaf 0))))) (.node (.node (.node (.leaf 0) (.node (.node (.leaf out05860) (.leaf out05861)) (.leaf 0))) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out05869)) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf out05881)) (.node (.leaf out05882) (.leaf out05883))) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf out05890) (.leaf 0))) (.node (.node (.leaf out05892) (.leaf out05893)) (.node (.leaf out05894) (.leaf 0)))) (.node (.node (.node (.leaf out05896) (.leaf out05897)) (.node (.leaf out05898) (.leaf 0))) (.node (.node (.leaf out05900) (.leaf out05901)) (.node (.leaf out05902) (.leaf out05903))))) (.node (.node (.node (.node (.leaf out05904) (.leaf out05905)) (.node (.leaf out05906) (.leaf 0))) (.node (.leaf 0) (.node (.leaf 0) (.leaf out05911)))) (.node (.node (.node (.leaf 0) (.leaf out05913)) (.node (.leaf out05914) (.leaf out05915))) (.node (.node (.leaf out05916) (.leaf 0)) (.leaf 0))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf out05921)) (.node (.leaf out05922) (.leaf out05923))) (.node (.node (.leaf out05924) (.leaf out05925)) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf out05930) (.leaf out05931))) (.node (.node (.leaf out05932) (.leaf out05933)) (.node (.leaf out05934) (.leaf 0))))) (.node (.node (.node (.leaf 0) (.node (.leaf out05938) (.leaf 0))) (.leaf 0)) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf out05988) (.leaf out05989)) (.node (.leaf out05990) (.leaf out05991)))) (.node (.node (.node (.leaf out05992) (.leaf out05993)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf out05998) (.leaf 0))))) (.node (.node (.node (.node (.leaf out06000) (.leaf out06001)) (.node (.leaf out06002) (.leaf out06003))) (.leaf 0)) (.node (.node (.node (.leaf out06008) (.leaf out06009)) (.node (.leaf out06010) (.leaf out06011))) (.node (.node (.leaf out06012) (.leaf out06013)) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf out06017)) (.node (.leaf out06018) (.leaf out06019))) (.node (.node (.leaf out06020) (.leaf out06021)) (.node (.leaf out06022) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf out06025)) (.node (.leaf out06026) (.leaf 0))) (.leaf 0))) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf out06076) (.leaf 0)) (.node (.leaf out06078) (.leaf out06079))))))) (.node (.node (.node (.node (.node (.node (.leaf out06080) (.leaf out06081)) (.node (.leaf out06082) (.leaf 0))) (.node (.leaf 0) (.node (.leaf out06086) (.leaf out06087)))) (.node (.node (.node (.leaf out06088) (.leaf out06089)) (.node (.leaf out06090) (.leaf 0))) (.node (.leaf 0) (.node (.leaf out06094) (.leaf 0))))) (.leaf 0)) (.leaf 0))))))) (.leaf 0))) (.leaf 0)

def copy26 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf copy00488) (.leaf copy00489)) (.node (.leaf copy00490) (.leaf copy00491))) (.node (.node (.leaf copy00492) (.leaf copy00493)) (.node (.leaf copy00494) (.leaf copy00495))))) (.node (.node (.node (.node (.leaf copy00496) (.leaf copy00497)) (.node (.leaf copy00498) (.leaf copy00499))) (.node (.node (.leaf copy00500) (.leaf copy00501)) (.node (.leaf copy00502) (.leaf copy00503)))) (.node (.node (.node (.leaf copy00504) (.leaf copy00505)) (.node (.leaf copy00506) (.leaf copy00507))) (.node (.node (.leaf copy00508) (.leaf copy00509)) (.node (.leaf copy00510) (.leaf copy00511)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf copy00512) (.leaf copy00513)) (.node (.leaf copy00514) (.leaf copy00515))) (.node (.node (.leaf copy00516) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)

def file26 : Decode.Files where
  edge := fileOf 392348 256 11 edge26
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start26
  out := fileOf 1043642 64 14 out26
  cstart := fileOf 392349 2048 8 cstart26
  copy := fileOf 74685 64 11 copy26
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part26 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431]
  | 2 => [52,53]
  | 3 => [5731,5732,5733,5735,5736,5737,5738,5739,5740,5741,5742,5743,5744,5749,5750,5751,5759,5761,5762,5763,5764,5765,5766,5767,5772,5773,5774,5775,5776,5777,5781,5783,5784,5785,5786,5790,5840,5842,5843,5844,5845,5846,5850,5851,5852,5860,5861,5869,5881,5882,5883,5890,5892,5893,5894,5896,5897,5898,5900,5901,5902,5903,5904,5905,5906,5911,5913,5914,5915,5916,5921,5922,5923,5924,5925,5930,5931,5932,5933,5934,5938,5988,5989,5990,5991,5992,5993,5998,6000,6001,6002,6003,6008,6009,6010,6011,6012,6013,6017,6018,6019,6020,6021,6022,6025,6026,6076,6078,6079,6080,6081,6082,6086,6087,6088,6089,6090,6094]
  | 4 => [52,53]
  | 5 => [488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516]
  | _ => []

end
end SharedRead.Family
