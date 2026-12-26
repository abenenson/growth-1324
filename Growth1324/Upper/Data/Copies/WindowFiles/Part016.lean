import Growth1324.Upper.Data.Copies.Windows.Part015
import Growth1324.Upper.Data.Copies.Windows.Part016
import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Check.Rows.Decode.RowDecoder

/-! The record files of the copy windows 68 to 69. A chunk that a window does not read is blank there, and
`partNN` lists the chunks with real records. -/
namespace SharedRead.Family
open PayTab (Tab)
open PacketJoin (fileOf mapsFile)
open WindowRaw
noncomputable section

def edge68 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.leaf edge01088) (.leaf edge01089)) (.node (.leaf edge01090) (.leaf edge01091))) (.node (.node (.leaf edge01092) (.leaf edge01093)) (.node (.leaf edge01094) (.leaf edge01095)))) (.node (.node (.node (.leaf edge01096) (.leaf edge01097)) (.node (.leaf edge01098) (.leaf edge01099))) (.node (.node (.leaf edge01100) (.leaf edge01101)) (.node (.leaf edge01102) (.leaf edge01103))))) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0))

def start68 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf start00136) (.leaf start00137)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0))

def cstart68 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf cstart00136) (.leaf cstart00137)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0))

def out68 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf out13156) (.leaf out13157)) (.node (.leaf out13158) (.leaf out13159)))) (.node (.node (.node (.leaf out13160) (.leaf out13161)) (.node (.leaf out13162) (.leaf out13163))) (.node (.node (.leaf out13164) (.leaf out13165)) (.node (.leaf out13166) (.leaf out13167))))) (.node (.node (.node (.node (.leaf 0) (.leaf out13169)) (.node (.leaf out13170) (.leaf out13171))) (.node (.node (.leaf out13172) (.leaf out13173)) (.node (.leaf out13174) (.leaf 0)))) (.node (.node (.node (.leaf out13176) (.leaf out13177)) (.node (.leaf out13178) (.leaf out13179))) (.node (.node (.leaf 0) (.leaf out13181)) (.node (.leaf out13182) (.leaf out13183)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf out13184) (.leaf out13185)) (.node (.leaf out13186) (.leaf out13187))) (.node (.node (.leaf out13188) (.leaf out13189)) (.node (.leaf 0) (.leaf out13191)))) (.node (.node (.node (.leaf out13192) (.leaf out13193)) (.node (.leaf out13194) (.leaf out13195))) (.node (.node (.leaf out13196) (.leaf 0)) (.node (.leaf out13198) (.leaf out13199))))) (.node (.node (.node (.node (.leaf out13200) (.leaf out13201)) (.node (.leaf 0) (.leaf out13203))) (.node (.node (.leaf out13204) (.leaf out13205)) (.node (.leaf out13206) (.leaf 0)))) (.node (.node (.node (.leaf out13208) (.leaf out13209)) (.node (.leaf out13210) (.leaf out13211))) (.node (.node (.leaf 0) (.leaf out13213)) (.node (.leaf out13214) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf out13216) (.leaf out13217)) (.node (.leaf out13218) (.leaf out13219))) (.node (.node (.leaf out13220) (.leaf out13221)) (.node (.leaf out13222) (.leaf out13223)))) (.node (.node (.node (.leaf out13224) (.leaf 0)) (.node (.leaf out13226) (.leaf out13227))) (.node (.node (.leaf out13228) (.leaf out13229)) (.node (.leaf out13230) (.leaf out13231))))) (.node (.node (.node (.node (.leaf 0) (.leaf out13233)) (.node (.leaf out13234) (.leaf out13235))) (.node (.node (.leaf out13236) (.leaf 0)) (.node (.leaf out13238) (.leaf out13239)))) (.node (.node (.node (.leaf out13240) (.leaf out13241)) (.node (.leaf out13242) (.leaf out13243))) (.node (.node (.leaf out13244) (.leaf out13245)) (.node (.leaf out13246) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf out13248) (.leaf out13249)) (.leaf 0)) (.leaf 0)) (.node (.node (.leaf 0) (.node (.leaf out13258) (.leaf out13259))) (.node (.node (.leaf out13260) (.leaf out13261)) (.node (.leaf out13262) (.leaf out13263))))) (.node (.node (.node (.node (.leaf out13264) (.leaf out13265)) (.node (.leaf out13266) (.leaf 0))) (.node (.node (.leaf out13268) (.leaf out13269)) (.node (.leaf 0) (.leaf out13271)))) (.node (.node (.node (.leaf out13272) (.leaf out13273)) (.node (.leaf out13274) (.leaf out13275))) (.node (.node (.leaf out13276) (.leaf 0)) (.node (.leaf out13278) (.leaf out13279)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf out13281)) (.node (.leaf out13282) (.leaf out13283))) (.node (.node (.leaf out13284) (.leaf out13285)) (.node (.leaf out13286) (.leaf 0)))) (.node (.node (.node (.leaf out13288) (.leaf out13289)) (.node (.leaf out13290) (.leaf 0))) (.node (.node (.leaf out13292) (.leaf 0)) (.node (.leaf out13294) (.leaf out13295))))) (.node (.node (.node (.node (.leaf out13296) (.leaf 0)) (.node (.leaf out13298) (.leaf out13299))) (.node (.node (.leaf out13300) (.leaf out13301)) (.node (.leaf out13302) (.leaf out13303)))) (.node (.node (.node (.leaf 0) (.leaf out13305)) (.node (.leaf 0) (.leaf out13307))) (.node (.node (.leaf out13308) (.leaf out13309)) (.node (.leaf out13310) (.leaf out13311))))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf out13312) (.leaf out13313)) (.node (.leaf out13314) (.leaf out13315))) (.node (.node (.leaf out13316) (.leaf out13317)) (.node (.leaf 0) (.leaf out13319)))) (.node (.node (.node (.leaf out13320) (.leaf 0)) (.node (.leaf out13322) (.leaf out13323))) (.node (.node (.leaf out13324) (.leaf 0)) (.node (.leaf out13326) (.leaf 0))))) (.node (.node (.node (.node (.leaf out13328) (.leaf out13329)) (.node (.leaf out13330) (.leaf 0))) (.node (.node (.leaf out13332) (.leaf out13333)) (.node (.leaf 0) (.leaf out13335)))) (.node (.node (.node (.leaf out13336) (.leaf out13337)) (.node (.leaf out13338) (.leaf out13339))) (.node (.node (.leaf 0) (.leaf out13341)) (.node (.leaf out13342) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf out13344) (.leaf 0)) (.node (.leaf out13346) (.leaf 0))) (.node (.node (.leaf 0) (.leaf out13349)) (.node (.leaf out13350) (.leaf 0)))) (.node (.node (.node (.leaf out13352) (.leaf out13353)) (.node (.leaf out13354) (.leaf 0))) (.node (.node (.leaf out13356) (.leaf out13357)) (.node (.leaf 0) (.leaf out13359))))) (.node (.node (.node (.node (.leaf out13360) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)))

def copy68 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf copy00871)))) (.node (.node (.node (.leaf copy00872) (.leaf copy00873)) (.node (.leaf copy00874) (.leaf copy00875))) (.node (.node (.leaf copy00876) (.leaf copy00877)) (.node (.leaf copy00878) (.leaf copy00879))))) (.node (.node (.node (.node (.leaf copy00880) (.leaf copy00881)) (.node (.leaf copy00882) (.leaf copy00883))) (.node (.node (.leaf copy00884) (.leaf copy00885)) (.node (.leaf copy00886) (.leaf copy00887)))) (.node (.node (.node (.leaf copy00888) (.leaf copy00889)) (.node (.leaf copy00890) (.leaf copy00891))) (.node (.node (.leaf copy00892) (.leaf copy00893)) (.node (.leaf copy00894) (.leaf copy00895)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf copy00896) (.leaf copy00897)) (.node (.leaf copy00898) (.leaf copy00899))) (.node (.node (.leaf copy00900) (.leaf copy00901)) (.node (.leaf copy00902) (.leaf copy00903)))) (.node (.node (.node (.leaf copy00904) (.leaf copy00905)) (.node (.leaf copy00906) (.leaf copy00907))) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0))))) (.leaf 0)

def file68 : Decode.Files where
  edge := fileOf 392348 256 11 edge68
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start68
  out := fileOf 1043642 64 14 out68
  cstart := fileOf 392349 2048 8 cstart68
  copy := fileOf 74685 64 11 copy68
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part68 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1088,1089,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,1103]
  | 2 => [136,137]
  | 3 => [13156,13157,13158,13159,13160,13161,13162,13163,13164,13165,13166,13167,13169,13170,13171,13172,13173,13174,13176,13177,13178,13179,13181,13182,13183,13184,13185,13186,13187,13188,13189,13191,13192,13193,13194,13195,13196,13198,13199,13200,13201,13203,13204,13205,13206,13208,13209,13210,13211,13213,13214,13216,13217,13218,13219,13220,13221,13222,13223,13224,13226,13227,13228,13229,13230,13231,13233,13234,13235,13236,13238,13239,13240,13241,13242,13243,13244,13245,13246,13248,13249,13258,13259,13260,13261,13262,13263,13264,13265,13266,13268,13269,13271,13272,13273,13274,13275,13276,13278,13279,13281,13282,13283,13284,13285,13286,13288,13289,13290,13292,13294,13295,13296,13298,13299,13300,13301,13302,13303,13305,13307,13308,13309,13310,13311,13312,13313,13314,13315,13316,13317,13319,13320,13322,13323,13324,13326,13328,13329,13330,13332,13333,13335,13336,13337,13338,13339,13341,13342,13344,13346,13349,13350,13352,13353,13354,13356,13357,13359,13360]
  | 4 => [136,137]
  | 5 => [871,872,873,874,875,876,877,878,879,880,881,882,883,884,885,886,887,888,889,890,891,892,893,894,895,896,897,898,899,900,901,902,903,904,905,906,907]
  | _ => []

def edge69 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge01104) (.leaf edge01105)) (.node (.leaf edge01106) (.leaf edge01107))) (.node (.node (.leaf edge01108) (.leaf edge01109)) (.node (.leaf edge01110) (.leaf edge01111)))) (.node (.node (.node (.leaf edge01112) (.leaf edge01113)) (.node (.leaf edge01114) (.leaf edge01115))) (.node (.node (.leaf edge01116) (.leaf edge01117)) (.node (.leaf edge01118) (.leaf edge01119)))))) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0))

def start69 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf start00138) (.leaf start00139))) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0))

def cstart69 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf cstart00138) (.leaf cstart00139))) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0))

def out69 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf out13362) (.leaf out13363))) (.node (.node (.leaf out13364) (.leaf 0)) (.node (.leaf out13366) (.leaf out13367)))) (.node (.node (.node (.leaf out13368) (.leaf out13369)) (.node (.leaf out13370) (.leaf 0))) (.node (.node (.leaf out13372) (.leaf out13373)) (.node (.leaf 0) (.leaf out13375))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf out13377)) (.leaf 0)) (.node (.node (.leaf out13380) (.leaf out13381)) (.node (.leaf 0) (.leaf out13383)))) (.node (.node (.node (.leaf out13384) (.leaf out13385)) (.node (.leaf out13386) (.leaf out13387))) (.node (.node (.leaf 0) (.leaf out13389)) (.node (.leaf out13390) (.leaf out13391))))) (.node (.node (.node (.node (.leaf out13392) (.leaf out13393)) (.node (.leaf 0) (.leaf out13395))) (.node (.node (.leaf out13396) (.leaf 0)) (.node (.leaf out13398) (.leaf 0)))) (.node (.node (.node (.leaf out13400) (.leaf 0)) (.node (.leaf 0) (.leaf out13403))) (.node (.node (.leaf out13404) (.leaf out13405)) (.node (.leaf out13406) (.leaf out13407)))))) (.node (.node (.node (.node (.node (.leaf out13408) (.leaf out13409)) (.node (.leaf out13410) (.leaf out13411))) (.node (.leaf 0) (.node (.leaf out13414) (.leaf 0)))) (.node (.node (.node (.leaf out13416) (.leaf out13417)) (.node (.leaf out13418) (.leaf 0))) (.node (.node (.leaf 0) (.leaf out13421)) (.node (.leaf 0) (.leaf out13423))))) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out13427))) (.node (.node (.leaf out13428) (.leaf out13429)) (.node (.leaf out13430) (.leaf out13431)))) (.node (.node (.node (.leaf out13432) (.leaf out13433)) (.node (.leaf 0) (.leaf out13435))) (.node (.node (.leaf out13436) (.leaf out13437)) (.node (.leaf out13438) (.leaf out13439)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf out13440) (.leaf out13441)) (.node (.leaf 0) (.leaf out13443))) (.node (.node (.leaf 0) (.leaf out13445)) (.node (.leaf out13446) (.leaf out13447)))) (.node (.node (.node (.leaf out13448) (.leaf out13449)) (.node (.leaf out13450) (.leaf 0))) (.node (.node (.leaf out13452) (.leaf out13453)) (.node (.leaf out13454) (.leaf 0))))) (.node (.node (.node (.node (.leaf out13456) (.leaf out13457)) (.node (.leaf 0) (.leaf out13459))) (.node (.node (.leaf out13460) (.leaf 0)) (.node (.leaf out13462) (.leaf out13463)))) (.node (.node (.node (.leaf 0) (.leaf out13465)) (.node (.leaf out13466) (.leaf 0))) (.node (.node (.leaf out13468) (.leaf 0)) (.node (.leaf out13470) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf out13473)) (.node (.leaf out13474) (.leaf 0))) (.node (.node (.leaf out13476) (.leaf out13477)) (.node (.leaf out13478) (.leaf 0)))) (.node (.node (.node (.leaf out13480) (.leaf out13481)) (.node (.leaf 0) (.leaf out13483))) (.node (.node (.leaf out13484) (.leaf 0)) (.node (.leaf out13486) (.leaf out13487))))) (.node (.node (.node (.node (.leaf out13488) (.leaf 0)) (.node (.leaf out13490) (.leaf 0))) (.node (.node (.leaf out13492) (.leaf out13493)) (.node (.leaf out13494) (.leaf 0)))) (.node (.node (.node (.leaf out13496) (.leaf out13497)) (.node (.leaf out13498) (.leaf out13499))) (.node (.node (.leaf out13500) (.leaf out13501)) (.leaf 0)))))) (.node (.node (.node (.node (.node (.node (.leaf out13504) (.leaf out13505)) (.node (.leaf 0) (.leaf out13507))) (.node (.node (.leaf out13508) (.leaf 0)) (.node (.leaf out13510) (.leaf out13511)))) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0))) (.leaf 0)))

def copy69 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf copy00907))) (.node (.node (.leaf copy00908) (.leaf copy00909)) (.node (.leaf copy00910) (.leaf copy00911))))) (.node (.node (.node (.node (.leaf copy00912) (.leaf copy00913)) (.node (.leaf copy00914) (.leaf copy00915))) (.node (.node (.leaf copy00916) (.leaf copy00917)) (.node (.leaf copy00918) (.leaf copy00919)))) (.node (.node (.node (.leaf copy00920) (.leaf copy00921)) (.node (.leaf copy00922) (.leaf copy00923))) (.leaf 0)))) (.leaf 0)) (.leaf 0))))) (.leaf 0)

def file69 : Decode.Files where
  edge := fileOf 392348 256 11 edge69
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start69
  out := fileOf 1043642 64 14 out69
  cstart := fileOf 392349 2048 8 cstart69
  copy := fileOf 74685 64 11 copy69
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part69 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,1118,1119]
  | 2 => [138,139]
  | 3 => [13362,13363,13364,13366,13367,13368,13369,13370,13372,13373,13375,13377,13380,13381,13383,13384,13385,13386,13387,13389,13390,13391,13392,13393,13395,13396,13398,13400,13403,13404,13405,13406,13407,13408,13409,13410,13411,13414,13416,13417,13418,13421,13423,13427,13428,13429,13430,13431,13432,13433,13435,13436,13437,13438,13439,13440,13441,13443,13445,13446,13447,13448,13449,13450,13452,13453,13454,13456,13457,13459,13460,13462,13463,13465,13466,13468,13470,13473,13474,13476,13477,13478,13480,13481,13483,13484,13486,13487,13488,13490,13492,13493,13494,13496,13497,13498,13499,13500,13501,13504,13505,13507,13508,13510,13511]
  | 4 => [138,139]
  | 5 => [907,908,909,910,911,912,913,914,915,916,917,918,919,920,921,922,923]
  | _ => []

end
end SharedRead.Family
