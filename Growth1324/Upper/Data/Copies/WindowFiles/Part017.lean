import Growth1324.Upper.Data.Copies.Windows.Part016
import Growth1324.Upper.Data.Copies.Windows.Part017
import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Check.Rows.Decode.RowDecoder

/-! The record files of the copy windows 70 to 72. A chunk that a window does not read is blank there, and
`partNN` lists the chunks with real records. -/
namespace SharedRead.Family
open PayTab (Tab)
open PacketJoin (fileOf mapsFile)
open WindowRaw
noncomputable section

def edge70 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf edge01120) (.leaf edge01121)) (.node (.leaf edge01122) (.leaf edge01123))) (.node (.node (.leaf edge01124) (.leaf edge01125)) (.node (.leaf edge01126) (.leaf edge01127)))) (.node (.node (.node (.leaf edge01128) (.leaf edge01129)) (.node (.leaf edge01130) (.leaf edge01131))) (.node (.node (.leaf edge01132) (.leaf edge01133)) (.node (.leaf edge01134) (.leaf edge01135))))) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0))

def start70 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf start00140) (.leaf start00141)) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0))

def cstart70 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf cstart00140) (.leaf cstart00141)) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0))

def out70 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf out13513)) (.node (.leaf out13514) (.leaf 0))) (.node (.node (.leaf out13516) (.leaf out13517)) (.node (.leaf 0) (.leaf out13519))))) (.node (.node (.node (.node (.leaf out13520) (.leaf 0)) (.node (.leaf out13522) (.leaf 0))) (.node (.node (.leaf out13524) (.leaf 0)) (.node (.leaf 0) (.leaf out13527)))) (.node (.node (.node (.leaf out13528) (.leaf 0)) (.node (.leaf out13530) (.leaf 0))) (.node (.node (.leaf out13532) (.leaf out13533)) (.node (.leaf out13534) (.leaf out13535)))))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf out13538) (.leaf 0))) (.node (.node (.leaf out13540) (.leaf out13541)) (.node (.leaf out13542) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf out13545)) (.node (.leaf 0) (.leaf out13547))) (.node (.leaf 0) (.node (.leaf 0) (.leaf out13551))))) (.node (.node (.node (.node (.leaf out13552) (.leaf out13553)) (.node (.leaf out13554) (.leaf out13555))) (.node (.node (.leaf out13556) (.leaf out13557)) (.node (.leaf 0) (.leaf out13559)))) (.node (.node (.node (.leaf out13560) (.leaf out13561)) (.node (.leaf 0) (.leaf out13563))) (.node (.node (.leaf out13564) (.leaf 0)) (.node (.leaf out13566) (.leaf out13567))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf out13569)) (.node (.leaf out13570) (.leaf out13571))) (.node (.node (.leaf 0) (.leaf out13573)) (.node (.leaf out13574) (.leaf out13575)))) (.node (.node (.node (.leaf out13576) (.leaf out13577)) (.node (.leaf 0) (.leaf out13579))) (.node (.node (.leaf out13580) (.leaf 0)) (.node (.leaf out13582) (.leaf out13583))))) (.node (.node (.node (.node (.leaf out13584) (.leaf 0)) (.node (.leaf 0) (.leaf out13587))) (.node (.node (.leaf out13588) (.leaf 0)) (.node (.leaf out13590) (.leaf out13591)))) (.node (.node (.node (.leaf 0) (.leaf out13593)) (.node (.leaf out13594) (.leaf 0))) (.node (.node (.leaf out13596) (.leaf out13597)) (.node (.leaf out13598) (.leaf out13599)))))) (.node (.node (.node (.node (.node (.leaf out13600) (.leaf 0)) (.node (.leaf out13602) (.leaf out13603))) (.node (.node (.leaf 0) (.leaf out13605)) (.node (.leaf 0) (.leaf out13607)))) (.node (.node (.leaf 0) (.node (.leaf out13610) (.leaf out13611))) (.node (.node (.leaf 0) (.leaf out13613)) (.node (.leaf out13614) (.leaf out13615))))) (.node (.node (.node (.node (.leaf out13616) (.leaf out13617)) (.node (.leaf out13618) (.leaf out13619))) (.node (.node (.leaf 0) (.leaf out13621)) (.node (.leaf 0) (.leaf out13623)))) (.node (.node (.node (.leaf out13624) (.leaf out13625)) (.leaf 0)) (.node (.node (.leaf out13628) (.leaf 0)) (.node (.leaf out13630) (.leaf 0))))))) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf out13634) (.leaf out13635))) (.node (.node (.leaf out13636) (.leaf out13637)) (.node (.leaf out13638) (.leaf out13639)))) (.node (.node (.node (.leaf out13640) (.leaf 0)) (.node (.leaf out13642) (.leaf 0))) (.node (.node (.leaf out13644) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0))) (.leaf 0))) (.leaf 0))) (.leaf 0)))

def copy70 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf copy00923))) (.node (.node (.leaf copy00924) (.leaf copy00925)) (.node (.leaf copy00926) (.leaf copy00927)))))) (.node (.node (.node (.node (.node (.leaf copy00928) (.leaf copy00929)) (.node (.leaf copy00930) (.leaf copy00931))) (.node (.node (.leaf copy00932) (.leaf copy00933)) (.node (.leaf copy00934) (.leaf copy00935)))) (.node (.node (.node (.leaf copy00936) (.leaf copy00937)) (.node (.leaf copy00938) (.leaf 0))) (.leaf 0))) (.leaf 0))) (.leaf 0))))) (.leaf 0)

def file70 : Decode.Files where
  edge := fileOf 392348 256 11 edge70
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start70
  out := fileOf 1043642 64 14 out70
  cstart := fileOf 392349 2048 8 cstart70
  copy := fileOf 74685 64 11 copy70
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part70 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,1133,1134,1135]
  | 2 => [140,141]
  | 3 => [13513,13514,13516,13517,13519,13520,13522,13524,13527,13528,13530,13532,13533,13534,13535,13538,13540,13541,13542,13545,13547,13551,13552,13553,13554,13555,13556,13557,13559,13560,13561,13563,13564,13566,13567,13569,13570,13571,13573,13574,13575,13576,13577,13579,13580,13582,13583,13584,13587,13588,13590,13591,13593,13594,13596,13597,13598,13599,13600,13602,13603,13605,13607,13610,13611,13613,13614,13615,13616,13617,13618,13619,13621,13623,13624,13625,13628,13630,13634,13635,13636,13637,13638,13639,13640,13642,13644]
  | 4 => [140,141]
  | 5 => [923,924,925,926,927,928,929,930,931,932,933,934,935,936,937,938]
  | _ => []

def edge71 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge01136) (.leaf edge01137)) (.node (.leaf edge01138) (.leaf edge01139))) (.node (.node (.leaf edge01140) (.leaf edge01141)) (.node (.leaf edge01142) (.leaf edge01143)))) (.node (.node (.node (.leaf edge01144) (.leaf edge01145)) (.node (.leaf edge01146) (.leaf edge01147))) (.node (.node (.leaf edge01148) (.leaf edge01149)) (.node (.leaf edge01150) (.leaf edge01151)))))))) (.leaf 0)) (.leaf 0)) (.leaf 0))

def start71 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf start00142) (.leaf start00143))))) (.leaf 0)) (.leaf 0)) (.leaf 0))

def cstart71 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf cstart00142) (.leaf cstart00143))))) (.leaf 0)) (.leaf 0)) (.leaf 0))

def out71 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out13646) (.leaf out13647))))) (.node (.node (.node (.node (.leaf out13648) (.leaf out13649)) (.leaf 0)) (.node (.node (.leaf out13652) (.leaf 0)) (.node (.leaf out13654) (.leaf 0)))) (.node (.node (.node (.leaf out13656) (.leaf 0)) (.node (.leaf out13658) (.leaf 0))) (.node (.node (.leaf 0) (.leaf out13661)) (.node (.leaf 0) (.leaf out13663)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf out13665)) (.node (.leaf 0) (.leaf out13667))) (.node (.node (.leaf 0) (.leaf out13669)) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf out13674) (.leaf 0))) (.node (.node (.leaf out13676) (.leaf 0)) (.node (.leaf out13678) (.leaf 0))))) (.node (.node (.node (.node (.leaf out13680) (.leaf 0)) (.node (.leaf out13682) (.leaf out13683))) (.node (.node (.leaf 0) (.leaf out13685)) (.node (.leaf out13686) (.leaf out13687)))) (.node (.node (.node (.leaf 0) (.leaf out13689)) (.node (.leaf 0) (.leaf out13691))) (.node (.leaf 0) (.node (.leaf 0) (.leaf out13695)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf out13696) (.leaf out13697)) (.node (.leaf out13698) (.leaf 0))) (.node (.leaf 0) (.node (.leaf out13702) (.leaf 0)))) (.leaf 0)) (.node (.node (.node (.node (.leaf 0) (.leaf out13713)) (.node (.leaf out13714) (.leaf out13715))) (.node (.node (.leaf out13716) (.leaf out13717)) (.node (.leaf out13718) (.leaf out13719)))) (.node (.node (.node (.leaf out13720) (.leaf out13721)) (.node (.leaf out13722) (.leaf out13723))) (.node (.node (.leaf 0) (.leaf out13725)) (.node (.leaf out13726) (.leaf out13727)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf out13729)) (.node (.leaf out13730) (.leaf 0))) (.node (.leaf 0) (.node (.leaf out13734) (.leaf out13735)))) (.node (.node (.node (.leaf out13736) (.leaf out13737)) (.node (.leaf out13738) (.leaf out13739))) (.node (.node (.leaf 0) (.leaf out13741)) (.node (.leaf 0) (.leaf out13743))))) (.node (.node (.node (.node (.leaf out13744) (.leaf out13745)) (.node (.leaf 0) (.leaf out13747))) (.node (.node (.leaf out13748) (.leaf out13749)) (.node (.leaf 0) (.leaf out13751)))) (.node (.node (.node (.leaf 0) (.leaf out13753)) (.node (.leaf out13754) (.leaf out13755))) (.node (.node (.leaf out13756) (.leaf out13757)) (.node (.leaf out13758) (.leaf out13759))))))) (.node (.node (.node (.node (.node (.node (.leaf out13760) (.leaf out13761)) (.node (.leaf out13762) (.leaf 0))) (.node (.node (.leaf out13764) (.leaf 0)) (.node (.leaf out13766) (.leaf 0)))) (.node (.node (.node (.leaf out13768) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))))) (.leaf 0))) (.leaf 0)))

def copy71 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf copy00938) (.leaf copy00939))) (.node (.node (.leaf copy00940) (.leaf copy00941)) (.node (.leaf copy00942) (.leaf copy00943))))) (.node (.node (.node (.node (.leaf copy00944) (.leaf copy00945)) (.node (.leaf copy00946) (.leaf copy00947))) (.node (.node (.leaf copy00948) (.leaf copy00949)) (.node (.leaf copy00950) (.leaf 0)))) (.leaf 0)))) (.leaf 0))))) (.leaf 0)

def file71 : Decode.Files where
  edge := fileOf 392348 256 11 edge71
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start71
  out := fileOf 1043642 64 14 out71
  cstart := fileOf 392349 2048 8 cstart71
  copy := fileOf 74685 64 11 copy71
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part71 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1136,1137,1138,1139,1140,1141,1142,1143,1144,1145,1146,1147,1148,1149,1150,1151]
  | 2 => [142,143]
  | 3 => [13646,13647,13648,13649,13652,13654,13656,13658,13661,13663,13665,13667,13669,13674,13676,13678,13680,13682,13683,13685,13686,13687,13689,13691,13695,13696,13697,13698,13702,13713,13714,13715,13716,13717,13718,13719,13720,13721,13722,13723,13725,13726,13727,13729,13730,13734,13735,13736,13737,13738,13739,13741,13743,13744,13745,13747,13748,13749,13751,13753,13754,13755,13756,13757,13758,13759,13760,13761,13762,13764,13766,13768]
  | 4 => [142,143]
  | 5 => [938,939,940,941,942,943,944,945,946,947,948,949,950]
  | _ => []

def edge72 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.node (.leaf edge01152) (.leaf edge01153)) (.node (.leaf edge01154) (.leaf edge01155))) (.node (.node (.leaf edge01156) (.leaf edge01157)) (.node (.leaf edge01158) (.leaf edge01159)))) (.node (.node (.node (.leaf edge01160) (.leaf edge01161)) (.node (.leaf edge01162) (.leaf edge01163))) (.node (.node (.leaf edge01164) (.leaf edge01165)) (.node (.leaf edge01166) (.leaf edge01167))))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))

def start72 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf start00144) (.leaf start00145)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))

def cstart72 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf cstart00144) (.leaf cstart00145)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))

def out72 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf out13769)) (.node (.leaf out13770) (.leaf 0))) (.node (.node (.leaf out13772) (.leaf 0)) (.node (.leaf out13774) (.leaf out13775))))) (.node (.node (.node (.node (.leaf 0) (.leaf out13777)) (.node (.leaf out13778) (.leaf out13779))) (.node (.node (.leaf out13780) (.leaf out13781)) (.node (.leaf out13782) (.leaf out13783)))) (.node (.node (.node (.leaf out13784) (.leaf out13785)) (.node (.leaf out13786) (.leaf out13787))) (.node (.node (.leaf out13788) (.leaf 0)) (.node (.leaf out13790) (.leaf out13791)))))) (.node (.node (.node (.node (.node (.leaf out13792) (.leaf out13793)) (.node (.leaf out13794) (.leaf out13795))) (.node (.node (.leaf out13796) (.leaf out13797)) (.node (.leaf 0) (.leaf out13799)))) (.node (.node (.node (.leaf 0) (.leaf out13801)) (.leaf 0)) (.node (.node (.leaf out13804) (.leaf out13805)) (.node (.leaf out13806) (.leaf out13807))))) (.node (.node (.node (.node (.leaf out13808) (.leaf out13809)) (.node (.leaf out13810) (.leaf 0))) (.node (.node (.leaf out13812) (.leaf 0)) (.node (.leaf out13814) (.leaf out13815)))) (.node (.node (.node (.leaf out13816) (.leaf 0)) (.node (.leaf out13818) (.leaf 0))) (.node (.node (.leaf out13820) (.leaf out13821)) (.node (.leaf out13822) (.leaf out13823)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf out13824) (.leaf 0)) (.node (.leaf out13826) (.leaf out13827))) (.node (.node (.leaf out13828) (.leaf out13829)) (.node (.leaf 0) (.leaf out13831)))) (.node (.node (.node (.leaf 0) (.leaf out13833)) (.node (.leaf 0) (.leaf out13835))) (.node (.leaf 0) (.node (.leaf out13838) (.leaf 0))))) (.node (.node (.node (.node (.leaf out13840) (.leaf out13841)) (.node (.leaf out13842) (.leaf 0))) (.node (.node (.leaf out13844) (.leaf 0)) (.node (.leaf out13846) (.leaf 0)))) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out13851))) (.node (.node (.leaf out13852) (.leaf out13853)) (.node (.leaf 0) (.leaf out13855)))))) (.node (.node (.node (.node (.node (.leaf out13856) (.leaf 0)) (.node (.leaf out13858) (.leaf 0))) (.node (.node (.leaf out13860) (.leaf out13861)) (.node (.leaf out13862) (.leaf out13863)))) (.node (.node (.node (.leaf out13864) (.leaf out13865)) (.node (.leaf out13866) (.leaf out13867))) (.node (.node (.leaf out13868) (.leaf out13869)) (.node (.leaf 0) (.leaf out13871))))) (.node (.node (.node (.node (.leaf 0) (.leaf out13873)) (.node (.leaf out13874) (.leaf out13875))) (.node (.node (.leaf 0) (.leaf out13877)) (.node (.leaf out13878) (.leaf out13879)))) (.node (.node (.node (.leaf out13880) (.leaf 0)) (.node (.leaf out13882) (.leaf 0))) (.node (.node (.leaf out13884) (.leaf 0)) (.node (.leaf out13886) (.leaf out13887))))))) (.node (.node (.node (.node (.node (.node (.leaf out13888) (.leaf out13889)) (.node (.leaf out13890) (.leaf out13891))) (.node (.node (.leaf out13892) (.leaf out13893)) (.node (.leaf out13894) (.leaf out13895)))) (.node (.node (.node (.leaf out13896) (.leaf out13897)) (.node (.leaf out13898) (.leaf out13899))) (.node (.node (.leaf out13900) (.leaf out13901)) (.node (.leaf 0) (.leaf out13903))))) (.node (.node (.node (.node (.leaf out13904) (.leaf out13905)) (.node (.leaf out13906) (.leaf out13907))) (.node (.node (.leaf 0) (.leaf out13909)) (.node (.leaf out13910) (.leaf out13911)))) (.node (.node (.node (.leaf out13912) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0))) (.leaf 0)) (.leaf 0)))) (.leaf 0)))

def copy72 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf copy00950) (.leaf copy00951)))) (.node (.node (.node (.leaf copy00952) (.leaf copy00953)) (.node (.leaf copy00954) (.leaf copy00955))) (.node (.node (.leaf copy00956) (.leaf copy00957)) (.node (.leaf copy00958) (.leaf copy00959))))))) (.node (.node (.node (.node (.node (.node (.leaf copy00960) (.leaf copy00961)) (.node (.leaf copy00962) (.leaf copy00963))) (.node (.node (.leaf copy00964) (.leaf copy00965)) (.node (.leaf copy00966) (.leaf copy00967)))) (.node (.node (.node (.leaf copy00968) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)))))) (.leaf 0)

def file72 : Decode.Files where
  edge := fileOf 392348 256 11 edge72
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start72
  out := fileOf 1043642 64 14 out72
  cstart := fileOf 392349 2048 8 cstart72
  copy := fileOf 74685 64 11 copy72
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part72 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1152,1153,1154,1155,1156,1157,1158,1159,1160,1161,1162,1163,1164,1165,1166,1167]
  | 2 => [144,145]
  | 3 => [13769,13770,13772,13774,13775,13777,13778,13779,13780,13781,13782,13783,13784,13785,13786,13787,13788,13790,13791,13792,13793,13794,13795,13796,13797,13799,13801,13804,13805,13806,13807,13808,13809,13810,13812,13814,13815,13816,13818,13820,13821,13822,13823,13824,13826,13827,13828,13829,13831,13833,13835,13838,13840,13841,13842,13844,13846,13851,13852,13853,13855,13856,13858,13860,13861,13862,13863,13864,13865,13866,13867,13868,13869,13871,13873,13874,13875,13877,13878,13879,13880,13882,13884,13886,13887,13888,13889,13890,13891,13892,13893,13894,13895,13896,13897,13898,13899,13900,13901,13903,13904,13905,13906,13907,13909,13910,13911,13912]
  | 4 => [144,145]
  | 5 => [950,951,952,953,954,955,956,957,958,959,960,961,962,963,964,965,966,967,968]
  | _ => []

end
end SharedRead.Family
