import Growth1324.Upper.Data.Copies.Windows.Part014
import Growth1324.Upper.Data.Copies.Windows.Part015
import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Check.Rows.Decode.RowDecoder

/-! The record files of the copy windows 63 to 67. A chunk that a window does not read is blank there, and
`partNN` lists the chunks with real records. -/
namespace SharedRead.Family
open PayTab (Tab)
open PacketJoin (fileOf mapsFile)
open WindowRaw
noncomputable section

def edge63 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge01008) (.leaf edge01009)) (.node (.leaf edge01010) (.leaf edge01011))) (.node (.node (.leaf edge01012) (.leaf edge01013)) (.node (.leaf edge01014) (.leaf edge01015)))) (.node (.node (.node (.leaf edge01016) (.leaf edge01017)) (.node (.leaf edge01018) (.leaf edge01019))) (.node (.node (.leaf edge01020) (.leaf edge01021)) (.node (.leaf edge01022) (.leaf edge01023))))))))))) (.leaf 0)

def start63 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf start00126) (.leaf start00127)))))))) (.leaf 0)

def cstart63 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf cstart00126) (.leaf cstart00127)))))))) (.leaf 0)

def out63 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf out12601)) (.node (.leaf out12602) (.leaf out12603))) (.node (.node (.leaf out12604) (.leaf 0)) (.leaf 0)))))) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out12621)) (.node (.leaf out12622) (.leaf 0))))) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf out12634) (.leaf out12635))) (.node (.node (.leaf out12636) (.leaf 0)) (.leaf 0))))) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out12667))) (.node (.node (.leaf out12668) (.leaf 0)) (.leaf 0))))))) (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf out12680) (.leaf out12681)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0)))

def copy63 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf copy00838) (.leaf copy00839)))) (.node (.node (.node (.leaf copy00840) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0)))) (.leaf 0)

def file63 : Decode.Files where
  edge := fileOf 392348 256 11 edge63
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start63
  out := fileOf 1043642 64 14 out63
  cstart := fileOf 392349 2048 8 cstart63
  copy := fileOf 74685 64 11 copy63
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part63 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1008,1009,1010,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
  | 2 => [126,127]
  | 3 => [12601,12602,12603,12604,12621,12622,12634,12635,12636,12667,12668,12680,12681]
  | 4 => [126,127]
  | 5 => [838,839,840]
  | _ => []

def edge64 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf edge01024) (.leaf edge01025)) (.node (.leaf edge01026) (.leaf edge01027))) (.node (.node (.leaf edge01028) (.leaf edge01029)) (.node (.leaf edge01030) (.leaf edge01031)))) (.node (.node (.node (.leaf edge01032) (.leaf edge01033)) (.node (.leaf edge01034) (.leaf edge01035))) (.node (.node (.leaf edge01036) (.leaf edge01037)) (.node (.leaf edge01038) (.leaf edge01039))))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))

def start64 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.node (.node (.node (.leaf start00128) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))

def cstart64 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.node (.node (.node (.leaf cstart00128) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))

def out64 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf out12713)) (.node (.leaf out12714) (.leaf 0))) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out12726) (.leaf 0)))) (.leaf 0)))) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0)))

def copy64 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf copy00840) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0)))) (.leaf 0)

def file64 : Decode.Files where
  edge := fileOf 392348 256 11 edge64
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start64
  out := fileOf 1043642 64 14 out64
  cstart := fileOf 392349 2048 8 cstart64
  copy := fileOf 74685 64 11 copy64
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part64 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1024,1025,1026,1027,1028,1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1039]
  | 2 => [128]
  | 3 => [12713,12714,12726]
  | 4 => [128]
  | 5 => [840]
  | _ => []

def edge65 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge01040) (.leaf edge01041)) (.node (.leaf edge01042) (.leaf edge01043))) (.node (.node (.leaf edge01044) (.leaf edge01045)) (.node (.leaf edge01046) (.leaf edge01047)))) (.node (.node (.node (.leaf edge01048) (.leaf edge01049)) (.node (.leaf edge01050) (.leaf edge01051))) (.node (.node (.leaf edge01052) (.leaf edge01053)) (.node (.leaf edge01054) (.leaf edge01055)))))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))

def start65 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf start00130) (.leaf start00131))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))

def cstart65 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf cstart00130) (.leaf cstart00131))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))

def out65 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out12789)) (.node (.leaf out12790) (.leaf out12791)))) (.node (.node (.node (.leaf out12792) (.leaf 0)) (.leaf 0)) (.node (.node (.leaf 0) (.leaf out12797)) (.node (.leaf out12798) (.leaf out12799)))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out12805)) (.node (.leaf out12806) (.leaf out12807)))) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out12814) (.leaf out12815))))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out12822) (.leaf out12823)))) (.node (.node (.node (.leaf out12824) (.leaf out12825)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf out12830) (.leaf out12831)))))) (.node (.node (.node (.node (.node (.leaf out12832) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf out12838) (.leaf out12839)))) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out12847))))) (.node (.node (.node (.node (.leaf out12848) (.leaf out12849)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out12855)))) (.node (.node (.node (.leaf out12856) (.leaf 0)) (.leaf 0)) (.leaf 0))))) (.node (.node (.node (.node (.node (.node (.leaf out12864) (.leaf out12865)) (.node (.leaf out12866) (.leaf 0))) (.leaf 0)) (.node (.node (.node (.leaf out12872) (.leaf out12873)) (.node (.leaf out12874) (.leaf out12875))) (.leaf 0))) (.node (.node (.node (.node (.leaf out12880) (.leaf out12881)) (.leaf 0)) (.leaf 0)) (.node (.node (.node (.leaf 0) (.leaf out12889)) (.node (.leaf out12890) (.leaf out12891))) (.leaf 0)))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf out12897)) (.node (.leaf out12898) (.leaf 0))) (.leaf 0)) (.node (.leaf 0) (.node (.node (.leaf out12908) (.leaf 0)) (.node (.leaf out12910) (.leaf 0))))) (.node (.node (.node (.node (.leaf out12912) (.leaf out12913)) (.node (.leaf 0) (.leaf out12915))) (.node (.node (.leaf out12916) (.leaf 0)) (.node (.leaf out12918) (.leaf 0)))) (.node (.node (.node (.leaf out12920) (.leaf out12921)) (.node (.leaf out12922) (.leaf out12923))) (.node (.node (.leaf 0) (.leaf out12925)) (.node (.leaf out12926) (.leaf out12927)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf out12928) (.leaf 0)) (.leaf 0)) (.node (.node (.leaf out12932) (.leaf 0)) (.node (.leaf 0) (.leaf out12935)))) (.node (.node (.node (.leaf 0) (.leaf out12937)) (.leaf 0)) (.node (.node (.leaf out12940) (.leaf 0)) (.node (.leaf out12942) (.leaf out12943))))) (.node (.node (.node (.node (.leaf out12944) (.leaf 0)) (.node (.leaf out12946) (.leaf 0))) (.node (.node (.leaf out12948) (.leaf 0)) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out12955))) (.node (.node (.leaf 0) (.leaf out12957)) (.node (.leaf 0) (.leaf out12959)))))) (.node (.node (.node (.node (.node (.leaf out12960) (.leaf out12961)) (.node (.leaf 0) (.leaf out12963))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0))) (.leaf 0))) (.leaf 0)) (.leaf 0)))

def copy65 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf copy00840) (.leaf copy00841)) (.node (.leaf copy00842) (.leaf copy00843))) (.node (.node (.leaf copy00844) (.leaf copy00845)) (.node (.leaf copy00846) (.leaf copy00847))))) (.node (.node (.node (.node (.leaf copy00848) (.leaf copy00849)) (.node (.leaf copy00850) (.leaf copy00851))) (.node (.node (.leaf copy00852) (.leaf copy00853)) (.leaf 0))) (.leaf 0))) (.leaf 0))) (.leaf 0)))) (.leaf 0)

def file65 : Decode.Files where
  edge := fileOf 392348 256 11 edge65
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start65
  out := fileOf 1043642 64 14 out65
  cstart := fileOf 392349 2048 8 cstart65
  copy := fileOf 74685 64 11 copy65
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part65 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1040,1041,1042,1043,1044,1045,1046,1047,1048,1049,1050,1051,1052,1053,1054,1055]
  | 2 => [130,131]
  | 3 => [12789,12790,12791,12792,12797,12798,12799,12805,12806,12807,12814,12815,12822,12823,12824,12825,12830,12831,12832,12838,12839,12847,12848,12849,12855,12856,12864,12865,12866,12872,12873,12874,12875,12880,12881,12889,12890,12891,12897,12898,12908,12910,12912,12913,12915,12916,12918,12920,12921,12922,12923,12925,12926,12927,12928,12932,12935,12937,12940,12942,12943,12944,12946,12948,12955,12957,12959,12960,12961,12963]
  | 4 => [130,131]
  | 5 => [840,841,842,843,844,845,846,847,848,849,850,851,852,853]
  | _ => []

def edge66 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf edge01056) (.leaf edge01057)) (.node (.leaf edge01058) (.leaf edge01059))) (.node (.node (.leaf edge01060) (.leaf edge01061)) (.node (.leaf edge01062) (.leaf edge01063)))) (.node (.node (.node (.leaf edge01064) (.leaf edge01065)) (.node (.leaf edge01066) (.leaf edge01067))) (.node (.node (.leaf edge01068) (.leaf edge01069)) (.node (.leaf edge01070) (.leaf edge01071))))) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))

def start66 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf start00132) (.leaf start00133)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))

def cstart66 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf cstart00132) (.leaf cstart00133)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))

def out66 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out12965)) (.node (.leaf 0) (.leaf out12967)))) (.node (.node (.node (.leaf 0) (.leaf out12969)) (.leaf 0)) (.node (.node (.leaf out12972) (.leaf 0)) (.node (.leaf out12974) (.leaf 0))))) (.node (.node (.node (.node (.leaf out12976) (.leaf 0)) (.node (.leaf out12978) (.leaf out12979))) (.node (.node (.leaf out12980) (.leaf 0)) (.leaf 0))) (.node (.node (.node (.leaf 0) (.leaf out12985)) (.node (.leaf 0) (.leaf out12987))) (.node (.node (.leaf 0) (.leaf out12989)) (.node (.leaf 0) (.leaf out12991))))))) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf out12994) (.leaf 0))) (.node (.node (.leaf out12996) (.leaf out12997)) (.node (.leaf out12998) (.leaf 0)))) (.node (.node (.node (.leaf out13000) (.leaf 0)) (.node (.leaf out13002) (.leaf 0))) (.node (.leaf 0) (.node (.leaf 0) (.leaf out13007))))) (.node (.node (.node (.node (.leaf out13008) (.leaf out13009)) (.node (.leaf out13010) (.leaf 0))) (.node (.node (.leaf 0) (.leaf out13013)) (.node (.leaf 0) (.leaf out13015)))) (.leaf 0))) (.node (.node (.node (.node (.node (.leaf out13024) (.leaf 0)) (.node (.leaf out13026) (.leaf 0))) (.node (.node (.leaf out13028) (.leaf 0)) (.node (.leaf out13030) (.leaf 0)))) (.node (.node (.node (.leaf out13032) (.leaf 0)) (.node (.leaf 0) (.leaf out13035))) (.node (.node (.leaf 0) (.leaf out13037)) (.node (.leaf 0) (.leaf out13039))))) (.node (.node (.node (.node (.leaf out13040) (.leaf out13041)) (.node (.leaf 0) (.leaf out13043))) (.node (.node (.leaf 0) (.leaf out13045)) (.node (.leaf out13046) (.leaf out13047)))) (.node (.node (.leaf 0) (.node (.leaf out13050) (.leaf 0))) (.node (.node (.leaf out13052) (.leaf 0)) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf out13056) (.leaf out13057)) (.node (.leaf out13058) (.leaf out13059))) (.node (.node (.leaf out13060) (.leaf out13061)) (.node (.leaf out13062) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0)))

def copy66 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf copy00853)) (.node (.leaf copy00854) (.leaf copy00855)))) (.node (.node (.node (.leaf copy00856) (.leaf copy00857)) (.node (.leaf copy00858) (.leaf copy00859))) (.node (.node (.leaf copy00860) (.leaf copy00861)) (.node (.leaf copy00862) (.leaf copy00863)))))) (.leaf 0))) (.leaf 0)))) (.leaf 0)

def file66 : Decode.Files where
  edge := fileOf 392348 256 11 edge66
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start66
  out := fileOf 1043642 64 14 out66
  cstart := fileOf 392349 2048 8 cstart66
  copy := fileOf 74685 64 11 copy66
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part66 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1056,1057,1058,1059,1060,1061,1062,1063,1064,1065,1066,1067,1068,1069,1070,1071]
  | 2 => [132,133]
  | 3 => [12965,12967,12969,12972,12974,12976,12978,12979,12980,12985,12987,12989,12991,12994,12996,12997,12998,13000,13002,13007,13008,13009,13010,13013,13015,13024,13026,13028,13030,13032,13035,13037,13039,13040,13041,13043,13045,13046,13047,13050,13052,13056,13057,13058,13059,13060,13061,13062]
  | 4 => [132,133]
  | 5 => [853,854,855,856,857,858,859,860,861,862,863]
  | _ => []

def edge67 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge01072) (.leaf edge01073)) (.node (.leaf edge01074) (.leaf edge01075))) (.node (.node (.leaf edge01076) (.leaf edge01077)) (.node (.leaf edge01078) (.leaf edge01079)))) (.node (.node (.node (.leaf edge01080) (.leaf edge01081)) (.node (.leaf edge01082) (.leaf edge01083))) (.node (.node (.leaf edge01084) (.leaf edge01085)) (.node (.leaf edge01086) (.leaf edge01087))))))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))

def start67 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf start00134) (.leaf start00135)))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))

def cstart67 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf cstart00134) (.leaf cstart00135)))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))

def out67 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf out13065)) (.node (.leaf 0) (.leaf out13067))) (.node (.node (.leaf out13068) (.leaf out13069)) (.node (.leaf out13070) (.leaf 0))))) (.node (.node (.node (.node (.leaf out13072) (.leaf out13073)) (.node (.leaf out13074) (.leaf 0))) (.node (.leaf 0) (.node (.leaf out13078) (.leaf 0)))) (.node (.node (.node (.leaf out13080) (.leaf 0)) (.node (.leaf out13082) (.leaf 0))) (.node (.node (.leaf 0) (.leaf out13085)) (.node (.leaf out13086) (.leaf out13087)))))) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out13095)))) (.node (.node (.node (.leaf out13096) (.leaf out13097)) (.node (.leaf out13098) (.leaf out13099))) (.leaf 0))) (.node (.node (.node (.node (.leaf out13104) (.leaf 0)) (.node (.leaf out13106) (.leaf 0))) (.node (.leaf 0) (.node (.leaf out13110) (.leaf out13111)))) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out13117)) (.node (.leaf 0) (.leaf out13119))))))) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out13123))) (.node (.node (.leaf out13124) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out13147))) (.node (.node (.leaf out13148) (.leaf out13149)) (.node (.leaf out13150) (.leaf out13151)))))) (.node (.node (.node (.node (.node (.leaf out13152) (.leaf out13153)) (.node (.leaf out13154) (.leaf out13155))) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)))) (.leaf 0)) (.leaf 0)))

def copy67 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf copy00863)))))) (.node (.node (.node (.node (.node (.leaf copy00864) (.leaf copy00865)) (.node (.leaf copy00866) (.leaf copy00867))) (.node (.node (.leaf copy00868) (.leaf copy00869)) (.node (.leaf copy00870) (.leaf copy00871)))) (.leaf 0)) (.leaf 0)))) (.leaf 0)))) (.leaf 0)

def file67 : Decode.Files where
  edge := fileOf 392348 256 11 edge67
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start67
  out := fileOf 1043642 64 14 out67
  cstart := fileOf 392349 2048 8 cstart67
  copy := fileOf 74685 64 11 copy67
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part67 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1072,1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,1085,1086,1087]
  | 2 => [134,135]
  | 3 => [13065,13067,13068,13069,13070,13072,13073,13074,13078,13080,13082,13085,13086,13087,13095,13096,13097,13098,13099,13104,13106,13110,13111,13117,13119,13123,13124,13147,13148,13149,13150,13151,13152,13153,13154,13155]
  | 4 => [134,135]
  | 5 => [863,864,865,866,867,868,869,870,871]
  | _ => []

end
end SharedRead.Family
