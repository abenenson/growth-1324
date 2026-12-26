import Growth1324.Upper.Data.Copies.Windows.Part019
import Growth1324.Upper.Data.Copies.Windows.Part020
import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Check.Rows.Decode.RowDecoder

/-! The record files of the copy windows 82 to 85. A chunk that a window does not read is blank there, and
`partNN` lists the chunks with real records. -/
namespace SharedRead.Family
open PayTab (Tab)
open PacketJoin (fileOf mapsFile)
open WindowRaw
noncomputable section

def edge82 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf edge01312) (.leaf edge01313)) (.node (.leaf edge01314) (.leaf edge01315))) (.node (.node (.leaf edge01316) (.leaf edge01317)) (.node (.leaf edge01318) (.leaf edge01319)))) (.node (.node (.node (.leaf edge01320) (.leaf edge01321)) (.node (.leaf edge01322) (.leaf edge01323))) (.node (.node (.leaf edge01324) (.leaf edge01325)) (.node (.leaf edge01326) (.leaf edge01327))))) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0))

def start82 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf start00164) (.leaf start00165)) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0))

def cstart82 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf cstart00164) (.leaf cstart00165)) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0))

def out82 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf out14840) (.leaf out14841)) (.node (.leaf 0) (.leaf out14843))) (.node (.node (.leaf 0) (.leaf out14845)) (.leaf 0))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf out14850) (.leaf out14851))) (.node (.node (.leaf out14852) (.leaf out14853)) (.leaf 0))) (.node (.node (.node (.leaf out14856) (.leaf 0)) (.node (.leaf out14858) (.leaf 0))) (.leaf 0))) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out14867))) (.node (.node (.leaf 0) (.leaf out14869)) (.node (.leaf 0) (.leaf out14871)))) (.node (.node (.node (.leaf 0) (.leaf out14873)) (.node (.leaf 0) (.leaf out14875))) (.node (.leaf 0) (.node (.leaf out14878) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf out14880) (.leaf out14881)) (.node (.leaf out14882) (.leaf out14883))) (.node (.node (.leaf out14884) (.leaf 0)) (.node (.leaf out14886) (.leaf out14887)))) (.node (.node (.node (.leaf out14888) (.leaf out14889)) (.node (.leaf out14890) (.leaf 0))) (.node (.node (.leaf 0) (.leaf out14893)) (.node (.leaf 0) (.leaf out14895))))) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out14899))) (.node (.node (.leaf out14900) (.leaf out14901)) (.node (.leaf out14902) (.leaf out14903)))) (.node (.node (.node (.leaf out14904) (.leaf out14905)) (.node (.leaf out14906) (.leaf 0))) (.node (.node (.leaf out14908) (.leaf out14909)) (.node (.leaf out14910) (.leaf out14911))))))) (.node (.node (.node (.node (.node (.node (.leaf out14912) (.leaf out14913)) (.node (.leaf out14914) (.leaf out14915))) (.node (.node (.leaf out14916) (.leaf out14917)) (.leaf 0))) (.node (.node (.node (.leaf 0) (.leaf out14921)) (.node (.leaf 0) (.leaf out14923))) (.node (.node (.leaf out14924) (.leaf out14925)) (.node (.leaf 0) (.leaf out14927))))) (.node (.node (.node (.node (.leaf out14928) (.leaf out14929)) (.node (.leaf out14930) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0))))

def copy82 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf copy01054) (.leaf copy01055)))))) (.node (.node (.node (.node (.node (.leaf copy01056) (.leaf copy01057)) (.node (.leaf copy01058) (.leaf copy01059))) (.node (.node (.leaf copy01060) (.leaf copy01061)) (.node (.leaf copy01062) (.leaf copy01063)))) (.node (.node (.node (.leaf copy01064) (.leaf copy01065)) (.node (.leaf copy01066) (.leaf copy01067))) (.leaf 0))) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))

def file82 : Decode.Files where
  edge := fileOf 392348 256 11 edge82
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start82
  out := fileOf 1043642 64 14 out82
  cstart := fileOf 392349 2048 8 cstart82
  copy := fileOf 74685 64 11 copy82
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part82 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1312,1313,1314,1315,1316,1317,1318,1319,1320,1321,1322,1323,1324,1325,1326,1327]
  | 2 => [164,165]
  | 3 => [14840,14841,14843,14845,14850,14851,14852,14853,14856,14858,14867,14869,14871,14873,14875,14878,14880,14881,14882,14883,14884,14886,14887,14888,14889,14890,14893,14895,14899,14900,14901,14902,14903,14904,14905,14906,14908,14909,14910,14911,14912,14913,14914,14915,14916,14917,14921,14923,14924,14925,14927,14928,14929,14930]
  | 4 => [164,165]
  | 5 => [1054,1055,1056,1057,1058,1059,1060,1061,1062,1063,1064,1065,1066,1067]
  | _ => []

def edge83 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge01328) (.leaf edge01329)) (.node (.leaf edge01330) (.leaf edge01331))) (.node (.node (.leaf edge01332) (.leaf edge01333)) (.node (.leaf edge01334) (.leaf edge01335)))) (.node (.node (.node (.leaf edge01336) (.leaf edge01337)) (.node (.leaf edge01338) (.leaf edge01339))) (.node (.node (.leaf edge01340) (.leaf edge01341)) (.node (.leaf edge01342) (.leaf edge01343))))))) (.leaf 0)) (.leaf 0))) (.leaf 0))

def start83 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf start00166) (.leaf start00167)))) (.leaf 0)) (.leaf 0))) (.leaf 0))

def cstart83 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf cstart00166) (.leaf cstart00167)))) (.leaf 0)) (.leaf 0))) (.leaf 0))

def out83 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf out14938) (.leaf out14939))) (.node (.node (.leaf out14940) (.leaf out14941)) (.node (.leaf out14942) (.leaf out14943)))))) (.node (.node (.node (.node (.node (.leaf out14944) (.leaf 0)) (.node (.leaf 0) (.leaf out14947))) (.node (.node (.leaf 0) (.leaf out14949)) (.node (.leaf 0) (.leaf out14951)))) (.node (.node (.node (.leaf 0) (.leaf out14953)) (.node (.leaf out14954) (.leaf out14955))) (.leaf 0))) (.node (.node (.node (.node (.leaf out14960) (.leaf 0)) (.node (.leaf out14962) (.leaf 0))) (.node (.node (.leaf out14964) (.leaf 0)) (.node (.leaf out14966) (.leaf out14967)))) (.node (.node (.node (.leaf out14968) (.leaf 0)) (.leaf 0)) (.leaf 0)))))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out14990) (.leaf out14991))))) (.node (.node (.node (.node (.leaf out14992) (.leaf 0)) (.node (.leaf out14994) (.leaf out14995))) (.node (.node (.leaf out14996) (.leaf out14997)) (.leaf 0))) (.node (.node (.node (.leaf out15000) (.leaf 0)) (.node (.leaf out15002) (.leaf 0))) (.node (.node (.leaf out15004) (.leaf 0)) (.node (.leaf out15006) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf out15009)) (.node (.leaf out15010) (.leaf out15011))) (.node (.node (.leaf out15012) (.leaf 0)) (.node (.leaf 0) (.leaf out15015)))) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out15022) (.leaf out15023))))) (.node (.node (.node (.node (.leaf out15024) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0))) (.leaf 0))) (.leaf 0))))

def copy83 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf copy01067))) (.node (.node (.leaf copy01068) (.leaf copy01069)) (.node (.leaf copy01070) (.leaf copy01071))))) (.node (.node (.node (.node (.leaf copy01072) (.leaf copy01073)) (.node (.leaf copy01074) (.leaf 0))) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))

def file83 : Decode.Files where
  edge := fileOf 392348 256 11 edge83
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start83
  out := fileOf 1043642 64 14 out83
  cstart := fileOf 392349 2048 8 cstart83
  copy := fileOf 74685 64 11 copy83
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part83 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1328,1329,1330,1331,1332,1333,1334,1335,1336,1337,1338,1339,1340,1341,1342,1343]
  | 2 => [166,167]
  | 3 => [14938,14939,14940,14941,14942,14943,14944,14947,14949,14951,14953,14954,14955,14960,14962,14964,14966,14967,14968,14990,14991,14992,14994,14995,14996,14997,15000,15002,15004,15006,15009,15010,15011,15012,15015,15022,15023,15024]
  | 4 => [166,167]
  | 5 => [1067,1068,1069,1070,1071,1072,1073,1074]
  | _ => []

def edge84 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.leaf edge01344) (.leaf edge01345)) (.node (.leaf edge01346) (.leaf edge01347))) (.node (.node (.leaf edge01348) (.leaf edge01349)) (.node (.leaf edge01350) (.leaf edge01351)))) (.node (.node (.node (.leaf edge01352) (.leaf edge01353)) (.node (.leaf edge01354) (.leaf edge01355))) (.node (.node (.leaf edge01356) (.leaf edge01357)) (.node (.leaf edge01358) (.leaf edge01359))))) (.leaf 0)) (.leaf 0))) (.leaf 0))) (.leaf 0))

def start84 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf start00168) (.leaf start00169)) (.leaf 0)) (.leaf 0))) (.leaf 0))) (.leaf 0))

def cstart84 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf cstart00168) (.leaf cstart00169)) (.leaf 0)) (.leaf 0))) (.leaf 0))) (.leaf 0))

def out84 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.leaf out15025)) (.node (.leaf 0) (.leaf out15027))) (.node (.leaf 0) (.node (.leaf out15030) (.leaf 0)))) (.node (.node (.node (.leaf out15032) (.leaf 0)) (.node (.leaf out15034) (.leaf 0))) (.node (.node (.leaf 0) (.leaf out15037)) (.node (.leaf 0) (.leaf out15039))))))) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out15043))) (.node (.node (.leaf 0) (.leaf out15045)) (.node (.leaf 0) (.leaf out15047)))) (.node (.node (.leaf 0) (.node (.leaf out15050) (.leaf 0))) (.node (.node (.leaf out15052) (.leaf 0)) (.leaf 0)))) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out15061)) (.node (.leaf out15062) (.leaf out15063)))) (.node (.node (.node (.leaf out15064) (.leaf 0)) (.node (.leaf out15066) (.leaf 0))) (.node (.node (.leaf 0) (.leaf out15069)) (.node (.leaf 0) (.leaf out15071)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf out15073)) (.leaf 0)) (.node (.node (.leaf out15076) (.leaf out15077)) (.node (.leaf out15078) (.leaf 0)))) (.node (.node (.leaf 0) (.node (.leaf out15082) (.leaf 0))) (.node (.node (.leaf out15084) (.leaf 0)) (.node (.leaf out15086) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf out15089)) (.node (.leaf out15090) (.leaf out15091))) (.leaf 0)) (.leaf 0)))))) (.leaf 0))) (.leaf 0))))

def copy84 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf copy01074) (.leaf copy01075))) (.node (.node (.leaf copy01076) (.leaf copy01077)) (.node (.leaf copy01078) (.leaf 0)))) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))

def file84 : Decode.Files where
  edge := fileOf 392348 256 11 edge84
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start84
  out := fileOf 1043642 64 14 out84
  cstart := fileOf 392349 2048 8 cstart84
  copy := fileOf 74685 64 11 copy84
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part84 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359]
  | 2 => [168,169]
  | 3 => [15025,15027,15030,15032,15034,15037,15039,15043,15045,15047,15050,15052,15061,15062,15063,15064,15066,15069,15071,15073,15076,15077,15078,15082,15084,15086,15089,15090,15091]
  | 4 => [168,169]
  | 5 => [1074,1075,1076,1077,1078]
  | _ => []

def edge85 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge01360) (.leaf edge01361)) (.node (.leaf edge01362) (.leaf edge01363))) (.node (.node (.leaf edge01364) (.leaf edge01365)) (.node (.leaf edge01366) (.leaf edge01367)))) (.node (.node (.node (.leaf edge01368) (.leaf edge01369)) (.node (.leaf edge01370) (.leaf edge01371))) (.node (.node (.leaf edge01372) (.leaf edge01373)) (.node (.leaf edge01374) (.leaf edge01375)))))) (.leaf 0))) (.leaf 0))) (.leaf 0))

def start85 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf start00171))) (.leaf 0))) (.leaf 0))) (.leaf 0))

def cstart85 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf cstart00171))) (.leaf 0))) (.leaf 0))) (.leaf 0))

def out85 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out15149)) (.node (.leaf out15150) (.leaf out15151))))) (.node (.node (.node (.node (.leaf out15152) (.leaf out15153)) (.node (.leaf out15154) (.leaf out15155))) (.node (.node (.leaf out15156) (.leaf out15157)) (.node (.leaf out15158) (.leaf out15159)))) (.node (.node (.node (.leaf out15160) (.leaf out15161)) (.node (.leaf out15162) (.leaf out15163))) (.node (.node (.leaf out15164) (.leaf out15165)) (.node (.leaf out15166) (.leaf out15167))))))) (.node (.node (.node (.node (.node (.node (.leaf out15168) (.leaf out15169)) (.node (.leaf out15170) (.leaf out15171))) (.node (.node (.leaf out15172) (.leaf out15173)) (.node (.leaf 0) (.leaf out15175)))) (.node (.node (.node (.leaf out15176) (.leaf 0)) (.node (.leaf out15178) (.leaf out15179))) (.node (.node (.leaf out15180) (.leaf out15181)) (.node (.leaf out15182) (.leaf out15183))))) (.node (.node (.node (.node (.leaf out15184) (.leaf out15185)) (.node (.leaf out15186) (.leaf 0))) (.node (.node (.leaf out15188) (.leaf out15189)) (.node (.leaf out15190) (.leaf out15191)))) (.node (.node (.node (.leaf out15192) (.leaf out15193)) (.node (.leaf 0) (.leaf out15195))) (.node (.node (.leaf out15196) (.leaf 0)) (.node (.leaf out15198) (.leaf out15199)))))) (.node (.node (.node (.node (.node (.leaf out15200) (.leaf out15201)) (.node (.leaf out15202) (.leaf out15203))) (.node (.node (.leaf out15204) (.leaf out15205)) (.node (.leaf out15206) (.leaf 0)))) (.node (.node (.node (.leaf out15208) (.leaf out15209)) (.node (.leaf 0) (.leaf out15211))) (.node (.node (.leaf out15212) (.leaf 0)) (.node (.leaf out15214) (.leaf out15215))))) (.node (.node (.node (.node (.leaf out15216) (.leaf out15217)) (.node (.leaf 0) (.leaf out15219))) (.node (.node (.leaf out15220) (.leaf out15221)) (.node (.leaf out15222) (.leaf out15223)))) (.node (.node (.node (.leaf out15224) (.leaf out15225)) (.node (.leaf out15226) (.leaf out15227))) (.node (.node (.leaf out15228) (.leaf out15229)) (.node (.leaf out15230) (.leaf out15231)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf out15232) (.leaf out15233)) (.node (.leaf out15234) (.leaf 0))) (.node (.node (.leaf out15236) (.leaf out15237)) (.node (.leaf 0) (.leaf out15239)))) (.node (.node (.node (.leaf out15240) (.leaf 0)) (.node (.leaf out15242) (.leaf out15243))) (.node (.node (.leaf out15244) (.leaf out15245)) (.node (.leaf out15246) (.leaf out15247))))) (.node (.node (.node (.node (.leaf 0) (.leaf out15249)) (.node (.leaf out15250) (.leaf 0))) (.node (.node (.leaf out15252) (.leaf out15253)) (.node (.leaf 0) (.leaf out15255)))) (.node (.node (.node (.leaf out15256) (.leaf out15257)) (.node (.leaf out15258) (.leaf 0))) (.leaf 0)))) (.leaf 0)) (.leaf 0))))) (.leaf 0))))

def copy85 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf copy01078) (.leaf copy01079)))) (.node (.node (.node (.leaf copy01080) (.leaf copy01081)) (.node (.leaf copy01082) (.leaf copy01083))) (.node (.node (.leaf copy01084) (.leaf copy01085)) (.node (.leaf copy01086) (.leaf copy01087))))))) (.node (.node (.node (.node (.node (.node (.leaf copy01088) (.leaf copy01089)) (.node (.leaf copy01090) (.leaf copy01091))) (.node (.node (.leaf copy01092) (.leaf copy01093)) (.node (.leaf copy01094) (.leaf copy01095)))) (.node (.node (.node (.leaf copy01096) (.leaf copy01097)) (.node (.leaf copy01098) (.leaf copy01099))) (.node (.node (.leaf copy01100) (.leaf copy01101)) (.node (.leaf copy01102) (.leaf copy01103))))) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0))

def file85 : Decode.Files where
  edge := fileOf 392348 256 11 edge85
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start85
  out := fileOf 1043642 64 14 out85
  cstart := fileOf 392349 2048 8 cstart85
  copy := fileOf 74685 64 11 copy85
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part85 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371,1372,1373,1374,1375]
  | 2 => [171]
  | 3 => [15149,15150,15151,15152,15153,15154,15155,15156,15157,15158,15159,15160,15161,15162,15163,15164,15165,15166,15167,15168,15169,15170,15171,15172,15173,15175,15176,15178,15179,15180,15181,15182,15183,15184,15185,15186,15188,15189,15190,15191,15192,15193,15195,15196,15198,15199,15200,15201,15202,15203,15204,15205,15206,15208,15209,15211,15212,15214,15215,15216,15217,15219,15220,15221,15222,15223,15224,15225,15226,15227,15228,15229,15230,15231,15232,15233,15234,15236,15237,15239,15240,15242,15243,15244,15245,15246,15247,15249,15250,15252,15253,15255,15256,15257,15258]
  | 4 => [171]
  | 5 => [1078,1079,1080,1081,1082,1083,1084,1085,1086,1087,1088,1089,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,1103]
  | _ => []

end
end SharedRead.Family
