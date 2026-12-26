import Growth1324.Upper.Data.Copies.Windows.Part020
import Growth1324.Upper.Data.Copies.Windows.Part021
import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Check.Rows.Decode.RowDecoder

/-! The record files of the copy windows 86 to 91. A chunk that a window does not read is blank there, and
`partNN` lists the chunks with real records. -/
namespace SharedRead.Family
open PayTab (Tab)
open PacketJoin (fileOf mapsFile)
open WindowRaw
noncomputable section

def edge86 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf edge01376) (.leaf edge01377)) (.node (.leaf edge01378) (.leaf edge01379))) (.node (.node (.leaf edge01380) (.leaf edge01381)) (.node (.leaf edge01382) (.leaf edge01383)))) (.node (.node (.node (.leaf edge01384) (.leaf edge01385)) (.node (.leaf edge01386) (.leaf edge01387))) (.node (.node (.leaf edge01388) (.leaf edge01389)) (.node (.leaf edge01390) (.leaf edge01391))))) (.leaf 0)))) (.leaf 0))) (.leaf 0))

def start86 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf start00172) (.leaf start00173)) (.leaf 0)))) (.leaf 0))) (.leaf 0))

def cstart86 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf cstart00172) (.leaf cstart00173)) (.leaf 0)))) (.leaf 0))) (.leaf 0))

def out86 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf out15260) (.leaf out15261)) (.node (.leaf out15262) (.leaf out15263)))))) (.node (.node (.node (.node (.node (.leaf out15264) (.leaf out15265)) (.node (.leaf out15266) (.leaf out15267))) (.node (.node (.leaf out15268) (.leaf 0)) (.node (.leaf out15270) (.leaf out15271)))) (.node (.node (.node (.leaf 0) (.leaf out15273)) (.node (.leaf out15274) (.leaf 0))) (.node (.node (.leaf out15276) (.leaf out15277)) (.node (.leaf out15278) (.leaf out15279))))) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out15283))) (.node (.node (.leaf out15284) (.leaf out15285)) (.node (.leaf out15286) (.leaf out15287)))) (.node (.node (.node (.leaf out15288) (.leaf 0)) (.node (.leaf out15290) (.leaf out15291))) (.node (.node (.leaf out15292) (.leaf 0)) (.node (.leaf out15294) (.leaf out15295))))))) (.node (.node (.node (.node (.node (.node (.leaf out15296) (.leaf out15297)) (.node (.leaf out15298) (.leaf out15299))) (.node (.node (.leaf out15300) (.leaf out15301)) (.node (.leaf 0) (.leaf out15303)))) (.node (.node (.node (.leaf out15304) (.leaf out15305)) (.node (.leaf 0) (.leaf out15307))) (.node (.node (.leaf out15308) (.leaf 0)) (.node (.leaf out15310) (.leaf out15311))))) (.node (.node (.node (.node (.leaf out15312) (.leaf out15313)) (.node (.leaf out15314) (.leaf 0))) (.node (.node (.leaf out15316) (.leaf out15317)) (.node (.leaf out15318) (.leaf out15319)))) (.node (.node (.node (.leaf out15320) (.leaf out15321)) (.leaf 0)) (.node (.node (.leaf out15324) (.leaf out15325)) (.node (.leaf out15326) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf out15328) (.leaf out15329)) (.node (.leaf out15330) (.leaf out15331))) (.node (.node (.leaf out15332) (.leaf out15333)) (.node (.leaf out15334) (.leaf out15335)))) (.node (.node (.node (.leaf 0) (.leaf out15337)) (.node (.leaf out15338) (.leaf out15339))) (.node (.node (.leaf out15340) (.leaf out15341)) (.node (.leaf out15342) (.leaf 0))))) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf out15368) (.leaf out15369)) (.leaf 0)) (.node (.node (.leaf out15372) (.leaf 0)) (.node (.leaf 0) (.leaf out15375))))) (.node (.node (.node (.node (.leaf 0) (.leaf out15377)) (.leaf 0)) (.node (.node (.leaf 0) (.leaf out15381)) (.leaf 0))) (.node (.node (.node (.leaf 0) (.leaf out15385)) (.leaf 0)) (.node (.node (.leaf 0) (.leaf out15389)) (.leaf 0))))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)))))

def copy86 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf copy01103))))) (.node (.node (.node (.node (.leaf copy01104) (.leaf copy01105)) (.node (.leaf copy01106) (.leaf copy01107))) (.node (.node (.leaf copy01108) (.leaf copy01109)) (.node (.leaf copy01110) (.leaf copy01111)))) (.node (.node (.node (.leaf copy01112) (.leaf copy01113)) (.node (.leaf copy01114) (.leaf copy01115))) (.node (.node (.leaf copy01116) (.leaf copy01117)) (.node (.leaf copy01118) (.leaf copy01119)))))) (.node (.node (.node (.node (.node (.leaf copy01120) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0))

def file86 : Decode.Files where
  edge := fileOf 392348 256 11 edge86
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start86
  out := fileOf 1043642 64 14 out86
  cstart := fileOf 392349 2048 8 cstart86
  copy := fileOf 74685 64 11 copy86
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part86 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1376,1377,1378,1379,1380,1381,1382,1383,1384,1385,1386,1387,1388,1389,1390,1391]
  | 2 => [172,173]
  | 3 => [15260,15261,15262,15263,15264,15265,15266,15267,15268,15270,15271,15273,15274,15276,15277,15278,15279,15283,15284,15285,15286,15287,15288,15290,15291,15292,15294,15295,15296,15297,15298,15299,15300,15301,15303,15304,15305,15307,15308,15310,15311,15312,15313,15314,15316,15317,15318,15319,15320,15321,15324,15325,15326,15328,15329,15330,15331,15332,15333,15334,15335,15337,15338,15339,15340,15341,15342,15368,15369,15372,15375,15377,15381,15385,15389]
  | 4 => [172,173]
  | 5 => [1103,1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,1118,1119,1120]
  | _ => []

def edge87 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge01392) (.leaf edge01393)) (.node (.leaf edge01394) (.leaf edge01395))) (.node (.node (.leaf edge01396) (.leaf edge01397)) (.node (.leaf edge01398) (.leaf edge01399)))) (.node (.node (.node (.leaf edge01400) (.leaf edge01401)) (.node (.leaf edge01402) (.leaf edge01403))) (.node (.node (.leaf edge01404) (.leaf edge01405)) (.node (.leaf edge01406) (.leaf edge01407)))))))) (.leaf 0))) (.leaf 0))

def start87 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf start00174) (.leaf start00175))))) (.leaf 0))) (.leaf 0))

def cstart87 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf cstart00174) (.leaf cstart00175))))) (.leaf 0))) (.leaf 0))

def out87 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out15395))) (.node (.node (.leaf out15396) (.leaf 0)) (.leaf 0))) (.node (.node (.node (.leaf out15400) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf out15406) (.leaf 0))))) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out15411))) (.leaf 0)) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out15421)) (.leaf 0)))))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out15431)))) (.node (.node (.node (.leaf out15432) (.leaf out15433)) (.leaf 0)) (.leaf 0))) (.node (.leaf 0) (.node (.node (.node (.leaf out15448) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf out15466) (.leaf 0))) (.node (.node (.leaf 0) (.leaf out15469)) (.node (.leaf 0) (.leaf out15471))))) (.node (.node (.node (.leaf 0) (.node (.leaf out15474) (.leaf 0))) (.leaf 0)) (.leaf 0))))) (.leaf 0)) (.leaf 0)) (.leaf 0)))))

def copy87 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf copy01120) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0))

def file87 : Decode.Files where
  edge := fileOf 392348 256 11 edge87
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start87
  out := fileOf 1043642 64 14 out87
  cstart := fileOf 392349 2048 8 cstart87
  copy := fileOf 74685 64 11 copy87
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part87 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1392,1393,1394,1395,1396,1397,1398,1399,1400,1401,1402,1403,1404,1405,1406,1407]
  | 2 => [174,175]
  | 3 => [15395,15396,15400,15406,15411,15421,15431,15432,15433,15448,15466,15469,15471,15474]
  | 4 => [174,175]
  | 5 => [1120]
  | _ => []

def edge88 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.node (.leaf edge01408) (.leaf edge01409)) (.node (.leaf edge01410) (.leaf edge01411))) (.node (.node (.leaf edge01412) (.leaf edge01413)) (.node (.leaf edge01414) (.leaf edge01415)))) (.node (.node (.node (.leaf edge01416) (.leaf edge01417)) (.node (.leaf edge01418) (.leaf edge01419))) (.node (.node (.leaf edge01420) (.leaf edge01421)) (.node (.leaf edge01422) (.leaf edge01423))))) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0))

def start88 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf start00176) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0))

def cstart88 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf cstart00176) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0))

def out88 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out15526) (.leaf 0)))) (.leaf 0)) (.leaf 0))) (.leaf 0))) (.leaf 0)) (.leaf 0)))))

def copy88 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf copy01120) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0))

def file88 : Decode.Files where
  edge := fileOf 392348 256 11 edge88
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start88
  out := fileOf 1043642 64 14 out88
  cstart := fileOf 392349 2048 8 cstart88
  copy := fileOf 74685 64 11 copy88
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part88 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1408,1409,1410,1411,1412,1413,1414,1415,1416,1417,1418,1419,1420,1421,1422,1423]
  | 2 => [176]
  | 3 => [15526]
  | 4 => [176]
  | 5 => [1120]
  | _ => []

def edge89 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge01424) (.leaf edge01425)) (.node (.leaf edge01426) (.leaf edge01427))) (.node (.node (.leaf edge01428) (.leaf edge01429)) (.node (.leaf edge01430) (.leaf edge01431)))) (.node (.node (.node (.leaf edge01432) (.leaf edge01433)) (.node (.leaf edge01434) (.leaf edge01435))) (.node (.node (.leaf edge01436) (.leaf edge01437)) (.node (.leaf edge01438) (.leaf edge01439)))))) (.leaf 0)) (.leaf 0)))) (.leaf 0))

def start89 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf start00178) (.leaf 0))) (.leaf 0)) (.leaf 0)))) (.leaf 0))

def cstart89 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf cstart00178) (.leaf 0))) (.leaf 0)) (.leaf 0)))) (.leaf 0))

def out89 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out15582) (.leaf 0)))))) (.leaf 0)))) (.leaf 0)) (.leaf 0)))))

def copy89 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf copy01120) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0))

def file89 : Decode.Files where
  edge := fileOf 392348 256 11 edge89
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start89
  out := fileOf 1043642 64 14 out89
  cstart := fileOf 392349 2048 8 cstart89
  copy := fileOf 74685 64 11 copy89
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part89 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1424,1425,1426,1427,1428,1429,1430,1431,1432,1433,1434,1435,1436,1437,1438,1439]
  | 2 => [178]
  | 3 => [15582]
  | 4 => [178]
  | 5 => [1120]
  | _ => []

def edge90 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf edge01440) (.leaf edge01441)) (.node (.leaf edge01442) (.leaf edge01443))) (.node (.node (.leaf edge01444) (.leaf edge01445)) (.node (.leaf edge01446) (.leaf edge01447)))) (.node (.node (.node (.leaf edge01448) (.leaf edge01449)) (.node (.leaf edge01450) (.leaf edge01451))) (.node (.node (.leaf edge01452) (.leaf edge01453)) (.node (.leaf edge01454) (.leaf edge01455))))) (.leaf 0))) (.leaf 0)))) (.leaf 0))

def file90 : Decode.Files where
  edge := fileOf 392348 256 11 edge90
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 (.leaf 0)
  out := fileOf 1043642 64 14 (.leaf 0)
  cstart := fileOf 392349 2048 8 (.leaf 0)
  copy := fileOf 74685 64 11 (.leaf 0)
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part90 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1440,1441,1442,1443,1444,1445,1446,1447,1448,1449,1450,1451,1452,1453,1454,1455]
  | _ => []

def edge91 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge01456) (.leaf edge01457)) (.node (.leaf edge01458) (.leaf edge01459))) (.node (.node (.leaf edge01460) (.leaf edge01461)) (.node (.leaf edge01462) (.leaf edge01463)))) (.node (.node (.node (.leaf edge01464) (.leaf edge01465)) (.node (.leaf edge01466) (.leaf edge01467))) (.node (.node (.leaf edge01468) (.leaf edge01469)) (.node (.leaf edge01470) (.leaf edge01471))))))) (.leaf 0)))) (.leaf 0))

def start91 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf start00182) (.leaf start00183)))) (.leaf 0)))) (.leaf 0))

def cstart91 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf cstart00182) (.leaf cstart00183)))) (.leaf 0)))) (.leaf 0))

def out91 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out15766) (.leaf out15767)))) (.node (.node (.node (.leaf out15768) (.leaf out15769)) (.node (.leaf out15770) (.leaf out15771))) (.node (.node (.leaf out15772) (.leaf out15773)) (.node (.leaf out15774) (.leaf out15775)))))) (.node (.node (.node (.node (.node (.leaf out15776) (.leaf out15777)) (.node (.leaf out15778) (.leaf out15779))) (.node (.node (.leaf out15780) (.leaf out15781)) (.node (.leaf out15782) (.leaf out15783)))) (.node (.node (.node (.leaf out15784) (.leaf out15785)) (.node (.leaf out15786) (.leaf out15787))) (.node (.node (.leaf out15788) (.leaf out15789)) (.node (.leaf out15790) (.leaf out15791))))) (.node (.node (.node (.node (.leaf out15792) (.leaf out15793)) (.node (.leaf out15794) (.leaf out15795))) (.node (.node (.leaf out15796) (.leaf out15797)) (.node (.leaf out15798) (.leaf out15799)))) (.node (.node (.node (.leaf out15800) (.leaf out15801)) (.node (.leaf out15802) (.leaf out15803))) (.node (.node (.leaf out15804) (.leaf out15805)) (.node (.leaf out15806) (.leaf out15807))))))) (.node (.node (.node (.node (.node (.node (.leaf out15808) (.leaf out15809)) (.node (.leaf out15810) (.leaf out15811))) (.node (.node (.leaf out15812) (.leaf out15813)) (.node (.leaf out15814) (.leaf out15815)))) (.node (.node (.node (.leaf out15816) (.leaf out15817)) (.node (.leaf out15818) (.leaf 0))) (.node (.node (.leaf out15820) (.leaf out15821)) (.node (.leaf out15822) (.leaf out15823))))) (.node (.node (.node (.node (.leaf out15824) (.leaf out15825)) (.node (.leaf out15826) (.leaf out15827))) (.node (.node (.leaf out15828) (.leaf out15829)) (.node (.leaf out15830) (.leaf out15831)))) (.node (.node (.node (.leaf 0) (.leaf out15833)) (.node (.leaf out15834) (.leaf out15835))) (.node (.node (.leaf out15836) (.leaf out15837)) (.node (.leaf out15838) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf out15841)) (.node (.leaf out15842) (.leaf out15843))) (.node (.node (.leaf out15844) (.leaf out15845)) (.node (.leaf out15846) (.leaf out15847)))) (.node (.node (.node (.leaf out15848) (.leaf out15849)) (.node (.leaf out15850) (.leaf out15851))) (.node (.node (.leaf out15852) (.leaf out15853)) (.node (.leaf out15854) (.leaf out15855))))) (.node (.node (.node (.node (.leaf out15856) (.leaf out15857)) (.node (.leaf out15858) (.leaf out15859))) (.leaf 0)) (.leaf 0))))))) (.leaf 0)))))

def copy91 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf copy01120) (.leaf copy01121)) (.node (.leaf copy01122) (.leaf copy01123))) (.node (.node (.leaf copy01124) (.leaf copy01125)) (.node (.leaf copy01126) (.leaf copy01127)))) (.node (.node (.node (.leaf copy01128) (.leaf copy01129)) (.node (.leaf copy01130) (.leaf copy01131))) (.node (.node (.leaf copy01132) (.leaf copy01133)) (.node (.leaf copy01134) (.leaf copy01135))))) (.node (.node (.node (.node (.leaf copy01136) (.leaf copy01137)) (.node (.leaf copy01138) (.leaf copy01139))) (.node (.node (.leaf copy01140) (.leaf copy01141)) (.node (.leaf copy01142) (.leaf 0)))) (.leaf 0))))) (.leaf 0)) (.leaf 0)) (.leaf 0))

def file91 : Decode.Files where
  edge := fileOf 392348 256 11 edge91
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start91
  out := fileOf 1043642 64 14 out91
  cstart := fileOf 392349 2048 8 cstart91
  copy := fileOf 74685 64 11 copy91
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part91 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1456,1457,1458,1459,1460,1461,1462,1463,1464,1465,1466,1467,1468,1469,1470,1471]
  | 2 => [182,183]
  | 3 => [15766,15767,15768,15769,15770,15771,15772,15773,15774,15775,15776,15777,15778,15779,15780,15781,15782,15783,15784,15785,15786,15787,15788,15789,15790,15791,15792,15793,15794,15795,15796,15797,15798,15799,15800,15801,15802,15803,15804,15805,15806,15807,15808,15809,15810,15811,15812,15813,15814,15815,15816,15817,15818,15820,15821,15822,15823,15824,15825,15826,15827,15828,15829,15830,15831,15833,15834,15835,15836,15837,15838,15841,15842,15843,15844,15845,15846,15847,15848,15849,15850,15851,15852,15853,15854,15855,15856,15857,15858,15859]
  | 4 => [182,183]
  | 5 => [1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,1133,1134,1135,1136,1137,1138,1139,1140,1141,1142]
  | _ => []

end
end SharedRead.Family
