import Growth1324.Upper.Data.Copies.Windows.Part018
import Growth1324.Upper.Data.Copies.Windows.Part019
import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Check.Rows.Decode.RowDecoder

/-! The record files of the copy windows 77 to 81. A chunk that a window does not read is blank there, and
`partNN` lists the chunks with real records. -/
namespace SharedRead.Family
open PayTab (Tab)
open PacketJoin (fileOf mapsFile)
open WindowRaw
noncomputable section

def edge77 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge01232) (.leaf edge01233)) (.node (.leaf edge01234) (.leaf edge01235))) (.node (.node (.leaf edge01236) (.leaf edge01237)) (.node (.leaf edge01238) (.leaf edge01239)))) (.node (.node (.node (.leaf edge01240) (.leaf edge01241)) (.node (.leaf edge01242) (.leaf edge01243))) (.node (.node (.leaf edge01244) (.leaf edge01245)) (.node (.leaf edge01246) (.leaf edge01247)))))) (.leaf 0)))) (.leaf 0)) (.leaf 0))

def start77 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf start00154) (.leaf start00155))) (.leaf 0)))) (.leaf 0)) (.leaf 0))

def cstart77 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf cstart00154) (.leaf cstart00155))) (.leaf 0)))) (.leaf 0)) (.leaf 0))

def out77 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf out14345)) (.node (.leaf out14346) (.leaf 0))) (.node (.node (.leaf out14348) (.leaf 0)) (.node (.leaf 0) (.leaf out14351))))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out14358) (.leaf out14359)))) (.node (.node (.node (.leaf 0) (.leaf out14361)) (.leaf 0)) (.leaf 0)))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf out14369)) (.node (.leaf 0) (.leaf out14371))) (.node (.leaf 0) (.node (.leaf 0) (.leaf out14375)))) (.node (.node (.leaf 0) (.node (.leaf out14378) (.leaf 0))) (.node (.node (.leaf out14380) (.leaf 0)) (.node (.leaf 0) (.leaf out14383))))) (.node (.node (.node (.node (.leaf 0) (.leaf out14385)) (.node (.leaf out14386) (.leaf out14387))) (.node (.node (.leaf 0) (.leaf out14389)) (.node (.leaf 0) (.leaf out14391)))) (.leaf 0)))) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf out14402) (.leaf out14403))) (.node (.node (.leaf out14404) (.leaf out14405)) (.leaf 0))) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out14414) (.leaf 0))))) (.node (.node (.node (.node (.leaf out14416) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out14423)))) (.node (.node (.node (.leaf out14424) (.leaf out14425)) (.node (.leaf 0) (.leaf out14427))) (.node (.node (.leaf 0) (.leaf out14429)) (.node (.leaf out14430) (.leaf out14431)))))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf out14434) (.leaf 0))) (.node (.node (.leaf out14436) (.leaf 0)) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out14443))) (.node (.leaf 0) (.node (.leaf out14446) (.leaf 0))))) (.node (.node (.node (.node (.leaf out14448) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))))

def copy77 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf copy01015)))) (.node (.node (.node (.leaf copy01016) (.leaf copy01017)) (.node (.leaf copy01018) (.leaf copy01019))) (.node (.node (.leaf copy01020) (.leaf copy01021)) (.leaf 0)))))))))) (.leaf 0)

def file77 : Decode.Files where
  edge := fileOf 392348 256 11 edge77
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start77
  out := fileOf 1043642 64 14 out77
  cstart := fileOf 392349 2048 8 cstart77
  copy := fileOf 74685 64 11 copy77
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part77 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1232,1233,1234,1235,1236,1237,1238,1239,1240,1241,1242,1243,1244,1245,1246,1247]
  | 2 => [154,155]
  | 3 => [14345,14346,14348,14351,14358,14359,14361,14369,14371,14375,14378,14380,14383,14385,14386,14387,14389,14391,14402,14403,14404,14405,14414,14416,14423,14424,14425,14427,14429,14430,14431,14434,14436,14443,14446,14448]
  | 4 => [154,155]
  | 5 => [1015,1016,1017,1018,1019,1020,1021]
  | _ => []

def edge78 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf edge01248) (.leaf edge01249)) (.node (.leaf edge01250) (.leaf edge01251))) (.node (.node (.leaf edge01252) (.leaf edge01253)) (.node (.leaf edge01254) (.leaf edge01255)))) (.node (.node (.node (.leaf edge01256) (.leaf edge01257)) (.node (.leaf edge01258) (.leaf edge01259))) (.node (.node (.leaf edge01260) (.leaf edge01261)) (.node (.leaf edge01262) (.leaf edge01263))))) (.leaf 0))))) (.leaf 0)) (.leaf 0))

def start78 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf start00156) (.leaf start00157)) (.leaf 0))))) (.leaf 0)) (.leaf 0))

def cstart78 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf cstart00156) (.leaf cstart00157)) (.leaf 0))))) (.leaf 0)) (.leaf 0))

def out78 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out14453)) (.node (.leaf 0) (.leaf out14455)))) (.node (.node (.node (.leaf 0) (.leaf out14457)) (.leaf 0)) (.node (.node (.leaf out14460) (.leaf out14461)) (.node (.leaf out14462) (.leaf out14463)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf out14464) (.leaf 0)) (.node (.leaf out14466) (.leaf 0))) (.node (.node (.leaf out14468) (.leaf 0)) (.leaf 0))) (.node (.node (.node (.leaf 0) (.leaf out14473)) (.node (.leaf 0) (.leaf out14475))) (.node (.node (.leaf 0) (.leaf out14477)) (.node (.leaf out14478) (.leaf out14479))))) (.node (.node (.node (.node (.leaf 0) (.leaf out14481)) (.node (.leaf 0) (.leaf out14483))) (.node (.node (.leaf out14484) (.leaf out14485)) (.leaf 0))) (.node (.node (.node (.leaf out14488) (.leaf 0)) (.node (.leaf out14490) (.leaf 0))) (.node (.leaf 0) (.node (.leaf out14494) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf out14496) (.leaf 0)) (.node (.leaf out14498) (.leaf 0))) (.node (.node (.leaf 0) (.leaf out14501)) (.node (.leaf 0) (.leaf out14503)))) (.leaf 0)) (.node (.node (.node (.node (.leaf out14512) (.leaf 0)) (.leaf 0)) (.node (.node (.leaf 0) (.leaf out14517)) (.node (.leaf 0) (.leaf out14519)))) (.node (.node (.node (.leaf out14520) (.leaf 0)) (.node (.leaf out14522) (.leaf 0))) (.leaf 0))))) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf out14530) (.leaf 0))) (.node (.node (.leaf out14532) (.leaf 0)) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out14539))) (.node (.node (.leaf 0) (.leaf out14541)) (.leaf 0)))) (.node (.node (.node (.node (.leaf out14544) (.leaf out14545)) (.node (.leaf out14546) (.leaf out14547))) (.node (.node (.leaf out14548) (.leaf 0)) (.leaf 0))) (.leaf 0))) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0))))

def copy78 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf copy01021)) (.node (.leaf copy01022) (.leaf copy01023))))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf copy01024) (.leaf copy01025)) (.node (.leaf copy01026) (.leaf copy01027))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))

def file78 : Decode.Files where
  edge := fileOf 392348 256 11 edge78
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start78
  out := fileOf 1043642 64 14 out78
  cstart := fileOf 392349 2048 8 cstart78
  copy := fileOf 74685 64 11 copy78
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part78 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1248,1249,1250,1251,1252,1253,1254,1255,1256,1257,1258,1259,1260,1261,1262,1263]
  | 2 => [156,157]
  | 3 => [14453,14455,14457,14460,14461,14462,14463,14464,14466,14468,14473,14475,14477,14478,14479,14481,14483,14484,14485,14488,14490,14494,14496,14498,14501,14503,14512,14517,14519,14520,14522,14530,14532,14539,14541,14544,14545,14546,14547,14548]
  | 4 => [156,157]
  | 5 => [1021,1022,1023,1024,1025,1026,1027]
  | _ => []

def edge79 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge01264) (.leaf edge01265)) (.node (.leaf edge01266) (.leaf edge01267))) (.node (.node (.leaf edge01268) (.leaf edge01269)) (.node (.leaf edge01270) (.leaf edge01271)))) (.node (.node (.node (.leaf edge01272) (.leaf edge01273)) (.node (.leaf edge01274) (.leaf edge01275))) (.node (.node (.leaf edge01276) (.leaf edge01277)) (.node (.leaf edge01278) (.leaf edge01279))))))))) (.leaf 0)) (.leaf 0))

def start79 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf start00158) (.leaf start00159)))))) (.leaf 0)) (.leaf 0))

def cstart79 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf cstart00158) (.leaf cstart00159)))))) (.leaf 0)) (.leaf 0))

def out79 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out14550) (.leaf 0)))) (.node (.node (.node (.leaf out14552) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out14559)))))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf out14562) (.leaf out14563))) (.node (.node (.leaf out14564) (.leaf 0)) (.node (.leaf 0) (.leaf out14567)))) (.node (.node (.node (.leaf 0) (.leaf out14569)) (.node (.leaf 0) (.leaf out14571))) (.node (.node (.leaf 0) (.leaf out14573)) (.leaf 0)))) (.node (.node (.node (.node (.leaf out14576) (.leaf 0)) (.node (.leaf out14578) (.leaf 0))) (.node (.node (.leaf out14580) (.leaf 0)) (.node (.leaf out14582) (.leaf 0)))) (.node (.node (.node (.leaf out14584) (.leaf 0)) (.leaf 0)) (.node (.node (.leaf 0) (.leaf out14589)) (.node (.leaf 0) (.leaf out14591))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf out14593)) (.node (.leaf 0) (.leaf out14595))) (.node (.node (.leaf 0) (.leaf out14597)) (.node (.leaf out14598) (.leaf out14599)))) (.node (.node (.node (.leaf out14600) (.leaf out14601)) (.node (.leaf out14602) (.leaf 0))) (.node (.node (.leaf out14604) (.leaf 0)) (.node (.leaf out14606) (.leaf 0))))) (.node (.node (.node (.leaf 0) (.node (.leaf out14610) (.leaf out14611))) (.node (.node (.leaf out14612) (.leaf out14613)) (.leaf 0))) (.node (.node (.node (.leaf 0) (.leaf out14617)) (.node (.leaf 0) (.leaf out14619))) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.node (.node (.leaf out14628) (.leaf 0)) (.node (.leaf out14630) (.leaf 0)))) (.node (.node (.node (.leaf out14632) (.leaf 0)) (.node (.leaf out14634) (.leaf 0))) (.node (.node (.leaf out14636) (.leaf 0)) (.node (.leaf 0) (.leaf out14639))))) (.node (.node (.node (.node (.leaf 0) (.leaf out14641)) (.node (.leaf out14642) (.leaf out14643))) (.node (.node (.leaf out14644) (.leaf out14645)) (.node (.leaf 0) (.leaf out14647)))) (.leaf 0)))) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))))

def copy79 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf copy01027))) (.node (.node (.leaf copy01028) (.leaf copy01029)) (.node (.leaf copy01030) (.leaf copy01031)))) (.node (.node (.node (.leaf copy01032) (.leaf copy01033)) (.node (.leaf copy01034) (.leaf copy01035))) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))

def file79 : Decode.Files where
  edge := fileOf 392348 256 11 edge79
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start79
  out := fileOf 1043642 64 14 out79
  cstart := fileOf 392349 2048 8 cstart79
  copy := fileOf 74685 64 11 copy79
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part79 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1264,1265,1266,1267,1268,1269,1270,1271,1272,1273,1274,1275,1276,1277,1278,1279]
  | 2 => [158,159]
  | 3 => [14550,14552,14559,14562,14563,14564,14567,14569,14571,14573,14576,14578,14580,14582,14584,14589,14591,14593,14595,14597,14598,14599,14600,14601,14602,14604,14606,14610,14611,14612,14613,14617,14619,14628,14630,14632,14634,14636,14639,14641,14642,14643,14644,14645,14647]
  | 4 => [158,159]
  | 5 => [1027,1028,1029,1030,1031,1032,1033,1034,1035]
  | _ => []

def edge80 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf edge01280) (.leaf edge01281)) (.node (.leaf edge01282) (.leaf edge01283))) (.node (.node (.leaf edge01284) (.leaf edge01285)) (.node (.leaf edge01286) (.leaf edge01287)))) (.node (.node (.node (.leaf edge01288) (.leaf edge01289)) (.node (.leaf edge01290) (.leaf edge01291))) (.node (.node (.leaf edge01292) (.leaf edge01293)) (.node (.leaf edge01294) (.leaf edge01295))))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0))

def start80 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf start00160) (.leaf start00161)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0))

def cstart80 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf cstart00160) (.leaf cstart00161)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0))

def out80 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf out14649)) (.node (.leaf out14650) (.leaf out14651))) (.node (.leaf 0) (.node (.leaf out14654) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf out14656) (.leaf 0)) (.leaf 0)) (.node (.node (.leaf out14660) (.leaf out14661)) (.node (.leaf out14662) (.leaf 0)))) (.node (.node (.node (.leaf out14664) (.leaf 0)) (.node (.leaf out14666) (.leaf 0))) (.node (.node (.leaf 0) (.leaf out14669)) (.node (.leaf 0) (.leaf out14671))))) (.node (.node (.node (.node (.leaf out14672) (.leaf out14673)) (.node (.leaf 0) (.leaf out14675))) (.node (.node (.leaf out14676) (.leaf out14677)) (.node (.leaf out14678) (.leaf 0)))) (.node (.node (.leaf 0) (.node (.leaf out14682) (.leaf 0))) (.node (.node (.leaf out14684) (.leaf 0)) (.node (.leaf out14686) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf out14688) (.leaf out14689)) (.node (.leaf out14690) (.leaf 0))) (.leaf 0)) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out14699))) (.node (.node (.leaf out14700) (.leaf out14701)) (.node (.leaf 0) (.leaf out14703))))) (.node (.node (.leaf 0) (.node (.node (.leaf out14708) (.leaf 0)) (.node (.leaf out14710) (.leaf 0)))) (.node (.node (.leaf 0) (.node (.leaf out14714) (.leaf 0))) (.leaf 0)))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf out14721)) (.node (.leaf 0) (.leaf out14723))) (.node (.leaf 0) (.node (.leaf 0) (.leaf out14727)))) (.node (.node (.node (.leaf out14728) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0))))

def copy80 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf copy01035))) (.node (.node (.leaf copy01036) (.leaf copy01037)) (.node (.leaf copy01038) (.leaf copy01039))))) (.node (.node (.node (.node (.leaf copy01040) (.leaf copy01041)) (.node (.leaf copy01042) (.leaf copy01043))) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))

def file80 : Decode.Files where
  edge := fileOf 392348 256 11 edge80
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start80
  out := fileOf 1043642 64 14 out80
  cstart := fileOf 392349 2048 8 cstart80
  copy := fileOf 74685 64 11 copy80
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part80 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1280,1281,1282,1283,1284,1285,1286,1287,1288,1289,1290,1291,1292,1293,1294,1295]
  | 2 => [160,161]
  | 3 => [14649,14650,14651,14654,14656,14660,14661,14662,14664,14666,14669,14671,14672,14673,14675,14676,14677,14678,14682,14684,14686,14688,14689,14690,14699,14700,14701,14703,14708,14710,14714,14721,14723,14727,14728]
  | 4 => [160,161]
  | 5 => [1035,1036,1037,1038,1039,1040,1041,1042,1043]
  | _ => []

def edge81 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge01296) (.leaf edge01297)) (.node (.leaf edge01298) (.leaf edge01299))) (.node (.node (.leaf edge01300) (.leaf edge01301)) (.node (.leaf edge01302) (.leaf edge01303)))) (.node (.node (.node (.leaf edge01304) (.leaf edge01305)) (.node (.leaf edge01306) (.leaf edge01307))) (.node (.node (.leaf edge01308) (.leaf edge01309)) (.node (.leaf edge01310) (.leaf edge01311)))))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0))

def start81 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf start00162) (.leaf start00163))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0))

def cstart81 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf cstart00162) (.leaf cstart00163))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0))

def out81 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out14751)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf out14753)) (.node (.leaf 0) (.leaf out14755))) (.node (.node (.leaf 0) (.leaf out14757)) (.node (.leaf 0) (.leaf out14759)))) (.node (.node (.node (.leaf 0) (.leaf out14761)) (.node (.leaf 0) (.leaf out14763))) (.node (.node (.leaf out14764) (.leaf out14765)) (.node (.leaf out14766) (.leaf out14767))))) (.node (.node (.node (.node (.leaf 0) (.leaf out14769)) (.node (.leaf out14770) (.leaf out14771))) (.node (.leaf 0) (.node (.leaf out14774) (.leaf 0)))) (.node (.node (.node (.leaf out14776) (.leaf 0)) (.node (.leaf out14778) (.leaf 0))) (.node (.node (.leaf out14780) (.leaf 0)) (.node (.leaf 0) (.leaf out14783))))))) (.node (.node (.node (.node (.node (.node (.leaf out14784) (.leaf out14785)) (.node (.leaf out14786) (.leaf out14787))) (.node (.node (.leaf 0) (.leaf out14789)) (.node (.leaf 0) (.leaf out14791)))) (.node (.leaf 0) (.node (.node (.leaf out14796) (.leaf 0)) (.node (.leaf out14798) (.leaf 0))))) (.node (.node (.node (.node (.leaf out14800) (.leaf out14801)) (.node (.leaf out14802) (.leaf out14803))) (.node (.node (.leaf out14804) (.leaf 0)) (.node (.leaf out14806) (.leaf 0)))) (.node (.node (.node (.leaf out14808) (.leaf 0)) (.node (.leaf out14810) (.leaf 0))) (.node (.node (.leaf out14812) (.leaf 0)) (.node (.leaf 0) (.leaf out14815)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf out14817)) (.node (.leaf out14818) (.leaf out14819))) (.node (.node (.leaf 0) (.leaf out14821)) (.node (.leaf out14822) (.leaf out14823)))) (.node (.leaf 0) (.node (.node (.leaf out14828) (.leaf 0)) (.node (.leaf out14830) (.leaf 0))))) (.node (.node (.node (.node (.leaf out14832) (.leaf 0)) (.node (.leaf out14834) (.leaf 0))) (.node (.node (.leaf out14836) (.leaf out14837)) (.node (.leaf 0) (.leaf out14839)))) (.leaf 0))))))) (.leaf 0)) (.leaf 0))))

def copy81 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf copy01043))) (.node (.node (.leaf copy01044) (.leaf copy01045)) (.node (.leaf copy01046) (.leaf copy01047)))) (.node (.node (.node (.leaf copy01048) (.leaf copy01049)) (.node (.leaf copy01050) (.leaf copy01051))) (.node (.node (.leaf copy01052) (.leaf copy01053)) (.node (.leaf copy01054) (.leaf 0)))))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))

def file81 : Decode.Files where
  edge := fileOf 392348 256 11 edge81
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start81
  out := fileOf 1043642 64 14 out81
  cstart := fileOf 392349 2048 8 cstart81
  copy := fileOf 74685 64 11 copy81
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part81 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1296,1297,1298,1299,1300,1301,1302,1303,1304,1305,1306,1307,1308,1309,1310,1311]
  | 2 => [162,163]
  | 3 => [14751,14753,14755,14757,14759,14761,14763,14764,14765,14766,14767,14769,14770,14771,14774,14776,14778,14780,14783,14784,14785,14786,14787,14789,14791,14796,14798,14800,14801,14802,14803,14804,14806,14808,14810,14812,14815,14817,14818,14819,14821,14822,14823,14828,14830,14832,14834,14836,14837,14839]
  | 4 => [162,163]
  | 5 => [1043,1044,1045,1046,1047,1048,1049,1050,1051,1052,1053,1054]
  | _ => []

end
end SharedRead.Family
