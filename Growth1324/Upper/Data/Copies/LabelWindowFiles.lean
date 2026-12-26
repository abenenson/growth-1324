import Growth1324.Upper.Data.Copies.LabelWindow
import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Check.Rows.Decode.RowDecoder

/-! The record files of copy window 2 and of the label marks. Chunks that no check reads are blank, so nothing may be
concluded from them: `copyParts` and `markParts` list the chunks that hold real records. -/
namespace SharedRead
open PayTab (Tab)
open PacketJoin (fileOf mapsFile)
open WindowRaw
noncomputable section

def edgeTree : Tab ℕ :=
  .node (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf edge00032) (.leaf edge00033)) (.node (.leaf edge00034) (.leaf edge00035))) (.node (.node (.leaf edge00036) (.leaf edge00037)) (.node (.leaf edge00038) (.leaf edge00039)))) (.node (.node (.node (.leaf edge00040) (.leaf edge00041)) (.node (.leaf edge00042) (.leaf edge00043))) (.node (.node (.leaf edge00044) (.leaf edge00045)) (.node (.leaf edge00046) (.leaf edge00047))))) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)

def startTree : Tab ℕ :=
  .node (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf start00004) (.leaf start00005)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)

def cstartTree : Tab ℕ :=
  .node (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf cstart00004) (.leaf cstart00005)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)

def outTree : Tab ℕ :=
  .node (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out01099))) (.node (.node (.leaf 0) (.leaf out01101)) (.node (.leaf out01102) (.leaf out01103))))) (.node (.node (.node (.node (.leaf out01104) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.node (.node (.node (.leaf out01112) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out01119)))))) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out01127)))) (.leaf 0)) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out01141)) (.leaf 0))) (.node (.leaf 0) (.node (.node (.leaf out01148) (.leaf out01149)) (.leaf 0))))))) (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf out01156) (.leaf out01157)) (.leaf 0))) (.leaf 0)) (.node (.node (.node (.leaf 0) (.node (.leaf out01170) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.node (.node (.node (.node (.node (.leaf out01184) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out01191)))) (.node (.node (.node (.leaf out01192) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.node (.node (.node (.node (.leaf out01200) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf out01206) (.leaf out01207)))) (.node (.node (.node (.leaf 0) (.leaf out01209)) (.node (.leaf out01210) (.leaf 0))) (.node (.node (.leaf out01212) (.leaf out01213)) (.node (.leaf out01214) (.leaf out01215))))))) (.node (.node (.node (.node (.node (.node (.leaf out01216) (.leaf out01217)) (.node (.leaf out01218) (.leaf out01219))) (.node (.node (.leaf out01220) (.leaf out01221)) (.node (.leaf 0) (.leaf out01223)))) (.node (.node (.node (.leaf 0) (.leaf out01225)) (.node (.leaf out01226) (.leaf 0))) (.leaf 0))) (.node (.node (.node (.node (.leaf 0) (.leaf out01233)) (.node (.leaf out01234) (.leaf out01235))) (.node (.node (.leaf 0) (.leaf out01237)) (.node (.leaf out01238) (.leaf 0)))) (.node (.node (.node (.leaf out01240) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out01247)))))) (.node (.node (.node (.node (.node (.leaf out01248) (.leaf out01249)) (.leaf 0)) (.node (.node (.leaf out01252) (.leaf 0)) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out01259))) (.node (.node (.leaf 0) (.leaf out01261)) (.leaf 0)))) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out01269)) (.leaf 0))) (.node (.leaf 0) (.node (.node (.leaf out01276) (.leaf 0)) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out01291))) (.node (.node (.leaf 0) (.leaf out01293)) (.node (.leaf out01294) (.leaf out01295))))) (.node (.node (.node (.node (.leaf out01296) (.leaf 0)) (.node (.leaf 0) (.leaf out01299))) (.node (.node (.leaf out01300) (.leaf 0)) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out01307))) (.node (.node (.leaf 0) (.leaf out01309)) (.node (.leaf 0) (.leaf out01311)))))) (.node (.node (.node (.node (.node (.leaf out01312) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.node (.node (.node (.leaf out01320) (.leaf 0)) (.node (.leaf out01322) (.leaf 0))) (.leaf 0))) (.node (.node (.node (.node (.leaf 0) (.leaf out01329)) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out01351)))) (.node (.node (.node (.leaf out01352) (.leaf 0)) (.node (.leaf out01354) (.leaf 0))) (.node (.node (.leaf out01356) (.leaf 0)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out01363))) (.leaf 0)) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out01371))) (.leaf 0)))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf out01378) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.node (.node (.node (.node (.leaf 0) (.leaf out01393)) (.leaf 0)) (.leaf 0)) (.node (.node (.node (.leaf out01400) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out01407)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf out01408) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out01422) (.leaf 0))))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out01430) (.leaf 0)))) (.leaf 0))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out01443))) (.node (.node (.leaf out01444) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.node (.node (.node (.node (.leaf 0) (.leaf out01457)) (.node (.leaf out01458) (.leaf 0))) (.node (.node (.leaf out01460) (.leaf out01461)) (.node (.leaf 0) (.leaf out01463)))) (.node (.node (.node (.leaf out01464) (.leaf out01465)) (.node (.leaf out01466) (.leaf out01467))) (.node (.node (.leaf 0) (.leaf out01469)) (.node (.leaf out01470) (.leaf out01471))))))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out01479)))) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out01487))))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out01494) (.leaf 0)))) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out01502) (.leaf 0)))))) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out01510) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.leaf out01516) (.leaf 0)) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out01531))) (.leaf 0)))))))) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)

def copyTree : Tab ℕ :=
  .node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf copy00180) (.leaf copy00181)) (.node (.leaf copy00182) (.leaf copy00183)))) (.node (.node (.node (.leaf copy00184) (.leaf copy00185)) (.node (.leaf copy00186) (.leaf copy00187))) (.node (.node (.leaf copy00188) (.leaf copy00189)) (.node (.leaf copy00190) (.leaf 0))))))) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)

def labcTree : Tab ℕ :=
  .node (.node (.leaf labc00000) (.leaf labc00001)) (.node (.leaf labc00002) (.leaf labc00003))

/-- Sizes and chunk sizes of all nine files, and the real chunks listed below. -/
def records : Decode.Files where
  edge := fileOf 392348 256 11 edgeTree
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 startTree
  out := fileOf 1043642 64 14 outTree
  cstart := fileOf 392349 2048 8 cstartTree
  copy := fileOf 74685 64 11 copyTree
  label := ⟨6918,64,fun _ => 0⟩
  labc := fileOf 6919 2048 2 labcTree
  maps := mapsFile

/-- The chunks that the copy tests of blocks 8192 to 12287 read, by file number. -/
def copyParts (i : ℕ) : List ℕ :=
  match i with
  | 0 => [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]
  | 2 => [4,5]
  | 3 => [1099,1101,1102,1103,1104,1112,1119,1127,1141,1148,1149,1156,1157,1170,1184,1191,1192,1200,1206,1207,1209,1210,1212,1213,1214,1215,1216,1217,1218,1219,1220,1221,1223,1225,1226,1233,1234,1235,1237,1238,1240,1247,1248,1249,1252,1259,1261,1269,1276,1291,1293,1294,1295,1296,1299,1300,1307,1309,1311,1312,1320,1322,1329,1351,1352,1354,1356,1363,1371,1378,1393,1400,1407,1408,1422,1430,1443,1444,1457,1458,1460,1461,1463,1464,1465,1466,1467,1469,1470,1471,1479,1487,1494,1502,1510,1516,1531]
  | 4 => [4,5]
  | 5 => [180,181,182,183,184,185,186,187,188,189,190]
  | _ => []

/-- All chunks of the label marks. -/
def markParts (i : ℕ) : List ℕ :=
  match i with
  | 7 => [0,1,2,3]
  | _ => []

end
end SharedRead
