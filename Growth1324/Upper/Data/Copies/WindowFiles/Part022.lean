import Growth1324.Upper.Data.Copies.Windows.Part021
import Growth1324.Upper.Data.Copies.Windows.Part022
import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Check.Rows.Decode.RowDecoder

/-! The record files of the copy windows 92 to 95. A chunk that a window does not read is blank there, and
`partNN` lists the chunks with real records. -/
namespace SharedRead.Family
open PayTab (Tab)
open PacketJoin (fileOf mapsFile)
open WindowRaw
noncomputable section

def edge92 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.leaf edge01472) (.leaf edge01473)) (.node (.leaf edge01474) (.leaf edge01475))) (.node (.node (.leaf edge01476) (.leaf edge01477)) (.node (.leaf edge01478) (.leaf edge01479)))) (.node (.node (.node (.leaf edge01480) (.leaf edge01481)) (.node (.leaf edge01482) (.leaf edge01483))) (.node (.node (.leaf edge01484) (.leaf edge01485)) (.node (.leaf edge01486) (.leaf edge01487))))) (.leaf 0)) (.leaf 0))))) (.leaf 0))

def start92 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf start00184) (.leaf start00185)) (.leaf 0)) (.leaf 0))))) (.leaf 0))

def cstart92 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf cstart00184) (.leaf cstart00185)) (.leaf 0)) (.leaf 0))))) (.leaf 0))

def out92 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf out15860) (.leaf out15861)) (.node (.leaf 0) (.leaf out15863)))) (.node (.node (.node (.leaf out15864) (.leaf out15865)) (.node (.leaf out15866) (.leaf out15867))) (.node (.node (.leaf out15868) (.leaf out15869)) (.node (.leaf out15870) (.leaf out15871)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf out15872) (.leaf out15873)) (.node (.leaf out15874) (.leaf 0))) (.node (.node (.leaf out15876) (.leaf out15877)) (.node (.leaf out15878) (.leaf out15879)))) (.node (.node (.node (.leaf out15880) (.leaf out15881)) (.leaf 0)) (.node (.node (.leaf out15884) (.leaf out15885)) (.node (.leaf out15886) (.leaf out15887))))) (.node (.node (.node (.node (.leaf out15888) (.leaf out15889)) (.node (.leaf out15890) (.leaf out15891))) (.node (.node (.leaf out15892) (.leaf out15893)) (.node (.leaf out15894) (.leaf out15895)))) (.node (.node (.node (.leaf out15896) (.leaf out15897)) (.node (.leaf out15898) (.leaf out15899))) (.node (.node (.leaf out15900) (.leaf out15901)) (.node (.leaf out15902) (.leaf out15903)))))) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out15911)))) (.node (.node (.node (.leaf out15912) (.leaf out15913)) (.node (.leaf out15914) (.leaf out15915))) (.node (.node (.leaf out15916) (.leaf out15917)) (.node (.leaf out15918) (.leaf out15919))))) (.node (.node (.node (.node (.leaf out15920) (.leaf out15921)) (.node (.leaf out15922) (.leaf out15923))) (.node (.node (.leaf out15924) (.leaf out15925)) (.node (.leaf out15926) (.leaf out15927)))) (.node (.node (.node (.leaf out15928) (.leaf out15929)) (.node (.leaf out15930) (.leaf out15931))) (.node (.node (.leaf out15932) (.leaf out15933)) (.node (.leaf out15934) (.leaf out15935))))))) (.node (.node (.node (.node (.node (.node (.leaf out15936) (.leaf out15937)) (.node (.leaf out15938) (.leaf out15939))) (.node (.node (.leaf out15940) (.leaf out15941)) (.node (.leaf out15942) (.leaf out15943)))) (.node (.node (.node (.leaf out15944) (.leaf out15945)) (.node (.leaf out15946) (.leaf out15947))) (.node (.node (.leaf out15948) (.leaf out15949)) (.node (.leaf out15950) (.leaf out15951))))) (.node (.node (.node (.node (.leaf out15952) (.leaf 0)) (.node (.leaf 0) (.leaf out15955))) (.node (.node (.leaf out15956) (.leaf out15957)) (.node (.leaf out15958) (.leaf out15959)))) (.node (.node (.node (.leaf out15960) (.leaf out15961)) (.node (.leaf out15962) (.leaf out15963))) (.node (.node (.leaf out15964) (.leaf out15965)) (.node (.leaf out15966) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf out15968) (.leaf out15969)) (.node (.leaf out15970) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0))))))

def copy92 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf copy01142) (.leaf copy01143)))) (.node (.node (.node (.leaf copy01144) (.leaf copy01145)) (.node (.leaf copy01146) (.leaf copy01147))) (.node (.node (.leaf copy01148) (.leaf copy01149)) (.node (.leaf copy01150) (.leaf copy01151)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf copy01152) (.leaf copy01153)) (.node (.leaf copy01154) (.leaf copy01155))) (.node (.node (.leaf copy01156) (.leaf copy01157)) (.node (.leaf copy01158) (.leaf copy01159)))) (.node (.node (.node (.leaf copy01160) (.leaf copy01161)) (.node (.leaf copy01162) (.leaf copy01163))) (.node (.node (.leaf copy01164) (.leaf copy01165)) (.node (.leaf copy01166) (.leaf 0))))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))

def file92 : Decode.Files where
  edge := fileOf 392348 256 11 edge92
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start92
  out := fileOf 1043642 64 14 out92
  cstart := fileOf 392349 2048 8 cstart92
  copy := fileOf 74685 64 11 copy92
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part92 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1472,1473,1474,1475,1476,1477,1478,1479,1480,1481,1482,1483,1484,1485,1486,1487]
  | 2 => [184,185]
  | 3 => [15860,15861,15863,15864,15865,15866,15867,15868,15869,15870,15871,15872,15873,15874,15876,15877,15878,15879,15880,15881,15884,15885,15886,15887,15888,15889,15890,15891,15892,15893,15894,15895,15896,15897,15898,15899,15900,15901,15902,15903,15911,15912,15913,15914,15915,15916,15917,15918,15919,15920,15921,15922,15923,15924,15925,15926,15927,15928,15929,15930,15931,15932,15933,15934,15935,15936,15937,15938,15939,15940,15941,15942,15943,15944,15945,15946,15947,15948,15949,15950,15951,15952,15955,15956,15957,15958,15959,15960,15961,15962,15963,15964,15965,15966,15968,15969,15970]
  | 4 => [184,185]
  | 5 => [1142,1143,1144,1145,1146,1147,1148,1149,1150,1151,1152,1153,1154,1155,1156,1157,1158,1159,1160,1161,1162,1163,1164,1165,1166]
  | _ => []

def edge93 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge01488) (.leaf edge01489)) (.node (.leaf edge01490) (.leaf edge01491))) (.node (.node (.leaf edge01492) (.leaf edge01493)) (.node (.leaf edge01494) (.leaf edge01495)))) (.node (.node (.node (.leaf edge01496) (.leaf edge01497)) (.node (.leaf edge01498) (.leaf edge01499))) (.node (.node (.leaf edge01500) (.leaf edge01501)) (.node (.leaf edge01502) (.leaf edge01503)))))) (.leaf 0))))) (.leaf 0))

def start93 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf start00186) (.leaf 0))) (.leaf 0))))) (.leaf 0))

def cstart93 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf cstart00186) (.leaf 0))) (.leaf 0))))) (.leaf 0))

def out93 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf out15970) (.leaf out15971))) (.node (.node (.leaf out15972) (.leaf out15973)) (.leaf 0))) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0))))))

def copy93 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf copy01166) (.leaf 0))))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))

def file93 : Decode.Files where
  edge := fileOf 392348 256 11 edge93
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start93
  out := fileOf 1043642 64 14 out93
  cstart := fileOf 392349 2048 8 cstart93
  copy := fileOf 74685 64 11 copy93
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part93 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1488,1489,1490,1491,1492,1493,1494,1495,1496,1497,1498,1499,1500,1501,1502,1503]
  | 2 => [186]
  | 3 => [15970,15971,15972,15973]
  | 4 => [186]
  | 5 => [1166]
  | _ => []

def edge94 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf edge01504) (.leaf edge01505)) (.node (.leaf edge01506) (.leaf edge01507))) (.node (.node (.leaf edge01508) (.leaf edge01509)) (.node (.leaf edge01510) (.leaf edge01511)))) (.node (.node (.node (.leaf edge01512) (.leaf edge01513)) (.node (.leaf edge01514) (.leaf edge01515))) (.node (.node (.leaf edge01516) (.leaf edge01517)) (.node (.leaf edge01518) (.leaf edge01519))))) (.leaf 0)))))) (.leaf 0))

def file94 : Decode.Files where
  edge := fileOf 392348 256 11 edge94
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 (.leaf 0)
  out := fileOf 1043642 64 14 (.leaf 0)
  cstart := fileOf 392349 2048 8 (.leaf 0)
  copy := fileOf 74685 64 11 (.leaf 0)
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part94 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1504,1505,1506,1507,1508,1509,1510,1511,1512,1513,1514,1515,1516,1517,1518,1519]
  | _ => []

def edge95 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge01520) (.leaf edge01521)) (.node (.leaf edge01522) (.leaf edge01523))) (.node (.node (.leaf edge01524) (.leaf edge01525)) (.node (.leaf edge01526) (.leaf edge01527)))) (.node (.node (.node (.leaf edge01528) (.leaf edge01529)) (.node (.leaf edge01530) (.leaf edge01531))) (.node (.node (.leaf edge01532) (.leaf 0)) (.leaf 0))))))))) (.leaf 0))

def file95 : Decode.Files where
  edge := fileOf 392348 256 11 edge95
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 (.leaf 0)
  out := fileOf 1043642 64 14 (.leaf 0)
  cstart := fileOf 392349 2048 8 (.leaf 0)
  copy := fileOf 74685 64 11 (.leaf 0)
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part95 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1520,1521,1522,1523,1524,1525,1526,1527,1528,1529,1530,1531,1532]
  | _ => []

end
end SharedRead.Family
