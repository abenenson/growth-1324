import Growth1324.Upper.Data.Copies.Windows.Part013
import Growth1324.Upper.Data.Copies.Windows.Part014
import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Check.Rows.Decode.RowDecoder

/-! The record files of the copy windows 57 to 62. A chunk that a window does not read is blank there, and
`partNN` lists the chunks with real records. -/
namespace SharedRead.Family
open PayTab (Tab)
open PacketJoin (fileOf mapsFile)
open WindowRaw
noncomputable section

def edge57 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00912) (.leaf edge00913)) (.node (.leaf edge00914) (.leaf edge00915))) (.node (.node (.leaf edge00916) (.leaf edge00917)) (.node (.leaf edge00918) (.leaf edge00919)))) (.node (.node (.node (.leaf edge00920) (.leaf edge00921)) (.node (.leaf edge00922) (.leaf edge00923))) (.node (.node (.leaf edge00924) (.leaf edge00925)) (.node (.leaf edge00926) (.leaf edge00927)))))) (.leaf 0)) (.leaf 0))))) (.leaf 0)

def start57 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf start00114) (.leaf start00115))) (.leaf 0)) (.leaf 0))))) (.leaf 0)

def cstart57 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf cstart00114) (.leaf cstart00115))) (.leaf 0)) (.leaf 0))))) (.leaf 0)

def out57 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf out11844) (.leaf out11845)) (.leaf 0))) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out11853)) (.node (.leaf out11854) (.leaf out11855))))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out11862) (.leaf out11863)))) (.leaf 0))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf out11874) (.leaf out11875))) (.node (.node (.leaf out11876) (.leaf 0)) (.leaf 0))) (.node (.leaf 0) (.node (.node (.leaf out11884) (.leaf 0)) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf out11897)) (.node (.leaf out11898) (.leaf out11899))) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out11910) (.leaf out11911)))) (.node (.node (.node (.leaf out11912) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf out11929)) (.node (.leaf out11930) (.leaf out11931))) (.leaf 0)))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf out11937)) (.node (.leaf out11938) (.leaf out11939))) (.leaf 0)) (.node (.node (.leaf 0) (.node (.leaf out11946) (.leaf out11947))) (.leaf 0))) (.node (.node (.node (.leaf 0) (.node (.leaf out11954) (.leaf out11955))) (.leaf 0)) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out11963))) (.node (.node (.leaf out11964) (.leaf out11965)) (.leaf 0)))))) (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf out11972) (.leaf out11973)) (.leaf 0))) (.leaf 0)) (.node (.node (.node (.node (.leaf out11984) (.leaf out11985)) (.node (.leaf out11986) (.leaf 0))) (.leaf 0)) (.node (.node (.node (.leaf 0) (.leaf out11993)) (.node (.leaf out11994) (.leaf out11995))) (.leaf 0)))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf out12001)) (.node (.leaf out12002) (.leaf out12003))) (.leaf 0)) (.node (.node (.leaf 0) (.node (.leaf out12010) (.leaf out12011))) (.node (.node (.leaf out12012) (.leaf 0)) (.leaf 0)))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out12023)))) (.node (.node (.node (.leaf out12024) (.leaf out12025)) (.node (.leaf out12026) (.leaf 0))) (.leaf 0))))))) (.leaf 0))))) (.leaf 0))

def copy57 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf copy00811))) (.node (.node (.leaf copy00812) (.leaf copy00813)) (.node (.leaf copy00814) (.leaf copy00815))))) (.node (.node (.node (.node (.leaf copy00816) (.leaf copy00817)) (.node (.leaf copy00818) (.leaf copy00819))) (.node (.node (.leaf copy00820) (.leaf copy00821)) (.node (.leaf copy00822) (.leaf copy00823)))) (.node (.node (.node (.leaf copy00824) (.leaf 0)) (.leaf 0)) (.leaf 0))))) (.leaf 0)) (.leaf 0)))) (.leaf 0)

def file57 : Decode.Files where
  edge := fileOf 392348 256 11 edge57
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start57
  out := fileOf 1043642 64 14 out57
  cstart := fileOf 392349 2048 8 cstart57
  copy := fileOf 74685 64 11 copy57
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part57 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [912,913,914,915,916,917,918,919,920,921,922,923,924,925,926,927]
  | 2 => [114,115]
  | 3 => [11844,11845,11853,11854,11855,11862,11863,11874,11875,11876,11884,11897,11898,11899,11910,11911,11912,11929,11930,11931,11937,11938,11939,11946,11947,11954,11955,11963,11964,11965,11972,11973,11984,11985,11986,11993,11994,11995,12001,12002,12003,12010,12011,12012,12023,12024,12025,12026]
  | 4 => [114,115]
  | 5 => [811,812,813,814,815,816,817,818,819,820,821,822,823,824]
  | _ => []

def edge58 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf edge00928) (.leaf edge00929)) (.node (.leaf edge00930) (.leaf edge00931))) (.node (.node (.leaf edge00932) (.leaf edge00933)) (.node (.leaf edge00934) (.leaf edge00935)))) (.node (.node (.node (.leaf edge00936) (.leaf edge00937)) (.node (.leaf edge00938) (.leaf edge00939))) (.node (.node (.leaf edge00940) (.leaf edge00941)) (.node (.leaf edge00942) (.leaf edge00943))))) (.leaf 0))) (.leaf 0))))) (.leaf 0)

def start58 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf start00116) (.leaf start00117)) (.leaf 0))) (.leaf 0))))) (.leaf 0)

def cstart58 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf cstart00116) (.leaf cstart00117)) (.leaf 0))) (.leaf 0))))) (.leaf 0)

def out58 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf out12032) (.leaf out12033)) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out12045)) (.node (.leaf out12046) (.leaf out12047))))) (.node (.node (.node (.node (.leaf out12048) (.leaf out12049)) (.leaf 0)) (.leaf 0)) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out12059))) (.node (.node (.leaf out12060) (.leaf 0)) (.leaf 0))))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out12078) (.leaf out12079))))) (.node (.node (.node (.node (.leaf out12080) (.leaf out12081)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf out12086) (.leaf out12087)))) (.node (.node (.node (.leaf out12088) (.leaf out12089)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out12095))))))) (.node (.node (.node (.node (.node (.node (.leaf out12096) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out12109)) (.node (.leaf out12110) (.leaf 0))))) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf out12122) (.leaf out12123))) (.leaf 0)))) (.node (.node (.leaf 0) (.node (.node (.node (.leaf out12136) (.leaf out12137)) (.leaf 0)) (.leaf 0))) (.leaf 0)))) (.leaf 0)))))) (.leaf 0))

def copy58 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf copy00824) (.leaf copy00825)) (.node (.leaf copy00826) (.leaf copy00827))) (.node (.node (.leaf copy00828) (.leaf 0)) (.leaf 0)))))) (.leaf 0)) (.leaf 0)))) (.leaf 0)

def file58 : Decode.Files where
  edge := fileOf 392348 256 11 edge58
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start58
  out := fileOf 1043642 64 14 out58
  cstart := fileOf 392349 2048 8 cstart58
  copy := fileOf 74685 64 11 copy58
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part58 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [928,929,930,931,932,933,934,935,936,937,938,939,940,941,942,943]
  | 2 => [116,117]
  | 3 => [12032,12033,12045,12046,12047,12048,12049,12059,12060,12078,12079,12080,12081,12086,12087,12088,12089,12095,12096,12109,12110,12122,12123,12136,12137]
  | 4 => [116,117]
  | 5 => [824,825,826,827,828]
  | _ => []

def edge59 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00944) (.leaf edge00945)) (.node (.leaf edge00946) (.leaf edge00947))) (.node (.node (.leaf edge00948) (.leaf edge00949)) (.node (.leaf edge00950) (.leaf edge00951)))) (.node (.node (.node (.leaf edge00952) (.leaf edge00953)) (.node (.leaf edge00954) (.leaf edge00955))) (.node (.node (.leaf edge00956) (.leaf edge00957)) (.node (.leaf edge00958) (.leaf edge00959))))))) (.leaf 0))))) (.leaf 0)

def start59 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf start00118) (.leaf start00119)))) (.leaf 0))))) (.leaf 0)

def cstart59 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf cstart00118) (.leaf cstart00119)))) (.leaf 0))))) (.leaf 0)

def out59 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out12155))) (.node (.node (.leaf out12156) (.leaf 0)) (.leaf 0))))))) (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf out12168) (.leaf out12169)) (.node (.leaf out12170) (.leaf out12171))) (.node (.node (.leaf out12172) (.leaf 0)) (.node (.leaf 0) (.leaf out12175))))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out12182) (.leaf out12183)))) (.node (.node (.node (.leaf out12184) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf out12202) (.leaf out12203))) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out12215)))) (.node (.node (.node (.leaf out12216) (.leaf 0)) (.leaf 0)) (.leaf 0))))) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out12246) (.leaf out12247)))) (.node (.node (.node (.leaf out12248) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out12255)))))) (.node (.node (.node (.node (.node (.leaf out12256) (.leaf out12257)) (.node (.leaf out12258) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0))))))))) (.leaf 0))

def copy59 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf copy00828) (.leaf copy00829)) (.node (.leaf copy00830) (.leaf copy00831))))))) (.leaf 0)) (.leaf 0)))) (.leaf 0)

def file59 : Decode.Files where
  edge := fileOf 392348 256 11 edge59
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start59
  out := fileOf 1043642 64 14 out59
  cstart := fileOf 392349 2048 8 cstart59
  copy := fileOf 74685 64 11 copy59
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part59 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [944,945,946,947,948,949,950,951,952,953,954,955,956,957,958,959]
  | 2 => [118,119]
  | 3 => [12155,12156,12168,12169,12170,12171,12172,12175,12182,12183,12184,12202,12203,12215,12216,12246,12247,12248,12255,12256,12257,12258]
  | 4 => [118,119]
  | 5 => [828,829,830,831]
  | _ => []

def edge60 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.leaf edge00960) (.leaf edge00961)) (.node (.leaf edge00962) (.leaf edge00963))) (.node (.node (.leaf edge00964) (.leaf edge00965)) (.node (.leaf edge00966) (.leaf edge00967)))) (.node (.node (.node (.leaf edge00968) (.leaf edge00969)) (.node (.leaf edge00970) (.leaf edge00971))) (.node (.node (.leaf edge00972) (.leaf edge00973)) (.node (.leaf edge00974) (.leaf edge00975))))) (.leaf 0)) (.leaf 0)))))) (.leaf 0)

def start60 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf start00120) (.leaf start00121)) (.leaf 0)) (.leaf 0)))))) (.leaf 0)

def cstart60 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf cstart00120) (.leaf cstart00121)) (.leaf 0)) (.leaf 0)))))) (.leaf 0)

def out60 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out12263)))) (.node (.node (.node (.leaf out12264) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out12271))))) (.node (.node (.node (.node (.leaf out12272) (.leaf out12273)) (.node (.leaf out12274) (.leaf 0))) (.node (.leaf 0) (.node (.leaf 0) (.leaf out12279)))) (.node (.node (.node (.leaf out12280) (.leaf 0)) (.leaf 0)) (.leaf 0))))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf out12290) (.leaf 0))) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out12303))))) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out12317)) (.leaf 0))))) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf out12330) (.leaf out12331))) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out12343)))) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out12363))) (.node (.node (.leaf out12364) (.leaf 0)) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.node (.leaf out12376) (.leaf out12377)) (.leaf 0)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out12390) (.leaf out12391)))) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)))

def copy60 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf copy00831))))))) (.node (.node (.node (.node (.node (.node (.leaf copy00832) (.leaf copy00833)) (.node (.leaf copy00834) (.leaf copy00835))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)))) (.leaf 0)

def file60 : Decode.Files where
  edge := fileOf 392348 256 11 edge60
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start60
  out := fileOf 1043642 64 14 out60
  cstart := fileOf 392349 2048 8 cstart60
  copy := fileOf 74685 64 11 copy60
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part60 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [960,961,962,963,964,965,966,967,968,969,970,971,972,973,974,975]
  | 2 => [120,121]
  | 3 => [12263,12264,12271,12272,12273,12274,12279,12280,12290,12303,12317,12330,12331,12343,12363,12364,12376,12377,12390,12391]
  | 4 => [120,121]
  | 5 => [831,832,833,834,835]
  | _ => []

def edge61 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00976) (.leaf edge00977)) (.node (.leaf edge00978) (.leaf edge00979))) (.node (.node (.leaf edge00980) (.leaf edge00981)) (.node (.leaf edge00982) (.leaf edge00983)))) (.node (.node (.node (.leaf edge00984) (.leaf edge00985)) (.node (.leaf edge00986) (.leaf edge00987))) (.node (.node (.leaf edge00988) (.leaf edge00989)) (.node (.leaf edge00990) (.leaf edge00991)))))) (.leaf 0)))))) (.leaf 0)

def start61 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf start00122) (.leaf start00123))) (.leaf 0)))))) (.leaf 0)

def cstart61 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf cstart00122) (.leaf cstart00123))) (.leaf 0)))))) (.leaf 0)

def out61 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out12403))) (.leaf 0)) (.leaf 0))))) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out12423)))) (.node (.node (.node (.leaf out12424) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.node (.node (.leaf 0) (.node (.node (.leaf out12436) (.leaf out12437)) (.node (.leaf out12438) (.leaf 0)))) (.leaf 0))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf out12450) (.leaf out12451))) (.leaf 0)) (.leaf 0)) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out12469)) (.leaf 0))) (.leaf 0)))) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out12483))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)))

def copy61 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf copy00835))) (.node (.node (.leaf copy00836) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)))) (.leaf 0)

def file61 : Decode.Files where
  edge := fileOf 392348 256 11 edge61
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start61
  out := fileOf 1043642 64 14 out61
  cstart := fileOf 392349 2048 8 cstart61
  copy := fileOf 74685 64 11 copy61
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part61 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [976,977,978,979,980,981,982,983,984,985,986,987,988,989,990,991]
  | 2 => [122,123]
  | 3 => [12403,12423,12424,12436,12437,12438,12450,12451,12469,12483]
  | 4 => [122,123]
  | 5 => [835,836]
  | _ => []

def edge62 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf edge00992) (.leaf edge00993)) (.node (.leaf edge00994) (.leaf edge00995))) (.node (.node (.leaf edge00996) (.leaf edge00997)) (.node (.leaf edge00998) (.leaf edge00999)))) (.node (.node (.node (.leaf edge01000) (.leaf edge01001)) (.node (.leaf edge01002) (.leaf edge01003))) (.node (.node (.leaf edge01004) (.leaf edge01005)) (.node (.leaf edge01006) (.leaf edge01007))))) (.leaf 0))))))) (.leaf 0)

def start62 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf start00124) (.leaf start00125)) (.leaf 0))))))) (.leaf 0)

def cstart62 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf cstart00124) (.leaf cstart00125)) (.leaf 0))))))) (.leaf 0)

def out62 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out12515))) (.node (.node (.leaf out12516) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.node (.node (.node (.node (.leaf out12528) (.leaf out12529)) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out12542) (.leaf out12543))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf out12544) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out12555))) (.node (.node (.leaf out12556) (.leaf 0)) (.leaf 0)))) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out12575)))))) (.node (.node (.node (.node (.node (.leaf out12576) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out12587))) (.node (.node (.leaf out12588) (.leaf 0)) (.node (.leaf out12590) (.leaf out12591))))) (.node (.node (.node (.node (.leaf out12592) (.leaf 0)) (.node (.leaf out12594) (.leaf 0))) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)))

def copy62 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf copy00836) (.leaf copy00837)) (.node (.leaf copy00838) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)))) (.leaf 0)

def file62 : Decode.Files where
  edge := fileOf 392348 256 11 edge62
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start62
  out := fileOf 1043642 64 14 out62
  cstart := fileOf 392349 2048 8 cstart62
  copy := fileOf 74685 64 11 copy62
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part62 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [992,993,994,995,996,997,998,999,1000,1001,1002,1003,1004,1005,1006,1007]
  | 2 => [124,125]
  | 3 => [12515,12516,12528,12529,12542,12543,12544,12555,12556,12575,12576,12587,12588,12590,12591,12592,12594]
  | 4 => [124,125]
  | 5 => [836,837,838]
  | _ => []

end
end SharedRead.Family
