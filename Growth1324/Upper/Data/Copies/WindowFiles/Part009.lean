import Growth1324.Upper.Data.Copies.Windows.Part008
import Growth1324.Upper.Data.Copies.Windows.Part009
import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Check.Rows.Decode.RowDecoder

/-! The record files of the copy windows 35 to 40. A chunk that a window does not read is blank there, and
`partNN` lists the chunks with real records. -/
namespace SharedRead.Family
open PayTab (Tab)
open PacketJoin (fileOf mapsFile)
open WindowRaw
noncomputable section

def edge35 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00560) (.leaf edge00561)) (.node (.leaf edge00562) (.leaf edge00563))) (.node (.node (.leaf edge00564) (.leaf edge00565)) (.node (.leaf edge00566) (.leaf edge00567)))) (.node (.node (.node (.leaf edge00568) (.leaf edge00569)) (.node (.leaf edge00570) (.leaf edge00571))) (.node (.node (.leaf edge00572) (.leaf edge00573)) (.node (.leaf edge00574) (.leaf edge00575))))))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)

def start35 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf start00070) (.leaf start00071)))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)

def cstart35 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf cstart00070) (.leaf cstart00071)))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)

def out35 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf out08153)) (.node (.leaf out08154) (.leaf out08155))) (.node (.node (.leaf out08156) (.leaf out08157)) (.node (.leaf out08158) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf out08160) (.leaf out08161)) (.leaf 0)) (.leaf 0)) (.node (.node (.node (.leaf out08168) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf out08218) (.leaf 0))) (.leaf 0)))) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf out08312) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out08319)))))))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))

def copy35 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf copy00585)) (.node (.leaf copy00586) (.leaf 0))) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0)

def file35 : Decode.Files where
  edge := fileOf 392348 256 11 edge35
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start35
  out := fileOf 1043642 64 14 out35
  cstart := fileOf 392349 2048 8 cstart35
  copy := fileOf 74685 64 11 copy35
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part35 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575]
  | 2 => [70,71]
  | 3 => [8153,8154,8155,8156,8157,8158,8160,8161,8168,8218,8312,8319]
  | 4 => [70,71]
  | 5 => [585,586]
  | _ => []

def edge36 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.leaf edge00576) (.leaf edge00577)) (.node (.leaf edge00578) (.leaf edge00579))) (.node (.node (.leaf edge00580) (.leaf edge00581)) (.node (.leaf edge00582) (.leaf edge00583)))) (.node (.node (.node (.leaf edge00584) (.leaf edge00585)) (.node (.leaf edge00586) (.leaf edge00587))) (.node (.node (.leaf edge00588) (.leaf edge00589)) (.node (.leaf edge00590) (.leaf edge00591))))) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0)

def start36 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf start00073)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0)

def cstart36 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf cstart00073)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0)

def out36 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out08405)) (.node (.leaf out08406) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out08413)) (.leaf 0))))) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))

def copy36 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf copy00586) (.leaf 0))) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0)

def file36 : Decode.Files where
  edge := fileOf 392348 256 11 edge36
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start36
  out := fileOf 1043642 64 14 out36
  cstart := fileOf 392349 2048 8 cstart36
  copy := fileOf 74685 64 11 copy36
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part36 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591]
  | 2 => [73]
  | 3 => [8405,8406,8413]
  | 4 => [73]
  | 5 => [586]
  | _ => []

def edge37 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00592) (.leaf edge00593)) (.node (.leaf edge00594) (.leaf edge00595))) (.node (.node (.leaf edge00596) (.leaf edge00597)) (.node (.leaf edge00598) (.leaf edge00599)))) (.node (.node (.node (.leaf edge00600) (.leaf edge00601)) (.node (.leaf edge00602) (.leaf edge00603))) (.node (.node (.leaf edge00604) (.leaf edge00605)) (.node (.leaf edge00606) (.leaf edge00607)))))) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0)

def file37 : Decode.Files where
  edge := fileOf 392348 256 11 edge37
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 (.leaf 0)
  out := fileOf 1043642 64 14 (.leaf 0)
  cstart := fileOf 392349 2048 8 (.leaf 0)
  copy := fileOf 74685 64 11 (.leaf 0)
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part37 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607]
  | _ => []

def edge38 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf edge00608) (.leaf edge00609)) (.node (.leaf edge00610) (.leaf edge00611))) (.node (.node (.leaf edge00612) (.leaf edge00613)) (.node (.leaf edge00614) (.leaf edge00615)))) (.node (.node (.node (.leaf edge00616) (.leaf edge00617)) (.node (.leaf edge00618) (.leaf edge00619))) (.node (.node (.leaf edge00620) (.leaf edge00621)) (.node (.leaf edge00622) (.leaf edge00623))))) (.leaf 0)))) (.leaf 0)) (.leaf 0))) (.leaf 0)

def start38 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf start00076) (.leaf start00077)) (.leaf 0)))) (.leaf 0)) (.leaf 0))) (.leaf 0)

def cstart38 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf cstart00076) (.leaf cstart00077)) (.leaf 0)))) (.leaf 0)) (.leaf 0))) (.leaf 0)

def out38 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf out08536) (.leaf out08537)) (.node (.leaf out08538) (.leaf out08539))) (.node (.node (.leaf out08540) (.leaf 0)) (.node (.leaf 0) (.leaf out08543)))))) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out08550) (.leaf 0)))) (.leaf 0)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.leaf out08593)) (.node (.leaf out08594) (.leaf out08595))) (.node (.node (.leaf out08596) (.leaf out08597)) (.leaf 0))) (.node (.node (.node (.leaf out08600) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out08607)))))) (.leaf 0)) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out08651))) (.node (.node (.leaf 0) (.leaf out08653)) (.node (.leaf 0) (.leaf out08655))))) (.node (.node (.node (.node (.leaf 0) (.leaf out08657)) (.node (.leaf 0) (.leaf out08659))) (.node (.node (.leaf out08660) (.leaf out08661)) (.node (.leaf out08662) (.leaf out08663)))) (.node (.node (.leaf 0) (.node (.leaf out08666) (.leaf 0))) (.node (.node (.leaf out08668) (.leaf 0)) (.leaf 0))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf out08673)) (.node (.leaf out08674) (.leaf out08675))) (.node (.node (.leaf out08676) (.leaf 0)) (.leaf 0))) (.node (.node (.node (.leaf 0) (.leaf out08681)) (.node (.leaf out08682) (.leaf out08683))) (.node (.node (.leaf out08684) (.leaf out08685)) (.node (.leaf out08686) (.leaf 0))))) (.node (.node (.node (.leaf 0) (.node (.leaf out08690) (.leaf out08691))) (.node (.node (.leaf out08692) (.leaf out08693)) (.node (.leaf out08694) (.leaf out08695)))) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out08699))) (.node (.node (.leaf out08700) (.leaf out08701)) (.node (.leaf out08702) (.leaf out08703)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf out08704) (.leaf 0)) (.leaf 0)) (.node (.node (.leaf out08708) (.leaf out08709)) (.node (.leaf out08710) (.leaf out08711)))) (.node (.node (.node (.leaf out08712) (.leaf out08713)) (.node (.leaf out08714) (.leaf 0))) (.node (.leaf 0) (.node (.leaf out08718) (.leaf 0))))) (.node (.node (.node (.node (.leaf out08720) (.leaf out08721)) (.leaf 0)) (.leaf 0)) (.node (.node (.node (.leaf out08728) (.leaf out08729)) (.leaf 0)) (.leaf 0)))) (.node (.node (.node (.node (.node (.leaf out08736) (.leaf out08737)) (.node (.leaf out08738) (.leaf 0))) (.leaf 0)) (.node (.node (.node (.leaf 0) (.leaf out08745)) (.node (.leaf out08746) (.leaf 0))) (.leaf 0))) (.node (.node (.node (.leaf 0) (.node (.leaf out08754) (.leaf 0))) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out08767))))))) (.node (.node (.node (.node (.node (.node (.leaf out08768) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out08775)))) (.node (.node (.node (.leaf out08776) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0))

def copy38 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf copy00586) (.leaf copy00587))) (.node (.node (.leaf copy00588) (.leaf copy00589)) (.node (.leaf copy00590) (.leaf copy00591))))) (.node (.node (.node (.node (.leaf copy00592) (.leaf copy00593)) (.node (.leaf copy00594) (.leaf copy00595))) (.node (.node (.leaf copy00596) (.leaf copy00597)) (.node (.leaf copy00598) (.leaf copy00599)))) (.node (.node (.node (.leaf copy00600) (.leaf copy00601)) (.leaf 0)) (.leaf 0)))) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0)

def file38 : Decode.Files where
  edge := fileOf 392348 256 11 edge38
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start38
  out := fileOf 1043642 64 14 out38
  cstart := fileOf 392349 2048 8 cstart38
  copy := fileOf 74685 64 11 copy38
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part38 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623]
  | 2 => [76,77]
  | 3 => [8536,8537,8538,8539,8540,8543,8550,8593,8594,8595,8596,8597,8600,8607,8651,8653,8655,8657,8659,8660,8661,8662,8663,8666,8668,8673,8674,8675,8676,8681,8682,8683,8684,8685,8686,8690,8691,8692,8693,8694,8695,8699,8700,8701,8702,8703,8704,8708,8709,8710,8711,8712,8713,8714,8718,8720,8721,8728,8729,8736,8737,8738,8745,8746,8754,8767,8768,8775,8776]
  | 4 => [76,77]
  | 5 => [586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601]
  | _ => []

def edge39 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00624) (.leaf edge00625)) (.node (.leaf edge00626) (.leaf edge00627))) (.node (.node (.leaf edge00628) (.leaf edge00629)) (.node (.leaf edge00630) (.leaf edge00631)))) (.node (.node (.node (.leaf edge00632) (.leaf edge00633)) (.node (.leaf edge00634) (.leaf edge00635))) (.node (.node (.leaf edge00636) (.leaf edge00637)) (.node (.leaf edge00638) (.leaf edge00639)))))))) (.leaf 0)) (.leaf 0))) (.leaf 0)

def start39 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf start00078) (.leaf start00079))))) (.leaf 0)) (.leaf 0))) (.leaf 0)

def cstart39 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf cstart00078) (.leaf cstart00079))))) (.leaf 0)) (.leaf 0))) (.leaf 0)

def out39 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out08783))))) (.node (.node (.node (.node (.leaf out08784) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.node (.node (.node (.leaf out08792) (.leaf out08793)) (.leaf 0)) (.leaf 0)))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf out08801)) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out08813)) (.node (.leaf out08814) (.leaf 0))))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out08822) (.leaf out08823)))) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out08830) (.leaf out08831)))))))) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out08839)))) (.leaf 0)) (.node (.node (.leaf 0) (.node (.node (.leaf out08852) (.leaf out08853)) (.node (.leaf out08854) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out08861)) (.leaf 0))))) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf out08874) (.leaf out08875))) (.leaf 0))) (.node (.leaf 0) (.node (.node (.node (.leaf out08888) (.leaf 0)) (.leaf 0)) (.leaf 0))))) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out08907))) (.node (.node (.leaf out08908) (.leaf 0)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out08915))) (.node (.node (.leaf out08916) (.leaf out08917)) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out08923))) (.node (.node (.leaf out08924) (.leaf 0)) (.leaf 0))))) (.node (.node (.node (.leaf 0) (.node (.node (.leaf out08932) (.leaf out08933)) (.leaf 0))) (.node (.leaf 0) (.node (.node (.leaf out08940) (.leaf out08941)) (.leaf 0)))) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out08949)) (.leaf 0))) (.leaf 0)))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf out08962) (.leaf out08963))) (.node (.node (.leaf out08964) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0))

def copy39 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf copy00601)) (.node (.leaf copy00602) (.leaf copy00603))) (.node (.node (.leaf copy00604) (.leaf copy00605)) (.node (.leaf copy00606) (.leaf copy00607)))))) (.node (.node (.node (.node (.node (.leaf copy00608) (.leaf copy00609)) (.node (.leaf copy00610) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0))) (.leaf 0)

def file39 : Decode.Files where
  edge := fileOf 392348 256 11 edge39
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start39
  out := fileOf 1043642 64 14 out39
  cstart := fileOf 392349 2048 8 cstart39
  copy := fileOf 74685 64 11 copy39
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part39 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,639]
  | 2 => [78,79]
  | 3 => [8783,8784,8792,8793,8801,8813,8814,8822,8823,8830,8831,8839,8852,8853,8854,8861,8874,8875,8888,8907,8908,8915,8916,8917,8923,8924,8932,8933,8940,8941,8949,8962,8963,8964]
  | 4 => [78,79]
  | 5 => [601,602,603,604,605,606,607,608,609,610]
  | _ => []

def edge40 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.node (.leaf edge00640) (.leaf edge00641)) (.node (.leaf edge00642) (.leaf edge00643))) (.node (.node (.leaf edge00644) (.leaf edge00645)) (.node (.leaf edge00646) (.leaf edge00647)))) (.node (.node (.node (.leaf edge00648) (.leaf edge00649)) (.node (.leaf edge00650) (.leaf edge00651))) (.node (.node (.leaf edge00652) (.leaf edge00653)) (.node (.leaf edge00654) (.leaf edge00655))))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0))) (.leaf 0)

def start40 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf start00080) (.leaf start00081)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0))) (.leaf 0)

def cstart40 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf cstart00080) (.leaf cstart00081)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0))) (.leaf 0)

def out40 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf out08970) (.leaf out08971))) (.leaf 0))) (.node (.node (.node (.leaf 0) (.node (.leaf out08978) (.leaf out08979))) (.node (.node (.leaf out08980) (.leaf 0)) (.leaf 0))) (.node (.leaf 0) (.node (.node (.leaf out08988) (.leaf out08989)) (.leaf 0))))) (.node (.node (.leaf 0) (.node (.node (.node (.leaf out09000) (.leaf out09001)) (.node (.leaf out09002) (.leaf 0))) (.leaf 0))) (.node (.node (.node (.node (.leaf 0) (.leaf out09009)) (.node (.leaf out09010) (.leaf 0))) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out09023))))))) (.node (.node (.node (.node (.node (.node (.leaf out09024) (.leaf out09025)) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.node (.leaf out09036) (.leaf out09037)) (.leaf 0)))) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out09055)))))) (.node (.node (.node (.node (.node (.leaf out09056) (.leaf out09057)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out09063)))) (.node (.node (.node (.leaf out09064) (.leaf out09065)) (.leaf 0)) (.leaf 0))) (.node (.node (.node (.node (.leaf 0) (.leaf out09073)) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out09086) (.leaf 0)))))))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf out09100) (.leaf out09101)) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf out09113)) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0))))) (.leaf 0)) (.leaf 0)) (.leaf 0))

def copy40 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf copy00610) (.leaf copy00611))) (.node (.node (.leaf copy00612) (.leaf copy00613)) (.node (.leaf copy00614) (.leaf copy00615)))) (.node (.node (.node (.leaf copy00616) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)))) (.leaf 0)) (.leaf 0))) (.leaf 0)

def file40 : Decode.Files where
  edge := fileOf 392348 256 11 edge40
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start40
  out := fileOf 1043642 64 14 out40
  cstart := fileOf 392349 2048 8 cstart40
  copy := fileOf 74685 64 11 copy40
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part40 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655]
  | 2 => [80,81]
  | 3 => [8970,8971,8978,8979,8980,8988,8989,9000,9001,9002,9009,9010,9023,9024,9025,9036,9037,9055,9056,9057,9063,9064,9065,9073,9086,9100,9101,9113]
  | 4 => [80,81]
  | 5 => [610,611,612,613,614,615,616]
  | _ => []

end
end SharedRead.Family
