import Growth1324.Upper.Data.Copies.Windows.Part009
import Growth1324.Upper.Data.Copies.Windows.Part010
import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Check.Rows.Decode.RowDecoder

/-! The record files of the copy windows 41 to 43. A chunk that a window does not read is blank there, and
`partNN` lists the chunks with real records. -/
namespace SharedRead.Family
open PayTab (Tab)
open PacketJoin (fileOf mapsFile)
open WindowRaw
noncomputable section

def edge41 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00656) (.leaf edge00657)) (.node (.leaf edge00658) (.leaf edge00659))) (.node (.node (.leaf edge00660) (.leaf edge00661)) (.node (.leaf edge00662) (.leaf edge00663)))) (.node (.node (.node (.leaf edge00664) (.leaf edge00665)) (.node (.leaf edge00666) (.leaf edge00667))) (.node (.node (.leaf edge00668) (.leaf edge00669)) (.node (.leaf edge00670) (.leaf edge00671)))))) (.leaf 0)) (.leaf 0))) (.leaf 0))) (.leaf 0)

def start41 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf start00082) (.leaf start00083))) (.leaf 0)) (.leaf 0))) (.leaf 0))) (.leaf 0)

def cstart41 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf cstart00082) (.leaf cstart00083))) (.leaf 0)) (.leaf 0))) (.leaf 0))) (.leaf 0)

def out41 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out09133)) (.node (.leaf out09134) (.leaf 0))))) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf out09145)) (.node (.leaf 0) (.leaf out09147))) (.node (.node (.leaf out09148) (.leaf out09149)) (.leaf 0)))))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out09159)))) (.node (.node (.node (.leaf out09160) (.leaf out09161)) (.leaf 0)) (.leaf 0))) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out09179))) (.leaf 0)))) (.node (.node (.leaf 0) (.node (.node (.node (.leaf out09192) (.leaf out09193)) (.node (.leaf out09194) (.leaf 0))) (.leaf 0))) (.leaf 0))))))) (.leaf 0)) (.leaf 0)) (.leaf 0))

def copy41 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf copy00616) (.leaf copy00617)) (.leaf 0)) (.leaf 0))) (.leaf 0)))) (.leaf 0)) (.leaf 0))) (.leaf 0)

def file41 : Decode.Files where
  edge := fileOf 392348 256 11 edge41
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start41
  out := fileOf 1043642 64 14 out41
  cstart := fileOf 392349 2048 8 cstart41
  copy := fileOf 74685 64 11 copy41
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part41 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671]
  | 2 => [82,83]
  | 3 => [9133,9134,9145,9147,9148,9149,9159,9160,9161,9179,9192,9193,9194]
  | 4 => [82,83]
  | 5 => [616,617]
  | _ => []

def edge42 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf edge00672) (.leaf edge00673)) (.node (.leaf edge00674) (.leaf edge00675))) (.node (.node (.leaf edge00676) (.leaf edge00677)) (.node (.leaf edge00678) (.leaf edge00679)))) (.node (.node (.node (.leaf edge00680) (.leaf edge00681)) (.node (.leaf edge00682) (.leaf edge00683))) (.node (.node (.leaf edge00684) (.leaf edge00685)) (.node (.leaf edge00686) (.leaf edge00687))))) (.leaf 0))) (.leaf 0))) (.leaf 0))) (.leaf 0)

def start42 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf start00084) (.leaf start00085)) (.leaf 0))) (.leaf 0))) (.leaf 0))) (.leaf 0)

def cstart42 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf cstart00084) (.leaf cstart00085)) (.leaf 0))) (.leaf 0))) (.leaf 0))) (.leaf 0)

def out42 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf out09224) (.leaf out09225)) (.node (.leaf out09226) (.leaf 0))) (.leaf 0))) (.node (.node (.node (.node (.leaf out09232) (.leaf out09233)) (.node (.leaf out09234) (.leaf 0))) (.leaf 0)) (.node (.node (.node (.leaf out09240) (.leaf out09241)) (.node (.leaf out09242) (.leaf 0))) (.leaf 0)))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf out09249)) (.node (.leaf out09250) (.leaf out09251))) (.leaf 0)) (.node (.node (.node (.leaf 0) (.leaf out09257)) (.node (.leaf out09258) (.leaf out09259))) (.leaf 0))) (.node (.node (.node (.leaf 0) (.node (.leaf out09266) (.leaf 0))) (.node (.node (.leaf out09268) (.leaf out09269)) (.node (.leaf 0) (.leaf out09271)))) (.node (.node (.node (.leaf out09272) (.leaf 0)) (.node (.leaf out09274) (.leaf 0))) (.node (.node (.leaf 0) (.leaf out09277)) (.node (.leaf out09278) (.leaf out09279))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf out09281)) (.node (.leaf out09282) (.leaf out09283))) (.node (.node (.leaf 0) (.leaf out09285)) (.node (.leaf 0) (.leaf out09287)))) (.node (.node (.node (.leaf out09288) (.leaf out09289)) (.leaf 0)) (.node (.node (.leaf out09292) (.leaf 0)) (.node (.leaf out09294) (.leaf 0))))) (.node (.node (.node (.leaf 0) (.node (.leaf out09298) (.leaf 0))) (.node (.node (.leaf out09300) (.leaf 0)) (.node (.leaf out09302) (.leaf 0)))) (.node (.node (.node (.leaf out09304) (.leaf 0)) (.node (.leaf 0) (.leaf out09307))) (.node (.node (.leaf 0) (.leaf out09309)) (.node (.leaf out09310) (.leaf out09311)))))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf out09314) (.leaf out09315))) (.node (.node (.leaf out09316) (.leaf 0)) (.leaf 0))) (.node (.node (.node (.leaf out09320) (.leaf 0)) (.node (.leaf out09322) (.leaf 0))) (.node (.node (.leaf out09324) (.leaf 0)) (.node (.leaf 0) (.leaf out09327))))) (.node (.node (.node (.node (.leaf out09328) (.leaf out09329)) (.leaf 0)) (.leaf 0)) (.node (.node (.leaf 0) (.node (.leaf out09338) (.leaf out09339))) (.node (.node (.leaf out09340) (.leaf 0)) (.leaf 0))))))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))

def copy42 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf copy00617)) (.node (.leaf copy00618) (.leaf copy00619))) (.node (.node (.leaf copy00620) (.leaf copy00621)) (.node (.leaf copy00622) (.leaf copy00623))))) (.node (.node (.node (.node (.leaf copy00624) (.leaf copy00625)) (.node (.leaf copy00626) (.leaf copy00627))) (.leaf 0)) (.leaf 0))))) (.leaf 0)) (.leaf 0))) (.leaf 0)

def file42 : Decode.Files where
  edge := fileOf 392348 256 11 edge42
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start42
  out := fileOf 1043642 64 14 out42
  cstart := fileOf 392349 2048 8 cstart42
  copy := fileOf 74685 64 11 copy42
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part42 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687]
  | 2 => [84,85]
  | 3 => [9224,9225,9226,9232,9233,9234,9240,9241,9242,9249,9250,9251,9257,9258,9259,9266,9268,9269,9271,9272,9274,9277,9278,9279,9281,9282,9283,9285,9287,9288,9289,9292,9294,9298,9300,9302,9304,9307,9309,9310,9311,9314,9315,9316,9320,9322,9324,9327,9328,9329,9338,9339,9340]
  | 4 => [84,85]
  | 5 => [617,618,619,620,621,622,623,624,625,626,627]
  | _ => []

def edge43 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00688) (.leaf edge00689)) (.node (.leaf edge00690) (.leaf edge00691))) (.node (.node (.leaf edge00692) (.leaf edge00693)) (.node (.leaf edge00694) (.leaf edge00695)))) (.node (.node (.node (.leaf edge00696) (.leaf edge00697)) (.node (.leaf edge00698) (.leaf edge00699))) (.node (.node (.leaf edge00700) (.leaf edge00701)) (.node (.leaf edge00702) (.leaf edge00703))))))) (.leaf 0))) (.leaf 0))) (.leaf 0)

def start43 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf start00086) (.leaf start00087)))) (.leaf 0))) (.leaf 0))) (.leaf 0)

def cstart43 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf cstart00086) (.leaf cstart00087)))) (.leaf 0))) (.leaf 0))) (.leaf 0)

def out43 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out09341)) (.node (.leaf out09342) (.leaf out09343)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf out09344) (.leaf out09345)) (.node (.leaf out09346) (.leaf out09347))) (.node (.node (.leaf out09348) (.leaf out09349)) (.node (.leaf out09350) (.leaf out09351)))) (.node (.node (.node (.leaf out09352) (.leaf out09353)) (.node (.leaf out09354) (.leaf out09355))) (.node (.node (.leaf out09356) (.leaf out09357)) (.node (.leaf out09358) (.leaf out09359))))) (.node (.node (.node (.node (.leaf out09360) (.leaf out09361)) (.node (.leaf out09362) (.leaf out09363))) (.node (.node (.leaf out09364) (.leaf out09365)) (.node (.leaf out09366) (.leaf out09367)))) (.node (.node (.node (.leaf 0) (.leaf out09369)) (.node (.leaf out09370) (.leaf out09371))) (.node (.node (.leaf out09372) (.leaf out09373)) (.node (.leaf out09374) (.leaf out09375)))))) (.node (.node (.node (.node (.node (.leaf out09376) (.leaf out09377)) (.node (.leaf 0) (.leaf out09379))) (.node (.node (.leaf out09380) (.leaf out09381)) (.node (.leaf out09382) (.leaf out09383)))) (.node (.node (.node (.leaf out09384) (.leaf 0)) (.leaf 0)) (.node (.node (.leaf out09388) (.leaf out09389)) (.node (.leaf out09390) (.leaf out09391))))) (.node (.node (.node (.node (.leaf out09392) (.leaf out09393)) (.node (.leaf out09394) (.leaf out09395))) (.node (.node (.leaf out09396) (.leaf out09397)) (.node (.leaf out09398) (.leaf out09399)))) (.node (.node (.node (.leaf out09400) (.leaf out09401)) (.leaf 0)) (.leaf 0))))) (.node (.node (.node (.node (.node (.node (.leaf out09408) (.leaf 0)) (.node (.leaf out09410) (.leaf out09411))) (.node (.node (.leaf 0) (.leaf out09413)) (.node (.leaf out09414) (.leaf out09415)))) (.node (.node (.node (.leaf out09416) (.leaf out09417)) (.node (.leaf out09418) (.leaf 0))) (.node (.node (.leaf out09420) (.leaf out09421)) (.node (.leaf out09422) (.leaf out09423))))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out09430) (.leaf 0)))) (.node (.node (.node (.leaf out09432) (.leaf out09433)) (.node (.leaf 0) (.leaf out09435))) (.node (.node (.leaf out09436) (.leaf out09437)) (.node (.leaf out09438) (.leaf out09439)))))) (.node (.node (.node (.node (.node (.leaf out09440) (.leaf out09441)) (.node (.leaf out09442) (.leaf 0))) (.leaf 0)) (.node (.node (.leaf 0) (.node (.leaf out09450) (.leaf 0))) (.node (.node (.leaf out09452) (.leaf out09453)) (.node (.leaf out09454) (.leaf out09455))))) (.node (.node (.node (.node (.leaf out09456) (.leaf out09457)) (.node (.leaf out09458) (.leaf out09459))) (.node (.node (.leaf out09460) (.leaf 0)) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out09467))) (.node (.node (.leaf 0) (.leaf out09469)) (.node (.leaf out09470) (.leaf out09471))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf out09472) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out09479)))) (.node (.node (.node (.leaf out09480) (.leaf out09481)) (.leaf 0)) (.leaf 0))) (.node (.node (.node (.node (.leaf 0) (.leaf out09489)) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out09501)) (.node (.leaf out09502) (.leaf 0)))))) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out09510) (.leaf out09511)))) (.node (.node (.node (.leaf out09512) (.leaf out09513)) (.node (.leaf out09514) (.leaf 0))) (.node (.node (.leaf out09516) (.leaf out09517)) (.node (.leaf 0) (.leaf out09519))))) (.node (.node (.node (.node (.leaf out09520) (.leaf out09521)) (.node (.leaf out09522) (.leaf 0))) (.node (.node (.leaf out09524) (.leaf out09525)) (.node (.leaf out09526) (.leaf out09527)))) (.node (.node (.node (.leaf out09528) (.leaf out09529)) (.node (.leaf 0) (.leaf out09531))) (.node (.node (.leaf out09532) (.leaf 0)) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out09539))) (.node (.node (.leaf 0) (.leaf out09541)) (.node (.leaf out09542) (.leaf out09543)))) (.node (.node (.node (.leaf out09544) (.leaf 0)) (.node (.leaf out09546) (.leaf out09547))) (.node (.node (.leaf out09548) (.leaf out09549)) (.node (.leaf out09550) (.leaf out09551))))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out09558) (.leaf out09559)))) (.node (.node (.node (.leaf out09560) (.leaf out09561)) (.node (.leaf 0) (.leaf out09563))) (.node (.node (.leaf out09564) (.leaf out09565)) (.node (.leaf out09566) (.leaf out09567)))))) (.node (.node (.node (.node (.node (.leaf out09568) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.node (.node (.node (.leaf out09576) (.leaf 0)) (.node (.leaf out09578) (.leaf out09579))) (.node (.node (.leaf out09580) (.leaf out09581)) (.leaf 0)))) (.node (.node (.leaf 0) (.node (.node (.leaf out09588) (.leaf out09589)) (.leaf 0))) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out09597)) (.node (.leaf out09598) (.leaf 0)))))))) (.leaf 0))) (.leaf 0))) (.leaf 0)) (.leaf 0))

def copy43 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf copy00627))) (.node (.node (.leaf copy00628) (.leaf copy00629)) (.node (.leaf copy00630) (.leaf copy00631)))) (.node (.node (.node (.leaf copy00632) (.leaf copy00633)) (.node (.leaf copy00634) (.leaf copy00635))) (.node (.node (.leaf copy00636) (.leaf copy00637)) (.node (.leaf copy00638) (.leaf copy00639)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf copy00640) (.leaf copy00641)) (.node (.leaf copy00642) (.leaf copy00643))) (.node (.node (.leaf copy00644) (.leaf copy00645)) (.node (.leaf copy00646) (.leaf copy00647)))) (.node (.node (.node (.leaf copy00648) (.leaf copy00649)) (.node (.leaf copy00650) (.leaf copy00651))) (.node (.node (.leaf copy00652) (.leaf copy00653)) (.node (.leaf copy00654) (.leaf copy00655))))) (.node (.node (.node (.node (.leaf copy00656) (.leaf copy00657)) (.node (.leaf copy00658) (.leaf copy00659))) (.node (.node (.leaf copy00660) (.leaf copy00661)) (.node (.leaf copy00662) (.leaf copy00663)))) (.node (.node (.node (.leaf copy00664) (.leaf copy00665)) (.node (.leaf copy00666) (.leaf copy00667))) (.node (.node (.leaf copy00668) (.leaf copy00669)) (.leaf 0))))) (.leaf 0)) (.leaf 0))) (.leaf 0))) (.leaf 0)

def file43 : Decode.Files where
  edge := fileOf 392348 256 11 edge43
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start43
  out := fileOf 1043642 64 14 out43
  cstart := fileOf 392349 2048 8 cstart43
  copy := fileOf 74685 64 11 copy43
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part43 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703]
  | 2 => [86,87]
  | 3 => [9341,9342,9343,9344,9345,9346,9347,9348,9349,9350,9351,9352,9353,9354,9355,9356,9357,9358,9359,9360,9361,9362,9363,9364,9365,9366,9367,9369,9370,9371,9372,9373,9374,9375,9376,9377,9379,9380,9381,9382,9383,9384,9388,9389,9390,9391,9392,9393,9394,9395,9396,9397,9398,9399,9400,9401,9408,9410,9411,9413,9414,9415,9416,9417,9418,9420,9421,9422,9423,9430,9432,9433,9435,9436,9437,9438,9439,9440,9441,9442,9450,9452,9453,9454,9455,9456,9457,9458,9459,9460,9467,9469,9470,9471,9472,9479,9480,9481,9489,9501,9502,9510,9511,9512,9513,9514,9516,9517,9519,9520,9521,9522,9524,9525,9526,9527,9528,9529,9531,9532,9539,9541,9542,9543,9544,9546,9547,9548,9549,9550,9551,9558,9559,9560,9561,9563,9564,9565,9566,9567,9568,9576,9578,9579,9580,9581,9588,9589,9597,9598]
  | 4 => [86,87]
  | 5 => [627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669]
  | _ => []

end
end SharedRead.Family
