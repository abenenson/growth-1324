import Growth1324.Upper.Data.Copies.Windows.Part012
import Growth1324.Upper.Data.Copies.Windows.Part013
import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Check.Rows.Decode.RowDecoder

/-! The record files of the copy windows 52 to 56. A chunk that a window does not read is blank there, and
`partNN` lists the chunks with real records. -/
namespace SharedRead.Family
open PayTab (Tab)
open PacketJoin (fileOf mapsFile)
open WindowRaw
noncomputable section

def edge52 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.leaf edge00832) (.leaf edge00833)) (.node (.leaf edge00834) (.leaf edge00835))) (.node (.node (.leaf edge00836) (.leaf edge00837)) (.node (.leaf edge00838) (.leaf edge00839)))) (.node (.node (.node (.leaf edge00840) (.leaf edge00841)) (.node (.leaf edge00842) (.leaf edge00843))) (.node (.node (.leaf edge00844) (.leaf edge00845)) (.node (.leaf edge00846) (.leaf edge00847))))) (.leaf 0)) (.leaf 0))) (.leaf 0)))) (.leaf 0)

def start52 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf start00104) (.leaf start00105)) (.leaf 0)) (.leaf 0))) (.leaf 0)))) (.leaf 0)

def cstart52 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf cstart00104) (.leaf cstart00105)) (.leaf 0)) (.leaf 0))) (.leaf 0)))) (.leaf 0)

def out52 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf out10985)) (.leaf 0)) (.leaf 0))) (.node (.node (.node (.node (.leaf 0) (.leaf out10993)) (.node (.leaf out10994) (.leaf 0))) (.leaf 0)) (.node (.node (.node (.leaf 0) (.leaf out11001)) (.node (.leaf out11002) (.leaf 0))) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf out11010) (.leaf out11011))) (.leaf 0)) (.node (.node (.leaf 0) (.node (.leaf out11018) (.leaf out11019))) (.leaf 0))) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out11027))) (.leaf 0)) (.leaf 0))) (.node (.node (.node (.node (.node (.leaf out11040) (.leaf out11041)) (.leaf 0)) (.leaf 0)) (.node (.node (.node (.leaf out11048) (.leaf out11049)) (.leaf 0)) (.leaf 0))) (.node (.node (.node (.node (.leaf out11056) (.leaf out11057)) (.leaf 0)) (.leaf 0)) (.node (.node (.node (.leaf 0) (.leaf out11065)) (.node (.leaf out11066) (.leaf 0))) (.leaf 0))))) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf out11074) (.leaf 0))) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out11086) (.leaf out11087))))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out11095)))) (.node (.node (.node (.leaf out11096) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out11103)))))) (.node (.node (.node (.node (.node (.leaf out11104) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.node (.node (.node (.leaf out11112) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out11125)) (.node (.leaf out11126) (.leaf out11127)))) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out11134) (.leaf 0)))))))) (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out11147))) (.node (.node (.leaf out11148) (.leaf out11149)) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf out11161)) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0))))) (.leaf 0))) (.leaf 0))

def copy52 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf copy00772) (.leaf copy00773)) (.node (.leaf copy00774) (.leaf copy00775)))) (.node (.node (.node (.leaf copy00776) (.leaf copy00777)) (.node (.leaf copy00778) (.leaf copy00779))) (.node (.node (.leaf copy00780) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)

def file52 : Decode.Files where
  edge := fileOf 392348 256 11 edge52
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start52
  out := fileOf 1043642 64 14 out52
  cstart := fileOf 392349 2048 8 cstart52
  copy := fileOf 74685 64 11 copy52
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part52 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [832,833,834,835,836,837,838,839,840,841,842,843,844,845,846,847]
  | 2 => [104,105]
  | 3 => [10985,10993,10994,11001,11002,11010,11011,11018,11019,11027,11040,11041,11048,11049,11056,11057,11065,11066,11074,11086,11087,11095,11096,11103,11104,11112,11125,11126,11127,11134,11147,11148,11149,11161]
  | 4 => [104,105]
  | 5 => [772,773,774,775,776,777,778,779,780]
  | _ => []

def edge53 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00848) (.leaf edge00849)) (.node (.leaf edge00850) (.leaf edge00851))) (.node (.node (.leaf edge00852) (.leaf edge00853)) (.node (.leaf edge00854) (.leaf edge00855)))) (.node (.node (.node (.leaf edge00856) (.leaf edge00857)) (.node (.leaf edge00858) (.leaf edge00859))) (.node (.node (.leaf edge00860) (.leaf edge00861)) (.node (.leaf edge00862) (.leaf edge00863)))))) (.leaf 0))) (.leaf 0)))) (.leaf 0)

def start53 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf start00106) (.leaf start00107))) (.leaf 0))) (.leaf 0)))) (.leaf 0)

def cstart53 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf cstart00106) (.leaf cstart00107))) (.leaf 0))) (.leaf 0)))) (.leaf 0)

def out53 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf out11180) (.leaf out11181)) (.leaf 0)))) (.node (.node (.leaf 0) (.node (.node (.leaf out11188) (.leaf out11189)) (.node (.leaf out11190) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.leaf out11196) (.leaf out11197)) (.leaf 0)))))) (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out11205)) (.node (.leaf out11206) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out11213)) (.node (.leaf out11214) (.leaf 0))))) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out11221)) (.node (.leaf out11222) (.leaf 0)))) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out11231)))))) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out11243))) (.node (.node (.leaf out11244) (.leaf 0)) (.leaf 0)))) (.node (.node (.leaf 0) (.node (.node (.leaf out11252) (.leaf out11253)) (.leaf 0))) (.node (.leaf 0) (.node (.node (.leaf out11260) (.leaf out11261)) (.leaf 0)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf out11268) (.leaf out11269)) (.leaf 0))) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out11277)) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf out11290) (.leaf out11291))) (.leaf 0)))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf out11298) (.leaf out11299))) (.leaf 0)) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out11307))) (.node (.node (.leaf out11308) (.leaf 0)) (.leaf 0)))) (.node (.node (.leaf 0) (.node (.node (.leaf out11316) (.leaf 0)) (.leaf 0))) (.leaf 0)))) (.node (.node (.node (.node (.node (.node (.leaf out11328) (.leaf out11329)) (.node (.leaf out11330) (.leaf 0))) (.leaf 0)) (.node (.node (.node (.leaf 0) (.leaf out11337)) (.node (.leaf out11338) (.leaf 0))) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out11351)))) (.node (.node (.node (.leaf out11352) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.node (.node (.leaf out11364) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0))

def copy53 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf copy00780) (.leaf copy00781)) (.node (.leaf copy00782) (.leaf copy00783))))) (.node (.node (.node (.node (.leaf copy00784) (.leaf copy00785)) (.node (.leaf copy00786) (.leaf copy00787))) (.node (.node (.leaf copy00788) (.leaf copy00789)) (.leaf 0))) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)

def file53 : Decode.Files where
  edge := fileOf 392348 256 11 edge53
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start53
  out := fileOf 1043642 64 14 out53
  cstart := fileOf 392349 2048 8 cstart53
  copy := fileOf 74685 64 11 copy53
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part53 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [848,849,850,851,852,853,854,855,856,857,858,859,860,861,862,863]
  | 2 => [106,107]
  | 3 => [11180,11181,11188,11189,11190,11196,11197,11205,11206,11213,11214,11221,11222,11231,11243,11244,11252,11253,11260,11261,11268,11269,11277,11290,11291,11298,11299,11307,11308,11316,11328,11329,11330,11337,11338,11351,11352,11364]
  | 4 => [106,107]
  | 5 => [780,781,782,783,784,785,786,787,788,789]
  | _ => []

def edge54 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf edge00864) (.leaf edge00865)) (.node (.leaf edge00866) (.leaf edge00867))) (.node (.node (.leaf edge00868) (.leaf edge00869)) (.node (.leaf edge00870) (.leaf edge00871)))) (.node (.node (.node (.leaf edge00872) (.leaf edge00873)) (.node (.leaf edge00874) (.leaf edge00875))) (.node (.node (.leaf edge00876) (.leaf edge00877)) (.node (.leaf edge00878) (.leaf edge00879))))) (.leaf 0)))) (.leaf 0)))) (.leaf 0)

def start54 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf start00108) (.leaf start00109)) (.leaf 0)))) (.leaf 0)))) (.leaf 0)

def cstart54 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf cstart00108) (.leaf cstart00109)) (.leaf 0)))) (.leaf 0)))) (.leaf 0)

def out54 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out11383)))) (.node (.node (.node (.leaf out11384) (.leaf out11385)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out11391)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf out11392) (.leaf out11393)) (.leaf 0)) (.leaf 0)) (.node (.node (.node (.leaf out11400) (.leaf out11401)) (.leaf 0)) (.leaf 0))) (.node (.node (.node (.node (.leaf out11408) (.leaf out11409)) (.leaf 0)) (.leaf 0)) (.node (.node (.node (.leaf 0) (.leaf out11417)) (.node (.leaf out11418) (.leaf 0))) (.leaf 0)))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf out11426) (.leaf 0))) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out11438) (.leaf out11439))))) (.node (.node (.node (.node (.leaf out11440) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out11447)))) (.node (.node (.node (.leaf out11448) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out11455))))))) (.node (.node (.node (.node (.node (.node (.leaf out11456) (.leaf out11457)) (.leaf 0)) (.leaf 0)) (.node (.node (.node (.leaf out11464) (.leaf out11465)) (.leaf 0)) (.leaf 0))) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out11477)) (.node (.leaf out11478) (.leaf out11479)))) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out11486) (.leaf 0)))))) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out11499))) (.node (.node (.leaf out11500) (.leaf out11501)) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf out11513)) (.node (.leaf out11514) (.leaf 0))) (.leaf 0))))))) (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out11531))) (.node (.node (.leaf out11532) (.leaf out11533)) (.leaf 0)))) (.node (.node (.leaf 0) (.node (.node (.leaf out11540) (.leaf out11541)) (.node (.leaf out11542) (.leaf 0)))) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)))) (.leaf 0))

def copy54 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf copy00789)) (.node (.leaf copy00790) (.leaf copy00791)))) (.node (.node (.node (.leaf copy00792) (.leaf copy00793)) (.node (.leaf copy00794) (.leaf copy00795))) (.node (.node (.leaf copy00796) (.leaf copy00797)) (.node (.leaf copy00798) (.leaf copy00799)))))) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)

def file54 : Decode.Files where
  edge := fileOf 392348 256 11 edge54
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start54
  out := fileOf 1043642 64 14 out54
  cstart := fileOf 392349 2048 8 cstart54
  copy := fileOf 74685 64 11 copy54
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part54 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [864,865,866,867,868,869,870,871,872,873,874,875,876,877,878,879]
  | 2 => [108,109]
  | 3 => [11383,11384,11385,11391,11392,11393,11400,11401,11408,11409,11417,11418,11426,11438,11439,11440,11447,11448,11455,11456,11457,11464,11465,11477,11478,11479,11486,11499,11500,11501,11513,11514,11531,11532,11533,11540,11541,11542]
  | 4 => [108,109]
  | 5 => [789,790,791,792,793,794,795,796,797,798,799]
  | _ => []

def edge55 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00880) (.leaf edge00881)) (.node (.leaf edge00882) (.leaf edge00883))) (.node (.node (.leaf edge00884) (.leaf edge00885)) (.node (.leaf edge00886) (.leaf edge00887)))) (.node (.node (.node (.leaf edge00888) (.leaf edge00889)) (.node (.leaf edge00890) (.leaf edge00891))) (.node (.node (.leaf edge00892) (.leaf edge00893)) (.node (.leaf edge00894) (.leaf edge00895)))))))) (.leaf 0)))) (.leaf 0)

def start55 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf start00110) (.leaf start00111))))) (.leaf 0)))) (.leaf 0)

def cstart55 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf cstart00110) (.leaf cstart00111))))) (.leaf 0)))) (.leaf 0)

def out55 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out11549)) (.leaf 0))))) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out11563))) (.leaf 0))) (.node (.leaf 0) (.node (.node (.node (.leaf out11576) (.leaf out11577)) (.leaf 0)) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out11589)) (.node (.leaf out11590) (.leaf 0)))) (.leaf 0)) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf out11609)) (.node (.leaf out11610) (.leaf 0))) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out11622) (.leaf 0)))) (.node (.node (.node (.leaf out11624) (.leaf out11625)) (.node (.leaf out11626) (.leaf 0))) (.node (.node (.leaf 0) (.leaf out11629)) (.leaf 0)))) (.node (.node (.leaf 0) (.node (.node (.leaf out11636) (.leaf out11637)) (.leaf 0))) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf out11656) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)))) (.leaf 0))

def copy55 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf copy00799)))))) (.node (.node (.node (.node (.node (.leaf copy00800) (.leaf copy00801)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)))) (.leaf 0)

def file55 : Decode.Files where
  edge := fileOf 392348 256 11 edge55
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start55
  out := fileOf 1043642 64 14 out55
  cstart := fileOf 392349 2048 8 cstart55
  copy := fileOf 74685 64 11 copy55
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part55 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [880,881,882,883,884,885,886,887,888,889,890,891,892,893,894,895]
  | 2 => [110,111]
  | 3 => [11549,11563,11576,11577,11589,11590,11609,11610,11622,11624,11625,11626,11629,11636,11637,11656]
  | 4 => [110,111]
  | 5 => [799,800,801]
  | _ => []

def edge56 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.node (.leaf edge00896) (.leaf edge00897)) (.node (.leaf edge00898) (.leaf edge00899))) (.node (.node (.leaf edge00900) (.leaf edge00901)) (.node (.leaf edge00902) (.leaf edge00903)))) (.node (.node (.node (.leaf edge00904) (.leaf edge00905)) (.node (.leaf edge00906) (.leaf edge00907))) (.node (.node (.leaf edge00908) (.leaf edge00909)) (.node (.leaf edge00910) (.leaf edge00911))))) (.leaf 0)) (.leaf 0)) (.leaf 0))))) (.leaf 0)

def start56 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf start00112) (.leaf start00113)) (.leaf 0)) (.leaf 0)) (.leaf 0))))) (.leaf 0)

def cstart56 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf cstart00112) (.leaf cstart00113)) (.leaf 0)) (.leaf 0)) (.leaf 0))))) (.leaf 0)

def out56 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out11669)) (.node (.leaf out11670) (.leaf 0)))) (.leaf 0))) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf out11700) (.leaf out11701)) (.node (.leaf out11702) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.leaf out11708) (.leaf out11709)) (.node (.leaf out11710) (.leaf 0))))))) (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out11717)) (.node (.leaf out11718) (.leaf out11719)))) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out11725)) (.node (.leaf out11726) (.leaf out11727))))) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out11733)) (.node (.leaf out11734) (.leaf out11735)))) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out11743)))))) (.node (.node (.node (.node (.node (.leaf out11744) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out11751)))) (.node (.node (.node (.leaf out11752) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out11759))))) (.node (.node (.node (.node (.leaf out11760) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.node (.node (.node (.leaf out11768) (.leaf out11769)) (.leaf 0)) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf out11777)) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out11789)) (.node (.leaf out11790) (.leaf out11791))))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out11798) (.leaf out11799)))) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out11806) (.leaf out11807)))))) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out11814) (.leaf out11815)))) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out11823))))) (.node (.node (.node (.node (.leaf out11824) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.node (.leaf out11836) (.leaf out11837)) (.node (.leaf out11838) (.leaf 0))))))) (.leaf 0)) (.leaf 0)) (.leaf 0))))) (.leaf 0))

def copy56 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.leaf copy00801)) (.node (.leaf copy00802) (.leaf copy00803))) (.node (.node (.leaf copy00804) (.leaf copy00805)) (.node (.leaf copy00806) (.leaf copy00807)))) (.node (.node (.node (.leaf copy00808) (.leaf copy00809)) (.node (.leaf copy00810) (.leaf copy00811))) (.leaf 0))) (.leaf 0))) (.leaf 0)) (.leaf 0)))) (.leaf 0)

def file56 : Decode.Files where
  edge := fileOf 392348 256 11 edge56
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start56
  out := fileOf 1043642 64 14 out56
  cstart := fileOf 392349 2048 8 cstart56
  copy := fileOf 74685 64 11 copy56
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part56 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [896,897,898,899,900,901,902,903,904,905,906,907,908,909,910,911]
  | 2 => [112,113]
  | 3 => [11669,11670,11700,11701,11702,11708,11709,11710,11717,11718,11719,11725,11726,11727,11733,11734,11735,11743,11744,11751,11752,11759,11760,11768,11769,11777,11789,11790,11791,11798,11799,11806,11807,11814,11815,11823,11824,11836,11837,11838]
  | 4 => [112,113]
  | 5 => [801,802,803,804,805,806,807,808,809,810,811]
  | _ => []

end
end SharedRead.Family
