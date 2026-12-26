import Growth1324.Upper.Data.Copies.Windows.Part010
import Growth1324.Upper.Data.Copies.Windows.Part011
import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Check.Rows.Decode.RowDecoder

/-! The record files of the copy windows 44 to 46. A chunk that a window does not read is blank there, and
`partNN` lists the chunks with real records. -/
namespace SharedRead.Family
open PayTab (Tab)
open PacketJoin (fileOf mapsFile)
open WindowRaw
noncomputable section

def edge44 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.leaf edge00704) (.leaf edge00705)) (.node (.leaf edge00706) (.leaf edge00707))) (.node (.node (.leaf edge00708) (.leaf edge00709)) (.node (.leaf edge00710) (.leaf edge00711)))) (.node (.node (.node (.leaf edge00712) (.leaf edge00713)) (.node (.leaf edge00714) (.leaf edge00715))) (.node (.node (.leaf edge00716) (.leaf edge00717)) (.node (.leaf edge00718) (.leaf edge00719))))) (.leaf 0)) (.leaf 0)))) (.leaf 0))) (.leaf 0)

def start44 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf start00088) (.leaf start00089)) (.leaf 0)) (.leaf 0)))) (.leaf 0))) (.leaf 0)

def cstart44 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf cstart00088) (.leaf cstart00089)) (.leaf 0)) (.leaf 0)))) (.leaf 0))) (.leaf 0)

def out44 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf out09610) (.leaf out09611))) (.leaf 0))) (.node (.node (.node (.leaf 0) (.node (.leaf out09618) (.leaf 0))) (.node (.node (.leaf out09620) (.leaf out09621)) (.node (.leaf out09622) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf out09625)) (.node (.leaf out09626) (.leaf out09627))) (.node (.node (.leaf out09628) (.leaf 0)) (.node (.leaf out09630) (.leaf out09631)))))) (.node (.node (.node (.node (.node (.leaf out09632) (.leaf out09633)) (.node (.leaf 0) (.leaf out09635))) (.node (.node (.leaf out09636) (.leaf out09637)) (.node (.leaf out09638) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out09645)) (.node (.leaf 0) (.leaf out09647))))) (.node (.node (.node (.node (.leaf out09648) (.leaf 0)) (.node (.leaf out09650) (.leaf out09651))) (.node (.node (.leaf out09652) (.leaf out09653)) (.node (.leaf out09654) (.leaf out09655)))) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out09662) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf out09664) (.leaf out09665)) (.node (.leaf 0) (.leaf out09667))) (.node (.node (.leaf out09668) (.leaf 0)) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out09675))) (.node (.node (.leaf out09676) (.leaf 0)) (.leaf 0)))) (.node (.node (.leaf 0) (.node (.node (.leaf out09684) (.leaf 0)) (.leaf 0))) (.leaf 0))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf out09697)) (.node (.leaf out09698) (.leaf out09699))) (.leaf 0)) (.node (.node (.node (.leaf 0) (.leaf out09705)) (.node (.leaf 0) (.leaf out09707))) (.node (.node (.leaf 0) (.leaf out09709)) (.leaf 0)))) (.node (.node (.node (.node (.leaf out09712) (.leaf out09713)) (.node (.leaf out09714) (.leaf out09715))) (.node (.node (.leaf 0) (.leaf out09717)) (.node (.leaf out09718) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out09725)) (.node (.leaf out09726) (.leaf 0)))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out09733)) (.node (.leaf out09734) (.leaf 0)))) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out09742) (.leaf 0))))) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out09755))) (.node (.node (.leaf out09756) (.leaf 0)) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out09763))) (.node (.node (.leaf out09764) (.leaf 0)) (.leaf 0))) (.node (.leaf 0) (.node (.node (.leaf out09772) (.leaf out09773)) (.leaf 0)))) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out09781)) (.leaf 0))) (.leaf 0)))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf out09793)) (.node (.leaf out09794) (.leaf out09795))) (.leaf 0)) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out09803))) (.leaf 0))) (.node (.leaf 0) (.node (.node (.node (.leaf out09816) (.leaf out09817)) (.leaf 0)) (.leaf 0)))) (.leaf 0))) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0))

def copy44 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf copy00669)) (.node (.leaf copy00670) (.leaf copy00671)))))) (.node (.node (.node (.node (.node (.leaf copy00672) (.leaf copy00673)) (.node (.leaf copy00674) (.leaf copy00675))) (.node (.node (.leaf copy00676) (.leaf copy00677)) (.node (.leaf copy00678) (.leaf copy00679)))) (.node (.node (.node (.leaf copy00680) (.leaf copy00681)) (.node (.leaf copy00682) (.leaf copy00683))) (.node (.node (.leaf copy00684) (.leaf copy00685)) (.node (.leaf copy00686) (.leaf 0))))) (.leaf 0))) (.leaf 0))) (.leaf 0))) (.leaf 0)

def file44 : Decode.Files where
  edge := fileOf 392348 256 11 edge44
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start44
  out := fileOf 1043642 64 14 out44
  cstart := fileOf 392349 2048 8 cstart44
  copy := fileOf 74685 64 11 copy44
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part44 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719]
  | 2 => [88,89]
  | 3 => [9610,9611,9618,9620,9621,9622,9625,9626,9627,9628,9630,9631,9632,9633,9635,9636,9637,9638,9645,9647,9648,9650,9651,9652,9653,9654,9655,9662,9664,9665,9667,9668,9675,9676,9684,9697,9698,9699,9705,9707,9709,9712,9713,9714,9715,9717,9718,9725,9726,9733,9734,9742,9755,9756,9763,9764,9772,9773,9781,9793,9794,9795,9803,9816,9817]
  | 4 => [88,89]
  | 5 => [669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686]
  | _ => []

def edge45 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00720) (.leaf edge00721)) (.node (.leaf edge00722) (.leaf edge00723))) (.node (.node (.leaf edge00724) (.leaf edge00725)) (.node (.leaf edge00726) (.leaf edge00727)))) (.node (.node (.node (.leaf edge00728) (.leaf edge00729)) (.node (.leaf edge00730) (.leaf edge00731))) (.node (.node (.leaf edge00732) (.leaf edge00733)) (.node (.leaf edge00734) (.leaf edge00735)))))) (.leaf 0)))) (.leaf 0))) (.leaf 0)

def start45 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf start00090) (.leaf start00091))) (.leaf 0)))) (.leaf 0))) (.leaf 0)

def cstart45 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf cstart00090) (.leaf cstart00091))) (.leaf 0)))) (.leaf 0))) (.leaf 0)

def out45 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out09829)) (.leaf 0))) (.leaf 0)) (.node (.leaf 0) (.node (.node (.node (.leaf out09848) (.leaf out09849)) (.node (.leaf out09850) (.leaf 0))) (.leaf 0)))))) (.node (.node (.node (.node (.node (.node (.node (.leaf out09856) (.leaf out09857)) (.node (.leaf out09858) (.leaf 0))) (.leaf 0)) (.node (.node (.node (.leaf 0) (.leaf out09865)) (.node (.leaf out09866) (.leaf 0))) (.node (.node (.leaf 0) (.leaf out09869)) (.node (.leaf 0) (.leaf out09871))))) (.node (.node (.node (.leaf 0) (.node (.leaf out09874) (.leaf 0))) (.node (.node (.leaf out09876) (.leaf out09877)) (.node (.leaf out09878) (.leaf 0)))) (.node (.node (.node (.leaf out09880) (.leaf 0)) (.node (.leaf out09882) (.leaf 0))) (.node (.leaf 0) (.node (.leaf 0) (.leaf out09887)))))) (.node (.node (.node (.node (.node (.leaf out09888) (.leaf out09889)) (.node (.leaf out09890) (.leaf out09891))) (.node (.node (.leaf out09892) (.leaf 0)) (.node (.leaf out09894) (.leaf out09895)))) (.node (.node (.node (.leaf out09896) (.leaf out09897)) (.node (.leaf 0) (.leaf out09899))) (.node (.node (.leaf out09900) (.leaf 0)) (.node (.leaf out09902) (.leaf out09903))))) (.node (.node (.node (.node (.leaf out09904) (.leaf out09905)) (.node (.leaf out09906) (.leaf out09907))) (.node (.node (.leaf out09908) (.leaf out09909)) (.leaf 0))) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out09917)) (.node (.leaf 0) (.leaf out09919))))))) (.node (.node (.node (.node (.node (.node (.leaf out09920) (.leaf out09921)) (.node (.leaf out09922) (.leaf out09923))) (.node (.node (.leaf out09924) (.leaf 0)) (.node (.leaf out09926) (.leaf out09927)))) (.node (.node (.node (.leaf out09928) (.leaf out09929)) (.leaf 0)) (.leaf 0))) (.node (.node (.node (.node (.leaf out09936) (.leaf 0)) (.node (.leaf out09938) (.leaf out09939))) (.node (.node (.leaf 0) (.leaf out09941)) (.node (.leaf out09942) (.leaf out09943)))) (.node (.node (.node (.leaf out09944) (.leaf out09945)) (.node (.leaf out09946) (.leaf 0))) (.leaf 0)))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf out09954) (.leaf out09955))) (.node (.node (.leaf out09956) (.leaf out09957)) (.node (.leaf out09958) (.leaf out09959)))) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out09966) (.leaf out09967))))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out09975)))) (.leaf 0)))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf out09988) (.leaf out09989)) (.node (.leaf out09990) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.leaf out09996) (.leaf 0)) (.node (.leaf out09998) (.leaf 0))))) (.node (.node (.node (.node (.leaf out10000) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0))))) (.leaf 0)) (.leaf 0))

def copy45 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf copy00686) (.leaf copy00687))))) (.node (.node (.node (.node (.leaf copy00688) (.leaf copy00689)) (.node (.leaf copy00690) (.leaf copy00691))) (.node (.node (.leaf copy00692) (.leaf copy00693)) (.node (.leaf copy00694) (.leaf copy00695)))) (.node (.node (.node (.leaf copy00696) (.leaf copy00697)) (.node (.leaf copy00698) (.leaf copy00699))) (.node (.node (.leaf copy00700) (.leaf copy00701)) (.node (.leaf copy00702) (.leaf copy00703))))))) (.node (.node (.node (.node (.node (.node (.leaf copy00704) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0))) (.leaf 0)

def file45 : Decode.Files where
  edge := fileOf 392348 256 11 edge45
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start45
  out := fileOf 1043642 64 14 out45
  cstart := fileOf 392349 2048 8 cstart45
  copy := fileOf 74685 64 11 copy45
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part45 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735]
  | 2 => [90,91]
  | 3 => [9829,9848,9849,9850,9856,9857,9858,9865,9866,9869,9871,9874,9876,9877,9878,9880,9882,9887,9888,9889,9890,9891,9892,9894,9895,9896,9897,9899,9900,9902,9903,9904,9905,9906,9907,9908,9909,9917,9919,9920,9921,9922,9923,9924,9926,9927,9928,9929,9936,9938,9939,9941,9942,9943,9944,9945,9946,9954,9955,9956,9957,9958,9959,9966,9967,9975,9988,9989,9990,9996,9998,10000]
  | 4 => [90,91]
  | 5 => [686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703,704]
  | _ => []

def edge46 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf edge00736) (.leaf edge00737)) (.node (.leaf edge00738) (.leaf edge00739))) (.node (.node (.leaf edge00740) (.leaf edge00741)) (.node (.leaf edge00742) (.leaf edge00743)))) (.node (.node (.node (.leaf edge00744) (.leaf edge00745)) (.node (.leaf edge00746) (.leaf edge00747))) (.node (.node (.leaf edge00748) (.leaf edge00749)) (.node (.leaf edge00750) (.leaf edge00751))))) (.leaf 0))))) (.leaf 0))) (.leaf 0)

def start46 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf start00092) (.leaf start00093)) (.leaf 0))))) (.leaf 0))) (.leaf 0)

def cstart46 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf cstart00092) (.leaf cstart00093)) (.leaf 0))))) (.leaf 0))) (.leaf 0)

def out46 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out10003))) (.node (.node (.leaf out10004) (.leaf out10005)) (.node (.leaf out10006) (.leaf 0)))) (.node (.node (.node (.leaf out10008) (.leaf out10009)) (.node (.leaf out10010) (.leaf out10011))) (.node (.node (.leaf out10012) (.leaf out10013)) (.node (.leaf out10014) (.leaf out10015)))))) (.node (.node (.node (.node (.node (.leaf out10016) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out10023)))) (.node (.node (.node (.leaf 0) (.leaf out10025)) (.node (.leaf out10026) (.leaf out10027))) (.node (.node (.leaf out10028) (.leaf 0)) (.node (.leaf out10030) (.leaf out10031))))) (.node (.node (.node (.node (.leaf out10032) (.leaf out10033)) (.leaf 0)) (.leaf 0)) (.node (.node (.node (.leaf out10040) (.leaf 0)) (.node (.leaf out10042) (.leaf out10043))) (.node (.node (.leaf 0) (.leaf out10045)) (.node (.leaf out10046) (.leaf 0))))))) (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out10053)) (.node (.leaf out10054) (.leaf out10055)))) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out10062) (.leaf out10063))))) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out10075))) (.node (.node (.leaf out10076) (.leaf 0)) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out10083))) (.node (.node (.leaf 0) (.leaf out10085)) (.node (.leaf 0) (.leaf out10087)))) (.node (.node (.leaf 0) (.node (.leaf out10090) (.leaf out10091))) (.node (.node (.leaf out10092) (.leaf out10093)) (.node (.leaf out10094) (.leaf out10095))))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out10103)))) (.node (.node (.node (.leaf out10104) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out10111)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf out10112) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.node (.node (.node (.leaf out10120) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out10133)) (.node (.leaf out10134) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out10141)) (.node (.leaf out10142) (.leaf 0)))))) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out10149)) (.node (.leaf out10150) (.leaf out10151)))) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out10159))))) (.node (.node (.node (.node (.leaf out10160) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out10171))) (.node (.node (.leaf out10172) (.leaf out10173)) (.leaf 0)))))) (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf out10180) (.leaf out10181)) (.leaf 0))) (.leaf 0)) (.node (.node (.node (.leaf 0) (.node (.leaf out10194) (.leaf out10195))) (.node (.node (.leaf out10196) (.leaf 0)) (.leaf 0))) (.leaf 0))) (.leaf 0))))))) (.leaf 0)) (.leaf 0))

def copy46 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.leaf copy00704) (.leaf copy00705)) (.node (.leaf copy00706) (.leaf copy00707))) (.node (.node (.leaf copy00708) (.leaf copy00709)) (.node (.leaf copy00710) (.leaf copy00711)))) (.node (.node (.node (.leaf copy00712) (.leaf copy00713)) (.node (.leaf copy00714) (.leaf copy00715))) (.node (.node (.leaf copy00716) (.leaf copy00717)) (.node (.leaf copy00718) (.leaf copy00719))))) (.node (.node (.node (.node (.leaf copy00720) (.leaf copy00721)) (.node (.leaf copy00722) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0)))) (.leaf 0))) (.leaf 0)

def file46 : Decode.Files where
  edge := fileOf 392348 256 11 edge46
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start46
  out := fileOf 1043642 64 14 out46
  cstart := fileOf 392349 2048 8 cstart46
  copy := fileOf 74685 64 11 copy46
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part46 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751]
  | 2 => [92,93]
  | 3 => [10003,10004,10005,10006,10008,10009,10010,10011,10012,10013,10014,10015,10016,10023,10025,10026,10027,10028,10030,10031,10032,10033,10040,10042,10043,10045,10046,10053,10054,10055,10062,10063,10075,10076,10083,10085,10087,10090,10091,10092,10093,10094,10095,10103,10104,10111,10112,10120,10133,10134,10141,10142,10149,10150,10151,10159,10160,10171,10172,10173,10180,10181,10194,10195,10196]
  | 4 => [92,93]
  | 5 => [704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722]
  | _ => []

end
end SharedRead.Family
