import Growth1324.Upper.Data.Copies.Windows.Part006
import Growth1324.Upper.Data.Copies.Windows.Part007
import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Check.Rows.Decode.RowDecoder

/-! The record files of the copy windows 27 to 29. A chunk that a window does not read is blank there, and
`partNN` lists the chunks with real records. -/
namespace SharedRead.Family
open PayTab (Tab)
open PacketJoin (fileOf mapsFile)
open WindowRaw
noncomputable section

def edge27 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00432) (.leaf edge00433)) (.node (.leaf edge00434) (.leaf edge00435))) (.node (.node (.leaf edge00436) (.leaf edge00437)) (.node (.leaf edge00438) (.leaf edge00439)))) (.node (.node (.node (.leaf edge00440) (.leaf edge00441)) (.node (.leaf edge00442) (.leaf edge00443))) (.node (.node (.leaf edge00444) (.leaf edge00445)) (.node (.leaf edge00446) (.leaf edge00447))))))) (.leaf 0)))) (.leaf 0)) (.leaf 0)

def start27 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf start00054) (.leaf start00055)))) (.leaf 0)))) (.leaf 0)) (.leaf 0)

def cstart27 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf cstart00054) (.leaf cstart00055)))) (.leaf 0)))) (.leaf 0)) (.leaf 0)

def out27 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf out06144) (.leaf out06145)) (.node (.leaf out06146) (.leaf out06147))) (.node (.node (.leaf out06148) (.leaf out06149)) (.node (.leaf 0) (.leaf out06151)))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf out06209)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out06295)))) (.node (.node (.node (.leaf out06296) (.leaf out06297)) (.node (.leaf out06298) (.leaf out06299))) (.node (.leaf 0) (.node (.leaf out06302) (.leaf 0)))))) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out06309)) (.node (.leaf out06310) (.leaf 0)))) (.leaf 0)) (.leaf 0))) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)

def copy27 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf copy00516) (.leaf copy00517)) (.node (.leaf copy00518) (.leaf copy00519)))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)

def file27 : Decode.Files where
  edge := fileOf 392348 256 11 edge27
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start27
  out := fileOf 1043642 64 14 out27
  cstart := fileOf 392349 2048 8 cstart27
  copy := fileOf 74685 64 11 copy27
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part27 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447]
  | 2 => [54,55]
  | 3 => [6144,6145,6146,6147,6148,6149,6151,6209,6295,6296,6297,6298,6299,6302,6309,6310]
  | 4 => [54,55]
  | 5 => [516,517,518,519]
  | _ => []

def edge28 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.leaf edge00448) (.leaf edge00449)) (.node (.leaf edge00450) (.leaf edge00451))) (.node (.node (.leaf edge00452) (.leaf edge00453)) (.node (.leaf edge00454) (.leaf edge00455)))) (.node (.node (.node (.leaf edge00456) (.leaf edge00457)) (.node (.leaf edge00458) (.leaf edge00459))) (.node (.node (.leaf edge00460) (.leaf edge00461)) (.node (.leaf edge00462) (.leaf edge00463))))) (.leaf 0)) (.leaf 0))))) (.leaf 0)) (.leaf 0)

def start28 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf start00056) (.leaf start00057)) (.leaf 0)) (.leaf 0))))) (.leaf 0)) (.leaf 0)

def cstart28 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf cstart00056) (.leaf cstart00057)) (.leaf 0)) (.leaf 0))))) (.leaf 0)) (.leaf 0)

def out28 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.leaf out06353)) (.node (.leaf 0) (.leaf out06355))) (.node (.node (.leaf 0) (.leaf out06357)) (.node (.leaf 0) (.leaf out06359)))) (.node (.node (.node (.leaf out06360) (.leaf out06361)) (.node (.leaf out06362) (.leaf out06363))) (.node (.leaf 0) (.node (.leaf 0) (.leaf out06367)))))) (.node (.node (.node (.node (.node (.leaf out06368) (.leaf out06369)) (.node (.leaf out06370) (.leaf out06371))) (.node (.node (.leaf out06372) (.leaf out06373)) (.leaf 0))) (.node (.node (.node (.leaf 0) (.leaf out06377)) (.node (.leaf out06378) (.leaf out06379))) (.leaf 0))) (.node (.node (.node (.leaf 0) (.node (.leaf out06386) (.leaf out06387))) (.node (.node (.leaf out06388) (.leaf 0)) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out06395))) (.node (.node (.leaf out06396) (.leaf 0)) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf out06404) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.node (.node (.node (.node (.leaf 0) (.leaf out06417)) (.node (.leaf out06418) (.leaf 0))) (.leaf 0)) (.node (.node (.node (.leaf 0) (.leaf out06425)) (.node (.leaf out06426) (.leaf 0))) (.leaf 0)))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf out06433)) (.node (.leaf out06434) (.leaf 0))) (.leaf 0)) (.node (.node (.leaf 0) (.node (.leaf out06442) (.leaf out06443))) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out06455)))) (.node (.node (.node (.leaf out06456) (.leaf out06457)) (.leaf 0)) (.leaf 0))))) (.node (.node (.node (.node (.node (.node (.leaf out06464) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out06478) (.leaf out06479))))) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out06491))) (.leaf 0)))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out06510) (.leaf out06511))))) (.node (.node (.node (.node (.leaf out06512) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))))) (.leaf 0))) (.leaf 0)) (.leaf 0)))) (.leaf 0)

def copy28 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf copy00519)))) (.node (.node (.node (.leaf copy00520) (.leaf copy00521)) (.node (.leaf copy00522) (.leaf copy00523))) (.node (.node (.leaf copy00524) (.leaf copy00525)) (.node (.leaf copy00526) (.leaf copy00527))))) (.node (.node (.node (.node (.leaf copy00528) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)

def file28 : Decode.Files where
  edge := fileOf 392348 256 11 edge28
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start28
  out := fileOf 1043642 64 14 out28
  cstart := fileOf 392349 2048 8 cstart28
  copy := fileOf 74685 64 11 copy28
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part28 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463]
  | 2 => [56,57]
  | 3 => [6353,6355,6357,6359,6360,6361,6362,6363,6367,6368,6369,6370,6371,6372,6373,6377,6378,6379,6386,6387,6388,6395,6396,6404,6417,6418,6425,6426,6433,6434,6442,6443,6455,6456,6457,6464,6478,6479,6491,6510,6511,6512]
  | 4 => [56,57]
  | 5 => [519,520,521,522,523,524,525,526,527,528]
  | _ => []

def edge29 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00464) (.leaf edge00465)) (.node (.leaf edge00466) (.leaf edge00467))) (.node (.node (.leaf edge00468) (.leaf edge00469)) (.node (.leaf edge00470) (.leaf edge00471)))) (.node (.node (.node (.leaf edge00472) (.leaf edge00473)) (.node (.leaf edge00474) (.leaf edge00475))) (.node (.node (.leaf edge00476) (.leaf edge00477)) (.node (.leaf edge00478) (.leaf edge00479)))))) (.leaf 0))))) (.leaf 0)) (.leaf 0)

def start29 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf start00058) (.leaf start00059))) (.leaf 0))))) (.leaf 0)) (.leaf 0)

def cstart29 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf cstart00058) (.leaf cstart00059))) (.leaf 0))))) (.leaf 0)) (.leaf 0)

def out29 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out06518) (.leaf out06519)))) (.node (.node (.node (.leaf out06520) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out06527)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf out06528) (.leaf 0)) (.node (.leaf 0) (.leaf out06531))) (.node (.node (.leaf out06532) (.leaf out06533)) (.node (.leaf 0) (.leaf out06535)))) (.node (.node (.node (.leaf 0) (.leaf out06537)) (.node (.leaf out06538) (.leaf out06539))) (.node (.leaf 0) (.node (.leaf out06542) (.leaf 0))))) (.node (.node (.node (.node (.leaf out06544) (.leaf 0)) (.leaf 0)) (.node (.node (.leaf out06548) (.leaf out06549)) (.node (.leaf out06550) (.leaf out06551)))) (.node (.node (.node (.leaf out06552) (.leaf out06553)) (.node (.leaf out06554) (.leaf out06555))) (.node (.node (.leaf out06556) (.leaf out06557)) (.node (.leaf out06558) (.leaf out06559)))))) (.node (.node (.node (.node (.node (.leaf out06560) (.leaf 0)) (.node (.leaf out06562) (.leaf out06563))) (.node (.node (.leaf out06564) (.leaf 0)) (.node (.leaf out06566) (.leaf out06567)))) (.node (.node (.node (.leaf out06568) (.leaf out06569)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf out06574) (.leaf out06575))))) (.node (.node (.node (.node (.leaf out06576) (.leaf out06577)) (.node (.leaf out06578) (.leaf 0))) (.node (.leaf 0) (.node (.leaf 0) (.leaf out06583)))) (.node (.node (.node (.leaf 0) (.leaf out06585)) (.node (.leaf out06586) (.leaf out06587))) (.node (.node (.leaf out06588) (.leaf 0)) (.leaf 0)))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf out06593)) (.node (.leaf out06594) (.leaf out06595))) (.node (.node (.leaf out06596) (.leaf out06597)) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf out06602) (.leaf out06603))) (.node (.node (.leaf out06604) (.leaf out06605)) (.node (.leaf out06606) (.leaf 0))))) (.node (.node (.node (.leaf 0) (.node (.leaf out06610) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf out06660) (.leaf out06661)) (.node (.leaf out06662) (.leaf out06663)))) (.node (.node (.node (.leaf out06664) (.leaf out06665)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf out06670) (.leaf 0))))) (.node (.node (.node (.node (.leaf out06672) (.leaf out06673)) (.node (.leaf out06674) (.leaf out06675))) (.leaf 0)) (.node (.node (.node (.leaf out06680) (.leaf out06681)) (.node (.leaf out06682) (.leaf out06683))) (.node (.node (.leaf out06684) (.leaf 0)) (.leaf 0))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf out06689)) (.node (.leaf out06690) (.leaf out06691))) (.node (.node (.leaf out06692) (.leaf out06693)) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf out06698) (.leaf out06699))) (.node (.node (.leaf out06700) (.leaf out06701)) (.node (.leaf out06702) (.leaf out06703))))) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out06707))) (.leaf 0)) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out06757)) (.node (.leaf 0) (.leaf out06759)))) (.node (.node (.node (.leaf out06760) (.leaf out06761)) (.node (.leaf out06762) (.leaf 0))) (.node (.leaf 0) (.node (.leaf 0) (.leaf out06767))))) (.node (.node (.node (.node (.leaf out06768) (.leaf out06769)) (.node (.leaf out06770) (.leaf out06771))) (.leaf 0)) (.node (.node (.node (.leaf out06776) (.leaf 0)) (.node (.leaf out06778) (.leaf out06779))) (.node (.node (.leaf out06780) (.leaf out06781)) (.node (.leaf out06782) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf out06786) (.leaf out06787))) (.node (.node (.leaf out06788) (.leaf out06789)) (.node (.leaf out06790) (.leaf 0)))) (.node (.node (.leaf 0) (.node (.leaf out06794) (.leaf 0))) (.leaf 0))) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf out06844) (.leaf 0)) (.node (.leaf out06846) (.leaf out06847))))))) (.node (.node (.node (.node (.node (.node (.leaf out06848) (.leaf out06849)) (.node (.leaf out06850) (.leaf 0))) (.node (.leaf 0) (.node (.leaf out06854) (.leaf 0)))) (.node (.node (.node (.leaf out06856) (.leaf out06857)) (.node (.leaf out06858) (.leaf out06859))) (.node (.leaf 0) (.node (.leaf 0) (.leaf out06863))))) (.leaf 0)) (.leaf 0)))) (.leaf 0))) (.leaf 0)))) (.leaf 0)

def copy29 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf copy00528) (.leaf copy00529)) (.node (.leaf copy00530) (.leaf copy00531))) (.node (.node (.leaf copy00532) (.leaf copy00533)) (.node (.leaf copy00534) (.leaf copy00535)))) (.node (.node (.node (.leaf copy00536) (.leaf copy00537)) (.node (.leaf copy00538) (.leaf copy00539))) (.node (.node (.leaf copy00540) (.leaf copy00541)) (.node (.leaf copy00542) (.leaf copy00543)))))) (.node (.node (.node (.node (.node (.leaf copy00544) (.leaf copy00545)) (.node (.leaf copy00546) (.leaf copy00547))) (.node (.node (.leaf copy00548) (.leaf copy00549)) (.node (.leaf copy00550) (.leaf copy00551)))) (.node (.node (.node (.leaf copy00552) (.leaf copy00553)) (.node (.leaf copy00554) (.leaf 0))) (.leaf 0))) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)

def file29 : Decode.Files where
  edge := fileOf 392348 256 11 edge29
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start29
  out := fileOf 1043642 64 14 out29
  cstart := fileOf 392349 2048 8 cstart29
  copy := fileOf 74685 64 11 copy29
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part29 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [464,465,466,467,468,469,470,471,472,473,474,475,476,477,478,479]
  | 2 => [58,59]
  | 3 => [6518,6519,6520,6527,6528,6531,6532,6533,6535,6537,6538,6539,6542,6544,6548,6549,6550,6551,6552,6553,6554,6555,6556,6557,6558,6559,6560,6562,6563,6564,6566,6567,6568,6569,6574,6575,6576,6577,6578,6583,6585,6586,6587,6588,6593,6594,6595,6596,6597,6602,6603,6604,6605,6606,6610,6660,6661,6662,6663,6664,6665,6670,6672,6673,6674,6675,6680,6681,6682,6683,6684,6689,6690,6691,6692,6693,6698,6699,6700,6701,6702,6703,6707,6757,6759,6760,6761,6762,6767,6768,6769,6770,6771,6776,6778,6779,6780,6781,6782,6786,6787,6788,6789,6790,6794,6844,6846,6847,6848,6849,6850,6854,6856,6857,6858,6859,6863]
  | 4 => [58,59]
  | 5 => [528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553,554]
  | _ => []

end
end SharedRead.Family
