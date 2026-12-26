import Growth1324.Upper.Data.Copies.Windows.Part007
import Growth1324.Upper.Data.Copies.Windows.Part008
import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Check.Rows.Decode.RowDecoder

/-! The record files of the copy windows 30 to 34. A chunk that a window does not read is blank there, and
`partNN` lists the chunks with real records. -/
namespace SharedRead.Family
open PayTab (Tab)
open PacketJoin (fileOf mapsFile)
open WindowRaw
noncomputable section

def edge30 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf edge00480) (.leaf edge00481)) (.node (.leaf edge00482) (.leaf edge00483))) (.node (.node (.leaf edge00484) (.leaf edge00485)) (.node (.leaf edge00486) (.leaf edge00487)))) (.node (.node (.node (.leaf edge00488) (.leaf edge00489)) (.node (.leaf edge00490) (.leaf edge00491))) (.node (.node (.leaf edge00492) (.leaf edge00493)) (.node (.leaf edge00494) (.leaf edge00495))))) (.leaf 0)))))) (.leaf 0)) (.leaf 0)

def start30 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf start00060) (.leaf start00061)) (.leaf 0)))))) (.leaf 0)) (.leaf 0)

def cstart30 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf cstart00060) (.leaf cstart00061)) (.leaf 0)))))) (.leaf 0)) (.leaf 0)

def out30 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf out06913)) (.node (.leaf out06914) (.leaf out06915))) (.node (.node (.leaf out06916) (.leaf out06917)) (.node (.leaf out06918) (.leaf 0)))) (.node (.node (.node (.leaf out06920) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf out06977)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf out07064) (.leaf out07065)) (.node (.leaf out07066) (.leaf out07067))) (.node (.node (.leaf out07068) (.leaf 0)) (.node (.leaf 0) (.leaf out07071)))))) (.leaf 0)) (.leaf 0))))) (.leaf 0)))) (.leaf 0)

def copy30 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf copy00554) (.leaf copy00555))) (.node (.node (.leaf copy00556) (.leaf 0)) (.leaf 0)))) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)

def file30 : Decode.Files where
  edge := fileOf 392348 256 11 edge30
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start30
  out := fileOf 1043642 64 14 out30
  cstart := fileOf 392349 2048 8 cstart30
  copy := fileOf 74685 64 11 copy30
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part30 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495]
  | 2 => [60,61]
  | 3 => [6913,6914,6915,6916,6917,6918,6920,6977,7064,7065,7066,7067,7068,7071]
  | 4 => [60,61]
  | 5 => [554,555,556]
  | _ => []

def edge31 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00496) (.leaf edge00497)) (.node (.leaf edge00498) (.leaf edge00499))) (.node (.node (.leaf edge00500) (.leaf edge00501)) (.node (.leaf edge00502) (.leaf edge00503)))) (.node (.node (.node (.leaf edge00504) (.leaf edge00505)) (.node (.leaf edge00506) (.leaf edge00507))) (.node (.node (.leaf edge00508) (.leaf edge00509)) (.node (.leaf edge00510) (.leaf edge00511)))))))))) (.leaf 0)) (.leaf 0)

def start31 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf start00062) (.leaf start00063))))))) (.leaf 0)) (.leaf 0)

def cstart31 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf cstart00062) (.leaf cstart00063))))))) (.leaf 0)) (.leaf 0)

def out31 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.leaf out07121)) (.node (.leaf 0) (.leaf out07123))) (.node (.node (.leaf out07124) (.leaf out07125)) (.leaf 0))) (.node (.node (.node (.leaf out07128) (.leaf out07129)) (.node (.leaf out07130) (.leaf out07131))) (.node (.node (.leaf out07132) (.leaf 0)) (.leaf 0))))) (.node (.node (.node (.node (.node (.leaf out07136) (.leaf out07137)) (.node (.leaf out07138) (.leaf out07139))) (.node (.node (.leaf out07140) (.leaf out07141)) (.leaf 0))) (.node (.node (.node (.leaf 0) (.leaf out07145)) (.node (.leaf 0) (.leaf out07147))) (.node (.node (.leaf out07148) (.leaf out07149)) (.node (.leaf out07150) (.leaf 0))))) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out07155))) (.node (.node (.leaf out07156) (.leaf out07157)) (.node (.leaf out07158) (.leaf out07159)))) (.node (.leaf 0) (.node (.node (.leaf out07164) (.leaf 0)) (.node (.leaf out07166) (.leaf out07167))))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf out07168) (.leaf out07169)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf out07174) (.leaf out07175)))) (.node (.node (.node (.leaf out07176) (.leaf out07177)) (.node (.leaf out07178) (.leaf out07179))) (.node (.leaf 0) (.node (.leaf out07182) (.leaf 0))))) (.leaf 0)) (.leaf 0)) (.node (.node (.node (.node (.node (.node (.leaf out07232) (.leaf 0)) (.node (.leaf out07234) (.leaf out07235))) (.node (.node (.leaf out07236) (.leaf out07237)) (.node (.leaf out07238) (.leaf 0)))) (.node (.node (.leaf 0) (.node (.leaf out07242) (.leaf out07243))) (.node (.node (.leaf out07244) (.leaf out07245)) (.node (.leaf out07246) (.leaf 0))))) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out07251))) (.node (.node (.leaf out07252) (.leaf out07253)) (.node (.leaf out07254) (.leaf out07255)))) (.node (.node (.node (.leaf out07256) (.leaf out07257)) (.leaf 0)) (.node (.node (.leaf 0) (.leaf out07261)) (.node (.leaf out07262) (.leaf out07263)))))) (.node (.node (.node (.node (.node (.leaf out07264) (.leaf out07265)) (.node (.leaf out07266) (.leaf 0))) (.node (.node (.leaf 0) (.leaf out07269)) (.leaf 0))) (.leaf 0)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out07319)))) (.node (.node (.node (.leaf 0) (.leaf out07321)) (.node (.leaf out07322) (.leaf out07323))) (.node (.node (.leaf out07324) (.leaf out07325)) (.node (.leaf out07326) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf out07329)) (.node (.leaf 0) (.leaf out07331))) (.node (.node (.leaf out07332) (.leaf out07333)) (.node (.leaf out07334) (.leaf out07335)))) (.node (.node (.leaf 0) (.node (.leaf out07338) (.leaf 0))) (.leaf 0))) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf out07388) (.leaf out07389)) (.node (.leaf out07390) (.leaf out07391)))))) (.node (.node (.node (.node (.node (.leaf out07392) (.leaf out07393)) (.node (.leaf 0) (.leaf out07395))) (.leaf 0)) (.leaf 0)) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf out07452) (.leaf 0)) (.leaf 0))))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0))))) (.leaf 0)

def copy31 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf copy00556) (.leaf copy00557)) (.node (.leaf copy00558) (.leaf copy00559))))) (.node (.node (.node (.node (.leaf copy00560) (.leaf copy00561)) (.node (.leaf copy00562) (.leaf copy00563))) (.node (.node (.leaf copy00564) (.leaf copy00565)) (.node (.leaf copy00566) (.leaf copy00567)))) (.node (.node (.node (.leaf copy00568) (.leaf copy00569)) (.node (.leaf copy00570) (.leaf copy00571))) (.node (.node (.leaf copy00572) (.leaf copy00573)) (.leaf 0)))))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)

def file31 : Decode.Files where
  edge := fileOf 392348 256 11 edge31
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start31
  out := fileOf 1043642 64 14 out31
  cstart := fileOf 392349 2048 8 cstart31
  copy := fileOf 74685 64 11 copy31
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part31 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511]
  | 2 => [62,63]
  | 3 => [7121,7123,7124,7125,7128,7129,7130,7131,7132,7136,7137,7138,7139,7140,7141,7145,7147,7148,7149,7150,7155,7156,7157,7158,7159,7164,7166,7167,7168,7169,7174,7175,7176,7177,7178,7179,7182,7232,7234,7235,7236,7237,7238,7242,7243,7244,7245,7246,7251,7252,7253,7254,7255,7256,7257,7261,7262,7263,7264,7265,7266,7269,7319,7321,7322,7323,7324,7325,7326,7329,7331,7332,7333,7334,7335,7338,7388,7389,7390,7391,7392,7393,7395,7452]
  | 4 => [62,63]
  | 5 => [556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573]
  | _ => []

def edge32 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf edge00512) (.leaf edge00513)) (.node (.leaf edge00514) (.leaf edge00515))) (.node (.node (.leaf edge00516) (.leaf edge00517)) (.node (.leaf edge00518) (.leaf edge00519)))) (.node (.node (.node (.leaf edge00520) (.leaf edge00521)) (.node (.leaf edge00522) (.leaf edge00523))) (.node (.node (.leaf edge00524) (.leaf edge00525)) (.node (.leaf edge00526) (.leaf edge00527))))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)

def start32 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf start00065)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)

def cstart32 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf cstart00065)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)

def out32 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out07539))) (.node (.node (.leaf out07540) (.leaf out07541)) (.node (.leaf out07542) (.leaf out07543)))) (.node (.node (.leaf 0) (.node (.leaf out07546) (.leaf 0))) (.leaf 0)))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf out07553)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf out07596) (.leaf out07597)) (.node (.leaf out07598) (.leaf out07599))))) (.node (.node (.node (.node (.leaf out07600) (.leaf 0)) (.node (.leaf 0) (.leaf out07603))) (.node (.node (.leaf out07604) (.leaf out07605)) (.node (.leaf out07606) (.leaf out07607)))) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out07611))) (.node (.node (.leaf out07612) (.leaf out07613)) (.node (.leaf out07614) (.leaf out07615))))))) (.node (.node (.node (.node (.node (.node (.leaf out07616) (.leaf 0)) (.leaf 0)) (.node (.node (.leaf out07620) (.leaf out07621)) (.node (.leaf out07622) (.leaf out07623)))) (.node (.node (.node (.leaf out07624) (.leaf out07625)) (.leaf 0)) (.node (.node (.leaf 0) (.leaf out07629)) (.leaf 0)))) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out07679)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf out07680) (.leaf out07681)) (.node (.leaf out07682) (.leaf 0))) (.node (.leaf 0) (.node (.leaf out07686) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)))))) (.leaf 0)

def copy32 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf copy00573)) (.node (.leaf copy00574) (.leaf copy00575))))))) (.node (.node (.node (.node (.node (.node (.leaf copy00576) (.leaf copy00577)) (.node (.leaf copy00578) (.leaf copy00579))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0)

def file32 : Decode.Files where
  edge := fileOf 392348 256 11 edge32
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start32
  out := fileOf 1043642 64 14 out32
  cstart := fileOf 392349 2048 8 cstart32
  copy := fileOf 74685 64 11 copy32
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part32 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527]
  | 2 => [65]
  | 3 => [7539,7540,7541,7542,7543,7546,7553,7596,7597,7598,7599,7600,7603,7604,7605,7606,7607,7611,7612,7613,7614,7615,7616,7620,7621,7622,7623,7624,7625,7629,7679,7680,7681,7682,7686]
  | 4 => [65]
  | 5 => [573,574,575,576,577,578,579]
  | _ => []

def edge33 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00528) (.leaf edge00529)) (.node (.leaf edge00530) (.leaf edge00531))) (.node (.node (.leaf edge00532) (.leaf edge00533)) (.node (.leaf edge00534) (.leaf edge00535)))) (.node (.node (.node (.leaf edge00536) (.leaf edge00537)) (.node (.leaf edge00538) (.leaf edge00539))) (.node (.node (.leaf edge00540) (.leaf edge00541)) (.node (.leaf edge00542) (.leaf edge00543)))))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)

def start33 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf start00066) (.leaf start00067))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)

def cstart33 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf cstart00066) (.leaf cstart00067))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)

def out33 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf out07737)) (.node (.leaf out07738) (.leaf out07739))) (.node (.node (.leaf out07740) (.leaf out07741)) (.node (.leaf 0) (.leaf out07743))))))) (.node (.node (.node (.node (.node (.node (.leaf out07744) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf out07801)) (.leaf 0)) (.leaf 0)))))) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf out07888) (.leaf out07889)) (.node (.leaf out07890) (.leaf out07891))) (.node (.leaf 0) (.node (.leaf 0) (.leaf out07895)))) (.leaf 0))) (.leaf 0)))) (.leaf 0)))))) (.leaf 0)

def copy33 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf copy00579))) (.node (.node (.leaf copy00580) (.leaf copy00581)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0)

def file33 : Decode.Files where
  edge := fileOf 392348 256 11 edge33
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start33
  out := fileOf 1043642 64 14 out33
  cstart := fileOf 392349 2048 8 cstart33
  copy := fileOf 74685 64 11 copy33
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part33 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543]
  | 2 => [66,67]
  | 3 => [7737,7738,7739,7740,7741,7743,7744,7801,7888,7889,7890,7891,7895]
  | 4 => [66,67]
  | 5 => [579,580,581]
  | _ => []

def edge34 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf edge00544) (.leaf edge00545)) (.node (.leaf edge00546) (.leaf edge00547))) (.node (.node (.leaf edge00548) (.leaf edge00549)) (.node (.leaf edge00550) (.leaf edge00551)))) (.node (.node (.node (.leaf edge00552) (.leaf edge00553)) (.node (.leaf edge00554) (.leaf edge00555))) (.node (.node (.leaf edge00556) (.leaf edge00557)) (.node (.leaf edge00558) (.leaf edge00559))))) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)

def start34 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf start00068) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)

def cstart34 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf cstart00068) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)

def out34 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf out07945)) (.node (.leaf out07946) (.leaf out07947))) (.node (.node (.leaf out07948) (.leaf out07949)) (.leaf 0)))) (.node (.node (.node (.node (.leaf out07952) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf out08002) (.leaf out08003))) (.node (.node (.leaf out08004) (.leaf out08005)) (.node (.leaf out08006) (.leaf out08007)))) (.node (.node (.node (.leaf out08008) (.leaf out08009)) (.leaf 0)) (.leaf 0))) (.node (.node (.node (.node (.leaf out08016) (.leaf out08017)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out08067))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)))))))) (.leaf 0)

def copy34 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf copy00581)) (.node (.leaf copy00582) (.leaf copy00583)))) (.node (.node (.node (.leaf copy00584) (.leaf copy00585)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0)

def file34 : Decode.Files where
  edge := fileOf 392348 256 11 edge34
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start34
  out := fileOf 1043642 64 14 out34
  cstart := fileOf 392349 2048 8 cstart34
  copy := fileOf 74685 64 11 copy34
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part34 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559]
  | 2 => [68]
  | 3 => [7945,7946,7947,7948,7949,7952,8002,8003,8004,8005,8006,8007,8008,8009,8016,8017,8067]
  | 4 => [68]
  | 5 => [581,582,583,584,585]
  | _ => []

end
end SharedRead.Family
