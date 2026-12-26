import Growth1324.Upper.Data.Copies.Windows.Part004
import Growth1324.Upper.Data.Copies.Windows.Part005
import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Check.Rows.Decode.RowDecoder

/-! The record files of the copy windows 21 to 24. A chunk that a window does not read is blank there, and
`partNN` lists the chunks with real records. -/
namespace SharedRead.Family
open PayTab (Tab)
open PacketJoin (fileOf mapsFile)
open WindowRaw
noncomputable section

def edge21 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00336) (.leaf edge00337)) (.node (.leaf edge00338) (.leaf edge00339))) (.node (.node (.leaf edge00340) (.leaf edge00341)) (.node (.leaf edge00342) (.leaf edge00343)))) (.node (.node (.node (.leaf edge00344) (.leaf edge00345)) (.node (.leaf edge00346) (.leaf edge00347))) (.node (.node (.leaf edge00348) (.leaf edge00349)) (.node (.leaf edge00350) (.leaf edge00351)))))) (.leaf 0))) (.leaf 0))) (.leaf 0)) (.leaf 0)

def start21 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf start00042) (.leaf 0))) (.leaf 0))) (.leaf 0))) (.leaf 0)) (.leaf 0)

def cstart21 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf cstart00042) (.leaf 0))) (.leaf 0))) (.leaf 0))) (.leaf 0)) (.leaf 0)

def out21 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf out04154) (.leaf out04155))) (.node (.node (.leaf out04156) (.leaf out04157)) (.node (.leaf 0) (.leaf out04159))))))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out04166) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out04173)) (.node (.leaf out04174) (.leaf 0))))) (.leaf 0)) (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.leaf out04209)) (.node (.leaf 0) (.leaf out04211))) (.node (.node (.leaf out04212) (.leaf out04213)) (.node (.leaf out04214) (.leaf out04215)))) (.node (.node (.node (.leaf out04216) (.leaf out04217)) (.node (.leaf out04218) (.leaf 0))) (.leaf 0)))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf out04225)) (.leaf 0)) (.leaf 0)) (.node (.node (.node (.leaf out04232) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf out04268) (.leaf 0)) (.node (.leaf out04270) (.leaf 0))))) (.node (.node (.leaf 0) (.node (.node (.leaf out04276) (.leaf 0)) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out04283))) (.leaf 0))))) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf out04290) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out04319)))))) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)

def copy21 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf copy00404) (.leaf copy00405)) (.node (.leaf copy00406) (.leaf copy00407)))) (.node (.node (.node (.leaf copy00408) (.leaf copy00409)) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0)

def file21 : Decode.Files where
  edge := fileOf 392348 256 11 edge21
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start21
  out := fileOf 1043642 64 14 out21
  cstart := fileOf 392349 2048 8 cstart21
  copy := fileOf 74685 64 11 copy21
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part21 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351]
  | 2 => [42]
  | 3 => [4154,4155,4156,4157,4159,4166,4173,4174,4209,4211,4212,4213,4214,4215,4216,4217,4218,4225,4232,4268,4270,4276,4283,4290,4319]
  | 4 => [42]
  | 5 => [404,405,406,407,408,409]
  | _ => []

def edge22 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf edge00352) (.leaf edge00353)) (.node (.leaf edge00354) (.leaf edge00355))) (.node (.node (.leaf edge00356) (.leaf edge00357)) (.node (.leaf edge00358) (.leaf edge00359)))) (.node (.node (.node (.leaf edge00360) (.leaf edge00361)) (.node (.leaf edge00362) (.leaf edge00363))) (.node (.node (.leaf edge00364) (.leaf edge00365)) (.node (.leaf edge00366) (.leaf edge00367))))) (.leaf 0)))) (.leaf 0))) (.leaf 0)) (.leaf 0)

def start22 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf start00044) (.leaf start00045)) (.leaf 0)))) (.leaf 0))) (.leaf 0)) (.leaf 0)

def cstart22 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf cstart00044) (.leaf cstart00045)) (.leaf 0)))) (.leaf 0))) (.leaf 0)) (.leaf 0)

def out22 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out04669)) (.node (.leaf 0) (.leaf out04671))))))) (.node (.node (.node (.node (.node (.node (.leaf out04672) (.leaf out04673)) (.node (.leaf out04674) (.leaf out04675))) (.node (.node (.leaf out04676) (.leaf 0)) (.node (.leaf out04678) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out04685)) (.leaf 0)))) (.node (.node (.leaf 0) (.node (.node (.leaf out04692) (.leaf 0)) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out04699))) (.leaf 0)))) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf out04728) (.leaf out04729)) (.node (.leaf out04730) (.leaf 0))) (.leaf 0)))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf out04738) (.leaf out04739))) (.leaf 0)) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out04747))) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out04759)))) (.node (.node (.node (.leaf out04760) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.node (.node (.node (.node (.node (.leaf out04768) (.leaf 0)) (.node (.leaf out04770) (.leaf 0))) (.node (.node (.leaf out04772) (.leaf 0)) (.node (.leaf out04774) (.leaf out04775)))) (.node (.node (.node (.leaf out04776) (.leaf out04777)) (.node (.leaf out04778) (.leaf out04779))) (.node (.node (.leaf out04780) (.leaf 0)) (.node (.leaf out04782) (.leaf out04783))))) (.node (.node (.node (.node (.leaf out04784) (.leaf out04785)) (.node (.leaf out04786) (.leaf out04787))) (.node (.node (.leaf out04788) (.leaf out04789)) (.node (.leaf out04790) (.leaf out04791)))) (.node (.node (.node (.leaf 0) (.leaf out04793)) (.node (.leaf out04794) (.leaf out04795))) (.node (.node (.leaf out04796) (.leaf out04797)) (.node (.leaf out04798) (.leaf 0))))))) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out04803))) (.node (.node (.leaf 0) (.leaf out04805)) (.node (.leaf out04806) (.leaf out04807)))) (.node (.node (.node (.leaf out04808) (.leaf 0)) (.leaf 0)) (.node (.node (.leaf 0) (.leaf out04813)) (.node (.leaf out04814) (.leaf out04815))))) (.node (.node (.node (.node (.leaf out04816) (.leaf out04817)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf out04822) (.leaf 0)))) (.node (.node (.node (.leaf out04824) (.leaf out04825)) (.node (.leaf out04826) (.leaf 0))) (.node (.leaf 0) (.node (.leaf out04830) (.leaf 0)))))) (.leaf 0)))) (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.leaf out04881)) (.node (.leaf out04882) (.leaf out04883))) (.node (.node (.leaf out04884) (.leaf out04885)) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf out04890) (.leaf out04891))) (.node (.node (.leaf out04892) (.leaf out04893)) (.node (.leaf out04894) (.leaf out04895)))))) (.node (.node (.node (.leaf 0) (.node (.node (.leaf out04900) (.leaf out04901)) (.node (.leaf out04902) (.leaf out04903)))) (.node (.node (.node (.leaf out04904) (.leaf out04905)) (.leaf 0)) (.node (.node (.leaf 0) (.leaf out04909)) (.node (.leaf 0) (.leaf out04911))))) (.node (.node (.node (.node (.leaf out04912) (.leaf out04913)) (.node (.leaf out04914) (.leaf 0))) (.node (.leaf 0) (.node (.leaf out04918) (.leaf 0)))) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf out04968) (.leaf 0)) (.node (.leaf out04970) (.leaf out04971))) (.node (.node (.leaf out04972) (.leaf out04973)) (.node (.leaf out04974) (.leaf 0))))) (.node (.node (.node (.leaf 0) (.node (.leaf out04978) (.leaf out04979))) (.node (.node (.leaf out04980) (.leaf out04981)) (.node (.leaf out04982) (.leaf 0)))) (.node (.node (.leaf 0) (.node (.leaf out04986) (.leaf 0))) (.leaf 0)))))) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf out05036) (.leaf out05037)) (.node (.leaf out05038) (.leaf out05039))))) (.node (.node (.node (.node (.leaf out05040) (.leaf 0)) (.node (.leaf 0) (.leaf out05043))) (.node (.node (.leaf out05044) (.leaf 0)) (.leaf 0))) (.leaf 0)))) (.leaf 0))))) (.leaf 0)) (.leaf 0))) (.leaf 0)

def copy22 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf copy00409)) (.node (.leaf copy00410) (.leaf copy00411))) (.node (.node (.leaf copy00412) (.leaf copy00413)) (.node (.leaf copy00414) (.leaf copy00415)))))) (.node (.node (.node (.node (.node (.leaf copy00416) (.leaf copy00417)) (.node (.leaf copy00418) (.leaf copy00419))) (.node (.node (.leaf copy00420) (.leaf copy00421)) (.node (.leaf copy00422) (.leaf copy00423)))) (.node (.node (.node (.leaf copy00424) (.leaf copy00425)) (.node (.leaf copy00426) (.leaf copy00427))) (.node (.node (.leaf copy00428) (.leaf copy00429)) (.node (.leaf copy00430) (.leaf copy00431))))) (.leaf 0))) (.leaf 0)))) (.leaf 0)) (.leaf 0)

def file22 : Decode.Files where
  edge := fileOf 392348 256 11 edge22
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start22
  out := fileOf 1043642 64 14 out22
  cstart := fileOf 392349 2048 8 cstart22
  copy := fileOf 74685 64 11 copy22
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part22 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367]
  | 2 => [44,45]
  | 3 => [4669,4671,4672,4673,4674,4675,4676,4678,4685,4692,4699,4728,4729,4730,4738,4739,4747,4759,4760,4768,4770,4772,4774,4775,4776,4777,4778,4779,4780,4782,4783,4784,4785,4786,4787,4788,4789,4790,4791,4793,4794,4795,4796,4797,4798,4803,4805,4806,4807,4808,4813,4814,4815,4816,4817,4822,4824,4825,4826,4830,4881,4882,4883,4884,4885,4890,4891,4892,4893,4894,4895,4900,4901,4902,4903,4904,4905,4909,4911,4912,4913,4914,4918,4968,4970,4971,4972,4973,4974,4978,4979,4980,4981,4982,4986,5036,5037,5038,5039,5040,5043,5044]
  | 4 => [44,45]
  | 5 => [409,410,411,412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431]
  | _ => []

def edge23 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00368) (.leaf edge00369)) (.node (.leaf edge00370) (.leaf edge00371))) (.node (.node (.leaf edge00372) (.leaf edge00373)) (.node (.leaf edge00374) (.leaf edge00375)))) (.node (.node (.node (.leaf edge00376) (.leaf edge00377)) (.node (.leaf edge00378) (.leaf edge00379))) (.node (.node (.leaf edge00380) (.leaf edge00381)) (.node (.leaf edge00382) (.leaf edge00383)))))))) (.leaf 0))) (.leaf 0)) (.leaf 0)

def start23 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf start00046) (.leaf start00047))))) (.leaf 0))) (.leaf 0)) (.leaf 0)

def cstart23 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf cstart00046) (.leaf cstart00047))))) (.leaf 0))) (.leaf 0)) (.leaf 0)

def out23 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out05101)) (.leaf 0)))) (.leaf 0))))))) (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out05187))) (.node (.node (.leaf out05188) (.leaf out05189)) (.node (.leaf out05190) (.leaf out05191)))) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out05195))) (.leaf 0))) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out05245)) (.node (.leaf 0) (.leaf out05247)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf out05249)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0))) (.leaf 0)

def copy23 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf copy00431))))) (.node (.node (.node (.node (.leaf copy00432) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)))) (.leaf 0)) (.leaf 0)

def file23 : Decode.Files where
  edge := fileOf 392348 256 11 edge23
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start23
  out := fileOf 1043642 64 14 out23
  cstart := fileOf 392349 2048 8 cstart23
  copy := fileOf 74685 64 11 copy23
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part23 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383]
  | 2 => [46,47]
  | 3 => [5101,5187,5188,5189,5190,5191,5195,5245,5247,5249]
  | 4 => [46,47]
  | 5 => [431,432]
  | _ => []

def edge24 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.node (.leaf edge00384) (.leaf edge00385)) (.node (.leaf edge00386) (.leaf edge00387))) (.node (.node (.leaf edge00388) (.leaf edge00389)) (.node (.leaf edge00390) (.leaf edge00391)))) (.node (.node (.node (.leaf edge00392) (.leaf edge00393)) (.node (.leaf edge00394) (.leaf edge00395))) (.node (.node (.leaf edge00396) (.leaf edge00397)) (.node (.leaf edge00398) (.leaf edge00399))))) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0)

def start24 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf start00048) (.leaf start00049)) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0)

def cstart24 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf cstart00048) (.leaf cstart00049)) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0)

def out24 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf out05252) (.leaf out05253)) (.node (.leaf out05254) (.leaf out05255)))) (.node (.leaf 0) (.node (.node (.leaf out05260) (.leaf out05261)) (.node (.leaf out05262) (.leaf out05263))))) (.node (.node (.node (.node (.leaf out05264) (.leaf out05265)) (.leaf 0)) (.node (.node (.leaf 0) (.leaf out05269)) (.node (.leaf out05270) (.leaf out05271)))) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out05278) (.leaf out05279)))))) (.node (.node (.node (.node (.node (.leaf out05280) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out05287)))) (.node (.node (.node (.leaf out05288) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.node (.node (.node (.node (.leaf out05296) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out05309)) (.node (.leaf out05310) (.leaf 0))))))) (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out05317)) (.node (.leaf out05318) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out05325)) (.node (.leaf out05326) (.leaf 0))))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out05335)))) (.leaf 0))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out05347))) (.node (.node (.leaf out05348) (.leaf out05349)) (.leaf 0))) (.node (.leaf 0) (.node (.node (.leaf out05356) (.leaf out05357)) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf out05370) (.leaf out05371))) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out05383)))) (.leaf 0)) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf out05402) (.leaf out05403))) (.node (.node (.leaf out05404) (.leaf 0)) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf out05410) (.leaf out05411))) (.node (.node (.leaf out05412) (.leaf 0)) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out05419))) (.node (.node (.leaf out05420) (.leaf 0)) (.node (.leaf out05422) (.leaf out05423))))) (.node (.node (.node (.node (.leaf 0) (.leaf out05425)) (.node (.leaf 0) (.leaf out05427))) (.node (.node (.leaf out05428) (.leaf 0)) (.leaf 0))) (.leaf 0)))) (.leaf 0)) (.leaf 0))) (.leaf 0))) (.leaf 0))) (.leaf 0)

def copy24 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf copy00432) (.leaf copy00433)) (.node (.leaf copy00434) (.leaf copy00435))) (.node (.node (.leaf copy00436) (.leaf copy00437)) (.node (.leaf copy00438) (.leaf copy00439)))) (.node (.node (.node (.leaf copy00440) (.leaf copy00441)) (.node (.leaf copy00442) (.leaf 0))) (.leaf 0))))) (.leaf 0)))) (.leaf 0)) (.leaf 0)

def file24 : Decode.Files where
  edge := fileOf 392348 256 11 edge24
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start24
  out := fileOf 1043642 64 14 out24
  cstart := fileOf 392349 2048 8 cstart24
  copy := fileOf 74685 64 11 copy24
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part24 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399]
  | 2 => [48,49]
  | 3 => [5252,5253,5254,5255,5260,5261,5262,5263,5264,5265,5269,5270,5271,5278,5279,5280,5287,5288,5296,5309,5310,5317,5318,5325,5326,5335,5347,5348,5349,5356,5357,5370,5371,5383,5402,5403,5404,5410,5411,5412,5419,5420,5422,5423,5425,5427,5428]
  | 4 => [48,49]
  | 5 => [432,433,434,435,436,437,438,439,440,441,442]
  | _ => []

end
end SharedRead.Family
