import Growth1324.Upper.Data.Copies.Windows.Part017
import Growth1324.Upper.Data.Copies.Windows.Part018
import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Check.Rows.Decode.RowDecoder

/-! The record files of the copy windows 73 to 76. A chunk that a window does not read is blank there, and
`partNN` lists the chunks with real records. -/
namespace SharedRead.Family
open PayTab (Tab)
open PacketJoin (fileOf mapsFile)
open WindowRaw
noncomputable section

def edge73 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge01168) (.leaf edge01169)) (.node (.leaf edge01170) (.leaf edge01171))) (.node (.node (.leaf edge01172) (.leaf edge01173)) (.node (.leaf edge01174) (.leaf edge01175)))) (.node (.node (.node (.leaf edge01176) (.leaf edge01177)) (.node (.leaf edge01178) (.leaf edge01179))) (.node (.node (.leaf edge01180) (.leaf edge01181)) (.node (.leaf edge01182) (.leaf edge01183)))))) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))

def start73 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf start00146) (.leaf start00147))) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))

def cstart73 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf cstart00146) (.leaf cstart00147))) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))

def out73 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf out13914) (.leaf 0))) (.node (.node (.leaf out13916) (.leaf 0)) (.node (.leaf out13918) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf out13921)) (.node (.leaf 0) (.leaf out13923))) (.node (.node (.leaf out13924) (.leaf out13925)) (.node (.leaf 0) (.leaf out13927)))) (.node (.node (.node (.leaf 0) (.leaf out13929)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf out13934) (.leaf out13935))))) (.node (.node (.node (.node (.leaf out13936) (.leaf 0)) (.node (.leaf out13938) (.leaf out13939))) (.node (.node (.leaf 0) (.leaf out13941)) (.node (.leaf 0) (.leaf out13943)))) (.node (.node (.node (.leaf 0) (.leaf out13945)) (.node (.leaf 0) (.leaf out13947))) (.node (.node (.leaf 0) (.leaf out13949)) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf out13952) (.leaf 0)) (.node (.leaf out13954) (.leaf 0))) (.node (.node (.leaf out13956) (.leaf out13957)) (.node (.leaf out13958) (.leaf 0)))) (.node (.node (.node (.leaf out13960) (.leaf 0)) (.node (.leaf out13962) (.leaf out13963))) (.node (.node (.leaf out13964) (.leaf 0)) (.node (.leaf 0) (.leaf out13967))))) (.node (.node (.node (.node (.leaf 0) (.leaf out13969)) (.leaf 0)) (.node (.node (.leaf 0) (.leaf out13973)) (.node (.leaf out13974) (.leaf out13975)))) (.node (.node (.node (.leaf out13976) (.leaf out13977)) (.node (.leaf out13978) (.leaf out13979))) (.node (.leaf 0) (.node (.leaf out13982) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf out13984) (.leaf out13985)) (.node (.leaf out13986) (.leaf 0))) (.node (.node (.leaf 0) (.leaf out13989)) (.node (.leaf out13990) (.leaf out13991)))) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out13995))) (.node (.node (.leaf 0) (.leaf out13997)) (.node (.leaf 0) (.leaf out13999))))) (.node (.node (.node (.leaf 0) (.node (.leaf out14002) (.leaf out14003))) (.node (.node (.leaf out14004) (.leaf 0)) (.leaf 0))) (.node (.leaf 0) (.node (.node (.leaf out14012) (.leaf out14013)) (.node (.leaf out14014) (.leaf out14015))))))) (.node (.node (.node (.node (.node (.node (.leaf out14016) (.leaf 0)) (.node (.leaf out14018) (.leaf out14019))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)))) (.leaf 0)))

def copy73 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf copy00968) (.leaf copy00969)) (.node (.leaf copy00970) (.leaf copy00971))) (.node (.node (.leaf copy00972) (.leaf copy00973)) (.node (.leaf copy00974) (.leaf copy00975))))) (.node (.node (.node (.node (.leaf copy00976) (.leaf copy00977)) (.node (.leaf copy00978) (.leaf copy00979))) (.node (.node (.leaf copy00980) (.leaf copy00981)) (.node (.leaf copy00982) (.leaf 0)))) (.leaf 0))) (.leaf 0)))))) (.leaf 0)

def file73 : Decode.Files where
  edge := fileOf 392348 256 11 edge73
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start73
  out := fileOf 1043642 64 14 out73
  cstart := fileOf 392349 2048 8 cstart73
  copy := fileOf 74685 64 11 copy73
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part73 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1168,1169,1170,1171,1172,1173,1174,1175,1176,1177,1178,1179,1180,1181,1182,1183]
  | 2 => [146,147]
  | 3 => [13914,13916,13918,13921,13923,13924,13925,13927,13929,13934,13935,13936,13938,13939,13941,13943,13945,13947,13949,13952,13954,13956,13957,13958,13960,13962,13963,13964,13967,13969,13973,13974,13975,13976,13977,13978,13979,13982,13984,13985,13986,13989,13990,13991,13995,13997,13999,14002,14003,14004,14012,14013,14014,14015,14016,14018,14019]
  | 4 => [146,147]
  | 5 => [968,969,970,971,972,973,974,975,976,977,978,979,980,981,982]
  | _ => []

def edge74 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf edge01184) (.leaf edge01185)) (.node (.leaf edge01186) (.leaf edge01187))) (.node (.node (.leaf edge01188) (.leaf edge01189)) (.node (.leaf edge01190) (.leaf edge01191)))) (.node (.node (.node (.leaf edge01192) (.leaf edge01193)) (.node (.leaf edge01194) (.leaf edge01195))) (.node (.node (.leaf edge01196) (.leaf edge01197)) (.node (.leaf edge01198) (.leaf edge01199))))) (.leaf 0))) (.leaf 0))) (.leaf 0)) (.leaf 0))

def start74 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf start00148) (.leaf start00149)) (.leaf 0))) (.leaf 0))) (.leaf 0)) (.leaf 0))

def cstart74 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf cstart00148) (.leaf cstart00149)) (.leaf 0))) (.leaf 0))) (.leaf 0)) (.leaf 0))

def out74 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf out14020) (.leaf out14021)) (.node (.leaf out14022) (.leaf out14023)))) (.node (.node (.node (.leaf out14024) (.leaf out14025)) (.node (.leaf out14026) (.leaf out14027))) (.node (.node (.leaf out14028) (.leaf out14029)) (.node (.leaf out14030) (.leaf 0))))) (.node (.node (.node (.leaf 0) (.node (.leaf out14034) (.leaf 0))) (.node (.node (.leaf out14036) (.leaf out14037)) (.node (.leaf out14038) (.leaf 0)))) (.node (.node (.node (.leaf out14040) (.leaf out14041)) (.node (.leaf out14042) (.leaf out14043))) (.node (.leaf 0) (.node (.leaf out14046) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf out14048) (.leaf 0)) (.node (.leaf out14050) (.leaf 0))) (.node (.node (.leaf out14052) (.leaf 0)) (.node (.leaf out14054) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf out14057)) (.node (.leaf 0) (.leaf out14059))) (.node (.node (.leaf out14060) (.leaf out14061)) (.node (.leaf out14062) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf out14065)) (.node (.leaf 0) (.leaf out14067))) (.node (.node (.leaf 0) (.leaf out14069)) (.leaf 0))) (.node (.node (.node (.leaf out14072) (.leaf 0)) (.node (.leaf out14074) (.leaf 0))) (.node (.leaf 0) (.node (.leaf out14078) (.leaf 0))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf out14080) (.leaf out14081)) (.node (.leaf out14082) (.leaf 0))) (.node (.node (.leaf out14084) (.leaf 0)) (.node (.leaf out14086) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf out14089)) (.node (.leaf 0) (.leaf out14091))) (.node (.node (.leaf 0) (.leaf out14093)) (.node (.leaf 0) (.leaf out14095))))) (.node (.node (.node (.node (.leaf 0) (.leaf out14097)) (.node (.leaf out14098) (.leaf out14099))) (.node (.node (.leaf out14100) (.leaf out14101)) (.leaf 0))) (.node (.node (.node (.leaf out14104) (.leaf 0)) (.node (.leaf out14106) (.leaf 0))) (.node (.leaf 0) (.node (.leaf 0) (.leaf out14111)))))) (.node (.node (.node (.node (.node (.leaf out14112) (.leaf out14113)) (.node (.leaf out14114) (.leaf out14115))) (.node (.node (.leaf out14116) (.leaf out14117)) (.node (.leaf 0) (.leaf out14119)))) (.node (.node (.node (.leaf 0) (.leaf out14121)) (.node (.leaf out14122) (.leaf out14123))) (.node (.leaf 0) (.node (.leaf out14126) (.leaf 0))))) (.node (.node (.node (.node (.leaf out14128) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0))))) (.leaf 0)))

def copy74 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf copy00982) (.leaf copy00983)))) (.node (.node (.node (.leaf copy00984) (.leaf copy00985)) (.node (.leaf copy00986) (.leaf copy00987))) (.node (.node (.leaf copy00988) (.leaf copy00989)) (.node (.leaf copy00990) (.leaf copy00991)))))) (.node (.node (.node (.node (.node (.leaf copy00992) (.leaf copy00993)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))))))) (.leaf 0)

def file74 : Decode.Files where
  edge := fileOf 392348 256 11 edge74
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start74
  out := fileOf 1043642 64 14 out74
  cstart := fileOf 392349 2048 8 cstart74
  copy := fileOf 74685 64 11 copy74
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part74 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1184,1185,1186,1187,1188,1189,1190,1191,1192,1193,1194,1195,1196,1197,1198,1199]
  | 2 => [148,149]
  | 3 => [14020,14021,14022,14023,14024,14025,14026,14027,14028,14029,14030,14034,14036,14037,14038,14040,14041,14042,14043,14046,14048,14050,14052,14054,14057,14059,14060,14061,14062,14065,14067,14069,14072,14074,14078,14080,14081,14082,14084,14086,14089,14091,14093,14095,14097,14098,14099,14100,14101,14104,14106,14111,14112,14113,14114,14115,14116,14117,14119,14121,14122,14123,14126,14128]
  | 4 => [148,149]
  | 5 => [982,983,984,985,986,987,988,989,990,991,992,993]
  | _ => []

def edge75 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge01200) (.leaf edge01201)) (.node (.leaf edge01202) (.leaf edge01203))) (.node (.node (.leaf edge01204) (.leaf edge01205)) (.node (.leaf edge01206) (.leaf edge01207)))) (.node (.node (.node (.leaf edge01208) (.leaf edge01209)) (.node (.leaf edge01210) (.leaf edge01211))) (.node (.node (.leaf edge01212) (.leaf edge01213)) (.node (.leaf edge01214) (.leaf edge01215))))))) (.leaf 0))) (.leaf 0)) (.leaf 0))

def start75 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf start00150) (.leaf start00151)))) (.leaf 0))) (.leaf 0)) (.leaf 0))

def cstart75 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf cstart00150) (.leaf cstart00151)))) (.leaf 0))) (.leaf 0)) (.leaf 0))

def out75 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf out14132) (.leaf 0)) (.node (.leaf out14134) (.leaf 0)))) (.node (.node (.node (.leaf out14136) (.leaf 0)) (.node (.leaf 0) (.leaf out14139))) (.node (.node (.leaf 0) (.leaf out14141)) (.leaf 0)))))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out14150) (.leaf 0)))) (.node (.node (.node (.leaf out14152) (.leaf 0)) (.node (.leaf out14154) (.leaf 0))) (.node (.node (.leaf out14156) (.leaf out14157)) (.node (.leaf out14158) (.leaf 0))))) (.node (.node (.node (.node (.leaf out14160) (.leaf out14161)) (.node (.leaf out14162) (.leaf 0))) (.node (.node (.leaf out14164) (.leaf 0)) (.node (.leaf out14166) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf out14169)) (.node (.leaf 0) (.leaf out14171))) (.node (.node (.leaf out14172) (.leaf out14173)) (.node (.leaf 0) (.leaf out14175)))))) (.node (.node (.node (.node (.node (.leaf out14176) (.leaf out14177)) (.node (.leaf out14178) (.leaf 0))) (.node (.leaf 0) (.node (.leaf out14182) (.leaf 0)))) (.node (.node (.node (.leaf out14184) (.leaf 0)) (.node (.leaf out14186) (.leaf out14187))) (.node (.node (.leaf out14188) (.leaf 0)) (.node (.leaf 0) (.leaf out14191))))) (.node (.node (.node (.node (.leaf 0) (.leaf out14193)) (.node (.leaf out14194) (.leaf out14195))) (.node (.node (.leaf 0) (.leaf out14197)) (.node (.leaf 0) (.leaf out14199)))) (.node (.leaf 0) (.node (.node (.leaf out14204) (.leaf out14205)) (.node (.leaf out14206) (.leaf out14207)))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf out14210) (.leaf out14211))) (.node (.node (.leaf out14212) (.leaf 0)) (.leaf 0))) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out14221)) (.node (.leaf 0) (.leaf out14223))))) (.leaf 0)) (.leaf 0)) (.leaf 0)))))) (.leaf 0)))

def copy75 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.leaf copy00993)) (.node (.leaf copy00994) (.leaf copy00995))) (.node (.node (.leaf copy00996) (.leaf copy00997)) (.node (.leaf copy00998) (.leaf copy00999)))) (.node (.node (.node (.leaf copy01000) (.leaf copy01001)) (.node (.leaf copy01002) (.leaf copy01003))) (.leaf 0))) (.leaf 0))))))) (.leaf 0)

def file75 : Decode.Files where
  edge := fileOf 392348 256 11 edge75
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start75
  out := fileOf 1043642 64 14 out75
  cstart := fileOf 392349 2048 8 cstart75
  copy := fileOf 74685 64 11 copy75
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part75 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1200,1201,1202,1203,1204,1205,1206,1207,1208,1209,1210,1211,1212,1213,1214,1215]
  | 2 => [150,151]
  | 3 => [14132,14134,14136,14139,14141,14150,14152,14154,14156,14157,14158,14160,14161,14162,14164,14166,14169,14171,14172,14173,14175,14176,14177,14178,14182,14184,14186,14187,14188,14191,14193,14194,14195,14197,14199,14204,14205,14206,14207,14210,14211,14212,14221,14223]
  | 4 => [150,151]
  | 5 => [993,994,995,996,997,998,999,1000,1001,1002,1003]
  | _ => []

def edge76 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.leaf edge01216) (.leaf edge01217)) (.node (.leaf edge01218) (.leaf edge01219))) (.node (.node (.leaf edge01220) (.leaf edge01221)) (.node (.leaf edge01222) (.leaf edge01223)))) (.node (.node (.node (.leaf edge01224) (.leaf edge01225)) (.node (.leaf edge01226) (.leaf edge01227))) (.node (.node (.leaf edge01228) (.leaf edge01229)) (.node (.leaf edge01230) (.leaf edge01231))))) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0))

def start76 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf start00152) (.leaf start00153)) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0))

def cstart76 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf cstart00152) (.leaf cstart00153)) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0))

def out76 : Tab ℕ :=
  .node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.leaf out14225)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf out14230) (.leaf out14231)))) (.node (.node (.node (.leaf out14232) (.leaf 0)) (.leaf 0)) (.node (.node (.leaf out14236) (.leaf 0)) (.node (.leaf out14238) (.leaf 0)))))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out14243))) (.node (.node (.leaf out14244) (.leaf out14245)) (.leaf 0))) (.node (.node (.node (.leaf 0) (.leaf out14249)) (.node (.leaf 0) (.leaf out14251))) (.leaf 0))) (.leaf 0))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf out14273)) (.node (.leaf out14274) (.leaf out14275))) (.node (.node (.leaf out14276) (.leaf out14277)) (.node (.leaf out14278) (.leaf out14279)))) (.node (.node (.node (.leaf out14280) (.leaf out14281)) (.node (.leaf out14282) (.leaf out14283))) (.node (.node (.leaf out14284) (.leaf out14285)) (.node (.leaf out14286) (.leaf out14287))))) (.node (.node (.node (.node (.leaf out14288) (.leaf out14289)) (.node (.leaf 0) (.leaf out14291))) (.node (.node (.leaf out14292) (.leaf out14293)) (.node (.leaf out14294) (.leaf out14295)))) (.node (.node (.node (.leaf out14296) (.leaf out14297)) (.node (.leaf out14298) (.leaf 0))) (.node (.node (.leaf out14300) (.leaf out14301)) (.node (.leaf 0) (.leaf out14303)))))) (.node (.node (.node (.node (.node (.leaf out14304) (.leaf out14305)) (.node (.leaf out14306) (.leaf out14307))) (.node (.node (.leaf out14308) (.leaf 0)) (.node (.leaf out14310) (.leaf out14311)))) (.node (.node (.node (.leaf out14312) (.leaf out14313)) (.node (.leaf out14314) (.leaf out14315))) (.node (.node (.leaf out14316) (.leaf out14317)) (.node (.leaf out14318) (.leaf out14319))))) (.node (.node (.node (.node (.leaf out14320) (.leaf 0)) (.node (.leaf out14322) (.leaf out14323))) (.node (.node (.leaf out14324) (.leaf 0)) (.node (.leaf out14326) (.leaf out14327)))) (.leaf 0))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf out14336) (.leaf out14337)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out14343)))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))))

def copy76 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf copy01003))) (.node (.node (.leaf copy01004) (.leaf copy01005)) (.node (.leaf copy01006) (.leaf copy01007))))) (.node (.node (.node (.node (.leaf copy01008) (.leaf copy01009)) (.node (.leaf copy01010) (.leaf copy01011))) (.node (.node (.leaf copy01012) (.leaf copy01013)) (.node (.leaf copy01014) (.leaf copy01015)))) (.leaf 0)))))))) (.leaf 0)

def file76 : Decode.Files where
  edge := fileOf 392348 256 11 edge76
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start76
  out := fileOf 1043642 64 14 out76
  cstart := fileOf 392349 2048 8 cstart76
  copy := fileOf 74685 64 11 copy76
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part76 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1216,1217,1218,1219,1220,1221,1222,1223,1224,1225,1226,1227,1228,1229,1230,1231]
  | 2 => [152,153]
  | 3 => [14225,14230,14231,14232,14236,14238,14243,14244,14245,14249,14251,14273,14274,14275,14276,14277,14278,14279,14280,14281,14282,14283,14284,14285,14286,14287,14288,14289,14291,14292,14293,14294,14295,14296,14297,14298,14300,14301,14303,14304,14305,14306,14307,14308,14310,14311,14312,14313,14314,14315,14316,14317,14318,14319,14320,14322,14323,14324,14326,14327,14336,14337,14343]
  | 4 => [152,153]
  | 5 => [1003,1004,1005,1006,1007,1008,1009,1010,1011,1012,1013,1014,1015]
  | _ => []

end
end SharedRead.Family
