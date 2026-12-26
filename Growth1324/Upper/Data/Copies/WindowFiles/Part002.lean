import Growth1324.Upper.Data.Copies.Windows.Part001
import Growth1324.Upper.Data.Copies.Windows.Part002
import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Check.Rows.Decode.RowDecoder

/-! The record files of the copy windows 4 to 9. A chunk that a window does not read is blank there, and
`partNN` lists the chunks with real records. -/
namespace SharedRead.Family
open PayTab (Tab)
open PacketJoin (fileOf mapsFile)
open WindowRaw
noncomputable section

def edge04 : Tab ℕ :=
  .node (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.leaf edge00064) (.leaf edge00065)) (.node (.leaf edge00066) (.leaf edge00067))) (.node (.node (.leaf edge00068) (.leaf edge00069)) (.node (.leaf edge00070) (.leaf edge00071)))) (.node (.node (.node (.leaf edge00072) (.leaf edge00073)) (.node (.leaf edge00074) (.leaf edge00075))) (.node (.node (.leaf edge00076) (.leaf edge00077)) (.node (.leaf edge00078) (.leaf edge00079))))) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)

def start04 : Tab ℕ :=
  .node (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf start00008) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)

def cstart04 : Tab ℕ :=
  .node (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf cstart00008) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)

def out04 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf out02048) (.leaf out02049)) (.node (.leaf out02050) (.leaf 0))) (.node (.node (.leaf out02052) (.leaf out02053)) (.node (.leaf out02054) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf out02057)) (.leaf 0)) (.node (.node (.leaf out02060) (.leaf out02061)) (.node (.leaf out02062) (.leaf out02063))))) (.node (.node (.node (.node (.leaf out02064) (.leaf 0)) (.node (.leaf out02066) (.leaf out02067))) (.node (.node (.leaf out02068) (.leaf out02069)) (.node (.leaf out02070) (.leaf out02071)))) (.node (.node (.leaf 0) (.node (.leaf out02074) (.leaf out02075))) (.node (.node (.leaf out02076) (.leaf out02077)) (.node (.leaf 0) (.leaf out02079)))))) (.node (.node (.node (.node (.node (.leaf out02080) (.leaf 0)) (.node (.leaf 0) (.leaf out02083))) (.node (.node (.leaf out02084) (.leaf out02085)) (.node (.leaf out02086) (.leaf out02087)))) (.node (.node (.node (.leaf out02088) (.leaf out02089)) (.node (.leaf out02090) (.leaf out02091))) (.node (.node (.leaf out02092) (.leaf 0)) (.node (.leaf out02094) (.leaf out02095))))) (.node (.node (.node (.node (.leaf out02096) (.leaf 0)) (.node (.leaf out02098) (.leaf out02099))) (.node (.leaf 0) (.node (.leaf out02102) (.leaf out02103)))) (.node (.node (.node (.leaf out02104) (.leaf out02105)) (.node (.leaf out02106) (.leaf out02107))) (.node (.node (.leaf out02108) (.leaf 0)) (.node (.leaf out02110) (.leaf out02111))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf out02113)) (.node (.leaf out02114) (.leaf 0))) (.node (.node (.leaf out02116) (.leaf 0)) (.node (.leaf out02118) (.leaf out02119)))) (.node (.node (.node (.leaf 0) (.leaf out02121)) (.node (.leaf out02122) (.leaf 0))) (.node (.node (.leaf out02124) (.leaf out02125)) (.node (.leaf 0) (.leaf out02127))))) (.node (.node (.node (.node (.leaf out02128) (.leaf 0)) (.node (.leaf out02130) (.leaf out02131))) (.node (.node (.leaf out02132) (.leaf out02133)) (.node (.leaf out02134) (.leaf 0)))) (.node (.node (.node (.leaf out02136) (.leaf out02137)) (.node (.leaf out02138) (.leaf out02139))) (.node (.node (.leaf out02140) (.leaf out02141)) (.leaf 0))))) (.node (.node (.node (.node (.node (.leaf out02144) (.leaf out02145)) (.node (.leaf out02146) (.leaf out02147))) (.node (.node (.leaf 0) (.leaf out02149)) (.node (.leaf out02150) (.leaf 0)))) (.node (.node (.node (.leaf out02152) (.leaf out02153)) (.node (.leaf 0) (.leaf out02155))) (.node (.node (.leaf out02156) (.leaf out02157)) (.node (.leaf out02158) (.leaf out02159))))) (.node (.node (.node (.node (.leaf out02160) (.leaf out02161)) (.node (.leaf 0) (.leaf out02163))) (.node (.node (.leaf out02164) (.leaf 0)) (.node (.leaf out02166) (.leaf out02167)))) (.node (.node (.node (.leaf out02168) (.leaf out02169)) (.node (.leaf out02170) (.leaf out02171))) (.node (.node (.leaf out02172) (.leaf out02173)) (.node (.leaf out02174) (.leaf out02175)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf out02176) (.leaf out02177)) (.node (.leaf out02178) (.leaf out02179))) (.node (.node (.leaf out02180) (.leaf out02181)) (.node (.leaf out02182) (.leaf out02183)))) (.node (.node (.node (.leaf out02184) (.leaf out02185)) (.node (.leaf out02186) (.leaf out02187))) (.node (.node (.leaf out02188) (.leaf out02189)) (.node (.leaf 0) (.leaf out02191))))) (.node (.node (.node (.node (.leaf out02192) (.leaf out02193)) (.node (.leaf out02194) (.leaf out02195))) (.node (.node (.leaf out02196) (.leaf out02197)) (.node (.leaf out02198) (.leaf out02199)))) (.node (.node (.node (.leaf out02200) (.leaf out02201)) (.node (.leaf out02202) (.leaf out02203))) (.node (.node (.leaf out02204) (.leaf out02205)) (.node (.leaf out02206) (.leaf out02207)))))) (.node (.node (.node (.node (.node (.leaf out02208) (.leaf out02209)) (.node (.leaf out02210) (.leaf out02211))) (.node (.node (.leaf out02212) (.leaf out02213)) (.node (.leaf out02214) (.leaf out02215)))) (.node (.node (.node (.leaf out02216) (.leaf out02217)) (.node (.leaf out02218) (.leaf out02219))) (.node (.node (.leaf out02220) (.leaf out02221)) (.node (.leaf out02222) (.leaf out02223))))) (.node (.node (.node (.node (.leaf out02224) (.leaf out02225)) (.node (.leaf out02226) (.leaf out02227))) (.node (.node (.leaf out02228) (.leaf 0)) (.leaf 0))) (.leaf 0)))) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)

def copy04 : Tab ℕ :=
  .node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf copy00218) (.leaf copy00219))) (.node (.node (.leaf copy00220) (.leaf copy00221)) (.node (.leaf copy00222) (.leaf copy00223)))))) (.node (.node (.node (.node (.node (.leaf copy00224) (.leaf copy00225)) (.node (.leaf copy00226) (.leaf copy00227))) (.node (.node (.leaf copy00228) (.leaf copy00229)) (.node (.leaf copy00230) (.leaf copy00231)))) (.node (.node (.node (.leaf copy00232) (.leaf copy00233)) (.node (.leaf copy00234) (.leaf copy00235))) (.node (.node (.leaf copy00236) (.leaf copy00237)) (.node (.leaf copy00238) (.leaf copy00239))))) (.node (.node (.node (.node (.leaf copy00240) (.leaf copy00241)) (.node (.leaf copy00242) (.leaf copy00243))) (.node (.node (.leaf copy00244) (.leaf copy00245)) (.node (.leaf copy00246) (.leaf copy00247)))) (.node (.node (.node (.leaf copy00248) (.leaf copy00249)) (.leaf 0)) (.leaf 0))))))) (.leaf 0)) (.leaf 0)) (.leaf 0)

def file04 : Decode.Files where
  edge := fileOf 392348 256 11 edge04
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start04
  out := fileOf 1043642 64 14 out04
  cstart := fileOf 392349 2048 8 cstart04
  copy := fileOf 74685 64 11 copy04
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part04 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79]
  | 2 => [8]
  | 3 => [2048,2049,2050,2052,2053,2054,2057,2060,2061,2062,2063,2064,2066,2067,2068,2069,2070,2071,2074,2075,2076,2077,2079,2080,2083,2084,2085,2086,2087,2088,2089,2090,2091,2092,2094,2095,2096,2098,2099,2102,2103,2104,2105,2106,2107,2108,2110,2111,2113,2114,2116,2118,2119,2121,2122,2124,2125,2127,2128,2130,2131,2132,2133,2134,2136,2137,2138,2139,2140,2141,2144,2145,2146,2147,2149,2150,2152,2153,2155,2156,2157,2158,2159,2160,2161,2163,2164,2166,2167,2168,2169,2170,2171,2172,2173,2174,2175,2176,2177,2178,2179,2180,2181,2182,2183,2184,2185,2186,2187,2188,2189,2191,2192,2193,2194,2195,2196,2197,2198,2199,2200,2201,2202,2203,2204,2205,2206,2207,2208,2209,2210,2211,2212,2213,2214,2215,2216,2217,2218,2219,2220,2221,2222,2223,2224,2225,2226,2227,2228]
  | 4 => [8]
  | 5 => [218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249]
  | _ => []

def edge05 : Tab ℕ :=
  .node (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00080) (.leaf edge00081)) (.node (.leaf edge00082) (.leaf edge00083))) (.node (.node (.leaf edge00084) (.leaf edge00085)) (.node (.leaf edge00086) (.leaf edge00087)))) (.node (.node (.node (.leaf edge00088) (.leaf edge00089)) (.node (.leaf edge00090) (.leaf edge00091))) (.node (.node (.leaf edge00092) (.leaf edge00093)) (.node (.leaf edge00094) (.leaf edge00095)))))) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)

def file05 : Decode.Files where
  edge := fileOf 392348 256 11 edge05
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 (.leaf 0)
  out := fileOf 1043642 64 14 (.leaf 0)
  cstart := fileOf 392349 2048 8 (.leaf 0)
  copy := fileOf 74685 64 11 (.leaf 0)
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part05 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95]
  | _ => []

def edge06 : Tab ℕ :=
  .node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf edge00096) (.leaf edge00097)) (.node (.leaf edge00098) (.leaf edge00099))) (.node (.node (.leaf edge00100) (.leaf edge00101)) (.node (.leaf edge00102) (.leaf edge00103)))) (.node (.node (.node (.leaf edge00104) (.leaf edge00105)) (.node (.leaf edge00106) (.leaf edge00107))) (.node (.node (.leaf edge00108) (.leaf edge00109)) (.node (.leaf edge00110) (.leaf edge00111))))) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)

def file06 : Decode.Files where
  edge := fileOf 392348 256 11 edge06
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 (.leaf 0)
  out := fileOf 1043642 64 14 (.leaf 0)
  cstart := fileOf 392349 2048 8 (.leaf 0)
  copy := fileOf 74685 64 11 (.leaf 0)
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part06 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111]
  | _ => []

def edge07 : Tab ℕ :=
  .node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00112) (.leaf edge00113)) (.node (.leaf edge00114) (.leaf edge00115))) (.node (.node (.leaf edge00116) (.leaf edge00117)) (.node (.leaf edge00118) (.leaf edge00119)))) (.node (.node (.node (.leaf edge00120) (.leaf edge00121)) (.node (.leaf edge00122) (.leaf edge00123))) (.node (.node (.leaf edge00124) (.leaf edge00125)) (.node (.leaf edge00126) (.leaf edge00127)))))))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)

def file07 : Decode.Files where
  edge := fileOf 392348 256 11 edge07
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 (.leaf 0)
  out := fileOf 1043642 64 14 (.leaf 0)
  cstart := fileOf 392349 2048 8 (.leaf 0)
  copy := fileOf 74685 64 11 (.leaf 0)
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part07 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127]
  | _ => []

def edge08 : Tab ℕ :=
  .node (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.node (.leaf edge00128) (.leaf edge00129)) (.node (.leaf edge00130) (.leaf edge00131))) (.node (.node (.leaf edge00132) (.leaf edge00133)) (.node (.leaf edge00134) (.leaf edge00135)))) (.node (.node (.node (.leaf edge00136) (.leaf edge00137)) (.node (.leaf edge00138) (.leaf edge00139))) (.node (.node (.leaf edge00140) (.leaf edge00141)) (.node (.leaf edge00142) (.leaf edge00143))))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)

def file08 : Decode.Files where
  edge := fileOf 392348 256 11 edge08
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 (.leaf 0)
  out := fileOf 1043642 64 14 (.leaf 0)
  cstart := fileOf 392349 2048 8 (.leaf 0)
  copy := fileOf 74685 64 11 (.leaf 0)
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part08 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143]
  | _ => []

def edge09 : Tab ℕ :=
  .node (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00144) (.leaf edge00145)) (.node (.leaf edge00146) (.leaf edge00147))) (.node (.node (.leaf edge00148) (.leaf edge00149)) (.node (.leaf edge00150) (.leaf edge00151)))) (.node (.node (.node (.leaf edge00152) (.leaf edge00153)) (.node (.leaf edge00154) (.leaf edge00155))) (.node (.node (.leaf edge00156) (.leaf edge00157)) (.node (.leaf edge00158) (.leaf edge00159)))))) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)

def file09 : Decode.Files where
  edge := fileOf 392348 256 11 edge09
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 (.leaf 0)
  out := fileOf 1043642 64 14 (.leaf 0)
  cstart := fileOf 392349 2048 8 (.leaf 0)
  copy := fileOf 74685 64 11 (.leaf 0)
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part09 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159]
  | _ => []

end
end SharedRead.Family
