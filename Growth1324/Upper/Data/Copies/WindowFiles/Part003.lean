import Growth1324.Upper.Data.Copies.Windows.Part002
import Growth1324.Upper.Data.Copies.Windows.Part003
import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Check.Rows.Decode.RowDecoder

/-! The record files of the copy windows 10 to 18. A chunk that a window does not read is blank there, and
`partNN` lists the chunks with real records. -/
namespace SharedRead.Family
open PayTab (Tab)
open PacketJoin (fileOf mapsFile)
open WindowRaw
noncomputable section

def edge10 : Tab ℕ :=
  .node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf edge00160) (.leaf edge00161)) (.node (.leaf edge00162) (.leaf edge00163))) (.node (.node (.leaf edge00164) (.leaf edge00165)) (.node (.leaf edge00166) (.leaf edge00167)))) (.node (.node (.node (.leaf edge00168) (.leaf edge00169)) (.node (.leaf edge00170) (.leaf edge00171))) (.node (.node (.leaf edge00172) (.leaf edge00173)) (.node (.leaf edge00174) (.leaf edge00175))))) (.leaf 0))) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)

def file10 : Decode.Files where
  edge := fileOf 392348 256 11 edge10
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 (.leaf 0)
  out := fileOf 1043642 64 14 (.leaf 0)
  cstart := fileOf 392349 2048 8 (.leaf 0)
  copy := fileOf 74685 64 11 (.leaf 0)
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part10 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175]
  | _ => []

def edge11 : Tab ℕ :=
  .node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00176) (.leaf edge00177)) (.node (.leaf edge00178) (.leaf edge00179))) (.node (.node (.leaf edge00180) (.leaf edge00181)) (.node (.leaf edge00182) (.leaf edge00183)))) (.node (.node (.node (.leaf edge00184) (.leaf edge00185)) (.node (.leaf edge00186) (.leaf edge00187))) (.node (.node (.leaf edge00188) (.leaf edge00189)) (.node (.leaf edge00190) (.leaf edge00191))))))) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)

def file11 : Decode.Files where
  edge := fileOf 392348 256 11 edge11
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 (.leaf 0)
  out := fileOf 1043642 64 14 (.leaf 0)
  cstart := fileOf 392349 2048 8 (.leaf 0)
  copy := fileOf 74685 64 11 (.leaf 0)
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part11 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191]
  | _ => []

def edge12 : Tab ℕ :=
  .node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.leaf edge00192) (.leaf edge00193)) (.node (.leaf edge00194) (.leaf edge00195))) (.node (.node (.leaf edge00196) (.leaf edge00197)) (.node (.leaf edge00198) (.leaf edge00199)))) (.node (.node (.node (.leaf edge00200) (.leaf edge00201)) (.node (.leaf edge00202) (.leaf edge00203))) (.node (.node (.leaf edge00204) (.leaf edge00205)) (.node (.leaf edge00206) (.leaf edge00207))))) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0)

def file12 : Decode.Files where
  edge := fileOf 392348 256 11 edge12
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 (.leaf 0)
  out := fileOf 1043642 64 14 (.leaf 0)
  cstart := fileOf 392349 2048 8 (.leaf 0)
  copy := fileOf 74685 64 11 (.leaf 0)
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part12 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207]
  | _ => []

def edge13 : Tab ℕ :=
  .node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00208) (.leaf edge00209)) (.node (.leaf edge00210) (.leaf edge00211))) (.node (.node (.leaf edge00212) (.leaf edge00213)) (.node (.leaf edge00214) (.leaf edge00215)))) (.node (.node (.node (.leaf edge00216) (.leaf edge00217)) (.node (.leaf edge00218) (.leaf edge00219))) (.node (.node (.leaf edge00220) (.leaf edge00221)) (.node (.leaf edge00222) (.leaf edge00223)))))) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0)

def file13 : Decode.Files where
  edge := fileOf 392348 256 11 edge13
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 (.leaf 0)
  out := fileOf 1043642 64 14 (.leaf 0)
  cstart := fileOf 392349 2048 8 (.leaf 0)
  copy := fileOf 74685 64 11 (.leaf 0)
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part13 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223]
  | _ => []

def edge14 : Tab ℕ :=
  .node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf edge00224) (.leaf edge00225)) (.node (.leaf edge00226) (.leaf edge00227))) (.node (.node (.leaf edge00228) (.leaf edge00229)) (.node (.leaf edge00230) (.leaf edge00231)))) (.node (.node (.node (.leaf edge00232) (.leaf edge00233)) (.node (.leaf edge00234) (.leaf edge00235))) (.node (.node (.leaf edge00236) (.leaf edge00237)) (.node (.leaf edge00238) (.leaf edge00239))))) (.leaf 0))))) (.leaf 0)) (.leaf 0)) (.leaf 0)

def file14 : Decode.Files where
  edge := fileOf 392348 256 11 edge14
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 (.leaf 0)
  out := fileOf 1043642 64 14 (.leaf 0)
  cstart := fileOf 392349 2048 8 (.leaf 0)
  copy := fileOf 74685 64 11 (.leaf 0)
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part14 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239]
  | _ => []

def edge15 : Tab ℕ :=
  .node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00240) (.leaf edge00241)) (.node (.leaf edge00242) (.leaf edge00243))) (.node (.node (.leaf edge00244) (.leaf edge00245)) (.node (.leaf edge00246) (.leaf edge00247)))) (.node (.node (.node (.leaf edge00248) (.leaf edge00249)) (.node (.leaf edge00250) (.leaf edge00251))) (.node (.node (.leaf edge00252) (.leaf edge00253)) (.node (.leaf edge00254) (.leaf edge00255))))))))) (.leaf 0)) (.leaf 0)) (.leaf 0)

def file15 : Decode.Files where
  edge := fileOf 392348 256 11 edge15
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 (.leaf 0)
  out := fileOf 1043642 64 14 (.leaf 0)
  cstart := fileOf 392349 2048 8 (.leaf 0)
  copy := fileOf 74685 64 11 (.leaf 0)
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part15 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255]
  | _ => []

def edge16 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf edge00256) (.leaf edge00257)) (.node (.leaf edge00258) (.leaf edge00259))) (.node (.node (.leaf edge00260) (.leaf edge00261)) (.node (.leaf edge00262) (.leaf edge00263)))) (.node (.node (.node (.leaf edge00264) (.leaf edge00265)) (.node (.leaf edge00266) (.leaf edge00267))) (.node (.node (.leaf edge00268) (.leaf edge00269)) (.node (.leaf edge00270) (.leaf edge00271))))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)

def file16 : Decode.Files where
  edge := fileOf 392348 256 11 edge16
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 (.leaf 0)
  out := fileOf 1043642 64 14 (.leaf 0)
  cstart := fileOf 392349 2048 8 (.leaf 0)
  copy := fileOf 74685 64 11 (.leaf 0)
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part16 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271]
  | _ => []

def edge17 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00272) (.leaf edge00273)) (.node (.leaf edge00274) (.leaf edge00275))) (.node (.node (.leaf edge00276) (.leaf edge00277)) (.node (.leaf edge00278) (.leaf edge00279)))) (.node (.node (.node (.leaf edge00280) (.leaf edge00281)) (.node (.leaf edge00282) (.leaf edge00283))) (.node (.node (.leaf edge00284) (.leaf edge00285)) (.node (.leaf edge00286) (.leaf edge00287)))))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)

def file17 : Decode.Files where
  edge := fileOf 392348 256 11 edge17
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 (.leaf 0)
  out := fileOf 1043642 64 14 (.leaf 0)
  cstart := fileOf 392349 2048 8 (.leaf 0)
  copy := fileOf 74685 64 11 (.leaf 0)
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part17 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287]
  | _ => []

def edge18 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf edge00288) (.leaf edge00289)) (.node (.leaf edge00290) (.leaf edge00291))) (.node (.node (.leaf edge00292) (.leaf edge00293)) (.node (.leaf edge00294) (.leaf edge00295)))) (.node (.node (.node (.leaf edge00296) (.leaf edge00297)) (.node (.leaf edge00298) (.leaf edge00299))) (.node (.node (.leaf edge00300) (.leaf edge00301)) (.node (.leaf edge00302) (.leaf edge00303))))) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)

def start18 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf start00036) (.leaf start00037)) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)

def cstart18 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf cstart00036) (.leaf cstart00037)) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)

def out18 : Tab ℕ :=
  .node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out03125)) (.node (.leaf out03126) (.leaf out03127)))) (.node (.node (.node (.leaf out03128) (.leaf out03129)) (.node (.leaf out03130) (.leaf out03131))) (.node (.node (.leaf out03132) (.leaf out03133)) (.node (.leaf out03134) (.leaf out03135))))))) (.node (.node (.node (.node (.node (.node (.leaf out03136) (.leaf out03137)) (.node (.leaf out03138) (.leaf out03139))) (.node (.node (.leaf out03140) (.leaf out03141)) (.node (.leaf out03142) (.leaf out03143)))) (.node (.node (.node (.leaf out03144) (.leaf out03145)) (.node (.leaf out03146) (.leaf out03147))) (.node (.node (.leaf out03148) (.leaf out03149)) (.node (.leaf out03150) (.leaf out03151))))) (.node (.node (.node (.node (.leaf out03152) (.leaf out03153)) (.node (.leaf out03154) (.leaf out03155))) (.node (.node (.leaf out03156) (.leaf out03157)) (.node (.leaf out03158) (.leaf out03159)))) (.node (.node (.node (.leaf out03160) (.leaf out03161)) (.node (.leaf out03162) (.leaf out03163))) (.node (.node (.leaf out03164) (.leaf out03165)) (.node (.leaf out03166) (.leaf out03167)))))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf out03170) (.leaf out03171))) (.node (.node (.leaf out03172) (.leaf out03173)) (.node (.leaf out03174) (.leaf out03175)))) (.node (.leaf 0) (.node (.node (.leaf out03180) (.leaf out03181)) (.node (.leaf out03182) (.leaf out03183))))) (.node (.node (.node (.node (.leaf out03184) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf out03190) (.leaf 0)))) (.node (.node (.node (.leaf out03192) (.leaf out03193)) (.node (.leaf out03194) (.leaf out03195))) (.node (.node (.leaf out03196) (.leaf out03197)) (.node (.leaf 0) (.leaf out03199)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf out03200) (.leaf out03201)) (.node (.leaf out03202) (.leaf out03203))) (.node (.node (.leaf out03204) (.leaf out03205)) (.node (.leaf out03206) (.leaf out03207)))) (.node (.node (.node (.leaf out03208) (.leaf out03209)) (.node (.leaf out03210) (.leaf out03211))) (.node (.node (.leaf out03212) (.leaf out03213)) (.node (.leaf out03214) (.leaf out03215))))) (.node (.node (.node (.node (.leaf out03216) (.leaf out03217)) (.node (.leaf out03218) (.leaf out03219))) (.node (.node (.leaf 0) (.leaf out03221)) (.node (.leaf out03222) (.leaf out03223)))) (.node (.node (.node (.leaf out03224) (.leaf out03225)) (.node (.leaf out03226) (.leaf 0))) (.node (.node (.leaf out03228) (.leaf out03229)) (.node (.leaf out03230) (.leaf out03231)))))) (.node (.node (.node (.node (.node (.leaf out03232) (.leaf out03233)) (.node (.leaf out03234) (.leaf 0))) (.node (.leaf 0) (.node (.leaf 0) (.leaf out03239)))) (.node (.node (.node (.leaf out03240) (.leaf out03241)) (.node (.leaf out03242) (.leaf 0))) (.leaf 0))) (.node (.node (.node (.node (.leaf out03248) (.leaf out03249)) (.node (.leaf 0) (.leaf out03251))) (.node (.node (.leaf out03252) (.leaf out03253)) (.node (.leaf out03254) (.leaf out03255)))) (.node (.node (.node (.leaf out03256) (.leaf out03257)) (.node (.leaf out03258) (.leaf out03259))) (.node (.node (.leaf out03260) (.leaf out03261)) (.node (.leaf out03262) (.leaf out03263))))))) (.node (.node (.node (.node (.node (.node (.leaf out03264) (.leaf out03265)) (.node (.leaf out03266) (.leaf out03267))) (.node (.node (.leaf out03268) (.leaf out03269)) (.node (.leaf out03270) (.leaf out03271)))) (.node (.node (.node (.leaf out03272) (.leaf out03273)) (.node (.leaf out03274) (.leaf out03275))) (.node (.node (.leaf out03276) (.leaf out03277)) (.node (.leaf 0) (.leaf out03279))))) (.node (.node (.node (.node (.leaf out03280) (.leaf out03281)) (.node (.leaf out03282) (.leaf out03283))) (.node (.node (.leaf out03284) (.leaf out03285)) (.node (.leaf out03286) (.leaf out03287)))) (.node (.node (.node (.leaf out03288) (.leaf 0)) (.leaf 0)) (.node (.node (.leaf 0) (.leaf out03293)) (.node (.leaf out03294) (.leaf 0)))))) (.node (.node (.node (.leaf 0) (.node (.node (.leaf out03300) (.leaf 0)) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out03307))) (.leaf 0))) (.node (.node (.node (.leaf 0) (.node (.leaf out03314) (.leaf 0))) (.leaf 0)) (.leaf 0)))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out03335)))) (.node (.node (.node (.leaf out03336) (.leaf out03337)) (.node (.leaf out03338) (.leaf out03339))) (.node (.node (.leaf out03340) (.leaf out03341)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.node (.leaf out03346) (.leaf out03347))) (.node (.node (.leaf out03348) (.leaf 0)) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out03355))) (.node (.node (.leaf out03356) (.leaf out03357)) (.node (.leaf out03358) (.leaf out03359)))))) (.node (.node (.node (.node (.node (.leaf out03360) (.leaf out03361)) (.node (.leaf out03362) (.leaf out03363))) (.node (.node (.leaf out03364) (.leaf out03365)) (.node (.leaf out03366) (.leaf out03367)))) (.node (.node (.node (.leaf 0) (.leaf out03369)) (.node (.leaf out03370) (.leaf out03371))) (.node (.node (.leaf out03372) (.leaf out03373)) (.node (.leaf out03374) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf out03377)) (.node (.leaf out03378) (.leaf out03379))) (.node (.node (.leaf out03380) (.leaf out03381)) (.node (.leaf out03382) (.leaf out03383)))) (.node (.node (.node (.leaf out03384) (.leaf 0)) (.node (.leaf 0) (.leaf out03387))) (.node (.node (.leaf out03388) (.leaf out03389)) (.node (.leaf out03390) (.leaf out03391))))))) (.node (.node (.node (.node (.node (.node (.leaf out03392) (.leaf out03393)) (.node (.leaf out03394) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0))) (.leaf 0)))) (.leaf 0)) (.leaf 0)

def copy18 : Tab ℕ :=
  .node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf copy00249)) (.node (.leaf copy00250) (.leaf copy00251))) (.node (.node (.leaf copy00252) (.leaf copy00253)) (.node (.leaf copy00254) (.leaf copy00255))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf copy00256) (.leaf copy00257)) (.node (.leaf copy00258) (.leaf copy00259))) (.node (.node (.leaf copy00260) (.leaf copy00261)) (.node (.leaf copy00262) (.leaf copy00263)))) (.node (.node (.node (.leaf copy00264) (.leaf copy00265)) (.node (.leaf copy00266) (.leaf copy00267))) (.node (.node (.leaf copy00268) (.leaf copy00269)) (.node (.leaf copy00270) (.leaf copy00271))))) (.node (.node (.node (.node (.leaf copy00272) (.leaf copy00273)) (.node (.leaf copy00274) (.leaf copy00275))) (.node (.node (.leaf copy00276) (.leaf copy00277)) (.node (.leaf copy00278) (.leaf copy00279)))) (.node (.node (.node (.leaf copy00280) (.leaf copy00281)) (.node (.leaf copy00282) (.leaf copy00283))) (.node (.node (.leaf copy00284) (.leaf copy00285)) (.node (.leaf copy00286) (.leaf copy00287)))))) (.node (.node (.node (.node (.node (.leaf copy00288) (.leaf copy00289)) (.node (.leaf copy00290) (.leaf copy00291))) (.node (.node (.leaf copy00292) (.leaf copy00293)) (.node (.leaf copy00294) (.leaf copy00295)))) (.node (.node (.node (.leaf copy00296) (.leaf copy00297)) (.node (.leaf copy00298) (.leaf copy00299))) (.node (.node (.leaf copy00300) (.leaf copy00301)) (.node (.leaf copy00302) (.leaf copy00303))))) (.node (.node (.node (.node (.leaf copy00304) (.leaf copy00305)) (.node (.leaf copy00306) (.leaf copy00307))) (.node (.node (.leaf copy00308) (.leaf copy00309)) (.node (.leaf copy00310) (.leaf copy00311)))) (.node (.node (.node (.leaf copy00312) (.leaf copy00313)) (.node (.leaf copy00314) (.leaf copy00315))) (.node (.node (.leaf copy00316) (.leaf copy00317)) (.node (.leaf copy00318) (.leaf copy00319))))))) (.node (.node (.node (.node (.node (.node (.leaf copy00320) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0))) (.leaf 0)) (.leaf 0)

def file18 : Decode.Files where
  edge := fileOf 392348 256 11 edge18
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start18
  out := fileOf 1043642 64 14 out18
  cstart := fileOf 392349 2048 8 cstart18
  copy := fileOf 74685 64 11 copy18
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part18 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303]
  | 2 => [36,37]
  | 3 => [3125,3126,3127,3128,3129,3130,3131,3132,3133,3134,3135,3136,3137,3138,3139,3140,3141,3142,3143,3144,3145,3146,3147,3148,3149,3150,3151,3152,3153,3154,3155,3156,3157,3158,3159,3160,3161,3162,3163,3164,3165,3166,3167,3170,3171,3172,3173,3174,3175,3180,3181,3182,3183,3184,3190,3192,3193,3194,3195,3196,3197,3199,3200,3201,3202,3203,3204,3205,3206,3207,3208,3209,3210,3211,3212,3213,3214,3215,3216,3217,3218,3219,3221,3222,3223,3224,3225,3226,3228,3229,3230,3231,3232,3233,3234,3239,3240,3241,3242,3248,3249,3251,3252,3253,3254,3255,3256,3257,3258,3259,3260,3261,3262,3263,3264,3265,3266,3267,3268,3269,3270,3271,3272,3273,3274,3275,3276,3277,3279,3280,3281,3282,3283,3284,3285,3286,3287,3288,3293,3294,3300,3307,3314,3335,3336,3337,3338,3339,3340,3341,3346,3347,3348,3355,3356,3357,3358,3359,3360,3361,3362,3363,3364,3365,3366,3367,3369,3370,3371,3372,3373,3374,3377,3378,3379,3380,3381,3382,3383,3384,3387,3388,3389,3390,3391,3392,3393,3394]
  | 4 => [36,37]
  | 5 => [249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320]
  | _ => []

end
end SharedRead.Family
