module

public import Growth1324.Lower.Analytic.Labels.Values.ValueTests

/-! # Three determinant cells of the undepthed site: 7/20, 19/100 and 487/1000

Tables and certificates are integer literals over `10^31`. Each is tested by one kernel
evaluation. The bracket at `487/1000` uses a lower bound from earlier markers. Four auxiliary
markers `4626`, `4790`, `4847` and `4864` (over `10000`) supply a start by chords. The signs
at the end are read from the cells: negative at `19/100` and `7/20`, positive at
`487/1000`. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Det
open Forest Weights Set Spatial
open Trajectory (actual)
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. The turn and the zero-marker value -/

def turnTable : Table where
  red := ⟨c (607060506165749233097765137606) 655,
    c (404788121754472796972885411062) 1059,
    c (226306474438285114735829112403) 726,
    c (3925477876562070531824334024951) 10960,
    c (3582993789478365530754505673693) 13572⟩
  last := ⟨c (-2346633948343409781970036101640) 131,
    c (-48000645026492079356416769943) 131,
    c (-2462142644945061406442908741623) 315,
    c (-70477391884468264709288998178) 168,
    c (-10024986348289464862607217862) 137,
    c (-13729865442293029179394754952) 138⟩
  whole := ⟨c (2922782441777227787141183275686) 130,
    c (594200612006239883223532541761) 134,
    c (4367546380558274837926959365477) 2447,
    c (880821845219536492375248972227) 590,
    c (125666616978757897116628569084) 197,
    c (174997106887941445378908725120) 223⟩

def baseCell : Num := c (19110367674024413189784603896416) 384526
def baseLow : ℤ := 19110367674024413189784603896416

theorem base_ok : baseCheck turnTable baseCell = true := by
  decide +kernel

theorem base_value : Holds baseCell (baseValue actual.point.2.1) ∧
    1 ≤ baseValue actual.point.2.1 := base_sound base_ok

theorem inside {d : Cert} (a : 0 < d.k) (b : d.k ≤ 4870) : d.real ∈ Ioo 0 actual.marker := by
  have w : (487/1000 : ℝ) < actual.marker := Bind.slices_inside.2.2.2
  have i : (0:ℝ) < d.k := Int.cast_pos.mpr a
  have j : (d.k:ℝ) ≤ 4870 := by exact_mod_cast b
  have e : d.real = (d.k:ℝ)/10000 := rfl
  constructor
  · rw [e]
    exact div_pos i (by norm_num)
  rw [e]
  linarith only [w,j]

/-! ## 2. Seven markers -/

def table3500 : Table where
  red := ⟨c (581819426663644494838801066207) 130,
    c (380770055955811524881770509712) 129,
    c (215569073211145444094042765670) 129,
    c (4962137527736573458534057276855) 133,
    c (2723757926565941735564966812133) 138⟩
  last := ⟨c (-2346633948343409781970036101640) 131,
    c (-48000645026492079356416769943) 131,
    c (-2450022460508971989365576880040) 133,
    c (-68127475785085213669125436277) 132,
    c (-9692861115816420465523526794) 131,
    c (-13277676077973133492904378655) 131⟩
  whole := ⟨c (2922782441777227787141183275686) 130,
    c (594200612006239883223532541761) 134,
    c (4214765962952563299609148942964) 145,
    c (850667523644123883792247444939) 135,
    c (121398530796684818292341652526) 132,
    c (169108442987199096116971125215) 134⟩

def table1900 : Table where
  red := ⟨c (552445453611276244256499865940) 131,
    c (352819348955302501152912632680) 130,
    c (203073564282053616027893821323) 129,
    c (8057427993381219670485126143550) 136,
    c (-165057947735460707267473108933) 140⟩
  last := ⟨c (-2346633948343409781970036101640) 131,
    c (-48000645026492079356416769943) 131,
    c (-2436891273692623130868155659778) 133,
    c (-65579502160496225038159102747) 131,
    c (-9332617662528195199086278606) 131,
    c (-12787045024112597305870927079) 132⟩
  whole := ⟨c (2922782441777227787141183275686) 130,
    c (594200612006239883223532541761) 134,
    c (4049529986055197235397213560390) 144,
    c (818017942254208347657742957870) 135,
    c (116775310965309761509290219256) 133,
    c (162726631395151438219583738744) 135⟩

def table4626 : Table where
  red := ⟨c (602491360199248651186095535894) 132,
    c (400440366007419750330954240673) 130,
    c (224362787619993818095595085253) 130,
    c (4067457401520599060316358842273) 132,
    c (3473131559124108331265430126228) 136⟩
  last := ⟨c (-2346633948343409781970036101640) 131,
    c (-48000645026492079356416769943) 131,
    c (-2459887526743684059728109619080) 132,
    c (-70040293968514652674737014442) 131,
    c (-9963217442497577385641400305) 133,
    c (-13645777385306342642587865447) 131⟩
  whole := ⟨c (2922782441777227787141183275686) 130,
    c (594200612006239883223532541761) 134,
    c (4339100552997151153793428591878) 145,
    c (875209917595018123347165011926) 137,
    c (124872425370366604640966435482) 135,
    c (173901572665201222812136542014) 138⟩

def table4790 : Table where
  red := ⟨c (605502192437116396870781408921) 132,
    c (403305313474971925263162173069) 129,
    c (225643577285225730472375352049) 129,
    c (3972242312275322432243338358240) 132,
    c (3547183002756702473003791143334) 136⟩
  last := ⟨c (-2346633948343409781970036101640) 131,
    c (-48000645026492079356416769943) 131,
    c (-2461370402037375832581285633511) 133,
    c (-70327718900656194634585209097) 131,
    c (-10003835592695647632183059168) 131,
    c (-13701072752967264302303411352) 132⟩
  whole := ⟨c (2922782441777227787141183275686) 130,
    c (594200612006239883223532541761) 134,
    c (4357804416342565025814766595905) 145,
    c (878900028589633645989358418958) 138,
    c (125394650932576921147594725199) 135,
    c (174621958592334117565585988112) 135⟩

def table4847 : Table where
  red := ⟨c (606548640227107015797775889181) 131,
    c (404301057411865059233502734938) 130,
    c (226088729790824626847231908191) 130,
    c (3940658147614288662494448943024) 132,
    c (3571411510101133183477829402361) 137⟩
  last := ⟨c (-2346633948343409781970036101640) 131,
    c (-48000645026492079356416769943) 131,
    c (-2461888623578806861543036754665) 132,
    c (-70428159283751165435194358432) 131,
    c (-10018029184767229961380526928) 132,
    c (-13720394662455504301081904651) 131⟩
  whole := ⟨c (2922782441777227787141183275686) 130,
    c (594200612006239883223532541761) 134,
    c (4364341749982449158314084066393) 146,
    c (880189675639146044023033026603) 138,
    c (125577156200244787231117138716) 134,
    c (174873706464953003747271102878) 135⟩

def table4864 : Table where
  red := ⟨c (606860738690788428460212839434) 131,
    c (404598033673745467610621849882) 129,
    c (226221494573196227520434740725) 129,
    c (3931381620720143421155820476521) 132,
    c (3578494244462256459769572436317) 137⟩
  last := ⟨c (-2346633948343409781970036101640) 131,
    c (-48000645026492079356416769943) 131,
    c (-2462043465339628626341778730903) 132,
    c (-70458169696104118619243132484) 132,
    c (-10022270025640286234658608588) 132,
    c (-13726167722108642367950698462) 131⟩
  whole := ⟨c (2922782441777227787141183275686) 130,
    c (594200612006239883223532541761) 134,
    c (4366295157851982750141004701150) 147,
    c (880575021260657163551757715751) 135,
    c (125631688047331810105903661638) 134,
    c (174948926755881846124194158565) 135⟩

def table4870 : Table where
  red := ⟨c (606970891089734809399896468934) 132,
    c (404702848824997376449605066921) 129,
    c (226268352731680321875682799266) 130,
    c (3928123015150201013756255395438) 132,
    c (3580978570314661703034942658854) 137⟩
  last := ⟨c (-2346633948343409781970036101640) 131,
    c (-48000645026492079356416769943) 131,
    c (-2462098146638451871970208842691) 133,
    c (-70468767597421111360379728396) 131,
    c (-10023767635387477671108435397) 132,
    c (-13728206413967359846010935271) 131⟩
  whole := ⟨c (2922782441777227787141183275686) 130,
    c (594200612006239883223532541761) 134,
    c (4366985000062571454529559498340) 145,
    c (880711104081164329507363422620) 134,
    c (125650945622512030946867101882) 132,
    c (174975490216844443795644667911) 135⟩

def cert3500 : Cert := ⟨3500,table3500,baseLow,
  22821959806243563274000000000000,22821959806243563277000000000000⟩
def cert1900 : Cert := ⟨1900,table1900,baseLow,
  20859752455764867204000000000000,20859752455764867207000000000000⟩
def cert4626 : Cert := ⟨4626,table4626,24202863229142000000000000000000,
  24818317427801298585000000000000,24818317427801298588000000000000⟩
def cert4790 : Cert := ⟨4790,table4790,25109083546749000000000000000000,
  25224316827598368673000000000000,25224316827598368676000000000000⟩
def cert4847 : Cert := ⟨4847,table4847,25365426375088000000000000000000,
  25386271359307707841000000000000,25386271359307707844000000000000⟩
def cert4864 : Cert := ⟨4864,table4864,25434573588063000000000000000000,
  25438803769322843195000000000000,25438803769322843198000000000000⟩
def cert4870 : Cert := ⟨4870,table4870,25457344619916000000000000000000,
  25458199747254111488000000000000,25458199747254111491000000000000⟩

theorem ok3500 : cert3500.check baseCell = true := by
  decide +kernel
theorem ok1900 : cert1900.check baseCell = true := by
  decide +kernel
theorem ok4626 : cert4626.check baseCell = true := by
  decide +kernel
theorem ok4790 : cert4790.check baseCell = true := by
  decide +kernel
theorem ok4847 : cert4847.check baseCell = true := by
  decide +kernel
theorem ok4864 : cert4864.check baseCell = true := by
  decide +kernel
theorem ok4870 : cert4870.check baseCell = true := by
  decide +kernel

theorem chords : chord cert1900 cert3500 cert4626 = true ∧
    chord cert3500 cert4626 cert4790 = true ∧ chord cert4626 cert4790 cert4847 = true ∧
    chord cert4790 cert4847 cert4864 = true ∧ chord cert4847 cert4864 cert4870 = true := by
  decide +kernel

/-! The first two brackets use the lower endpoint of the zero-marker cell as their start. Neither uses another marker. -/

theorem good3500 : cert3500.Good :=
  have i : cert3500.real ∈ Ioo 0 actual.marker := inside (by decide) (by decide)
  Cert.good base_value.1 base_value.2 ok3500 i (known_base base_value.1 i rfl)

theorem good1900 : cert1900.Good :=
  have i : cert1900.real ∈ Ioo 0 actual.marker := inside (by decide) (by decide)
  Cert.good base_value.1 base_value.2 ok1900 i (known_base base_value.1 i rfl)

/-! Each later start is bounded above by the extrapolated chord from the preceding two markers. -/

theorem good4626 : cert4626.Good :=
  have i : cert4626.real ∈ Ioo 0 actual.marker := inside (by decide) (by decide)
  Cert.good base_value.1 base_value.2 ok4626 i (known_chord good1900 good3500 i chords.1)

theorem good4790 : cert4790.Good :=
  have i : cert4790.real ∈ Ioo 0 actual.marker := inside (by decide) (by decide)
  Cert.good base_value.1 base_value.2 ok4790 i (known_chord good3500 good4626 i chords.2.1)

theorem good4847 : cert4847.Good :=
  have i : cert4847.real ∈ Ioo 0 actual.marker := inside (by decide) (by decide)
  Cert.good base_value.1 base_value.2 ok4847 i (known_chord good4626 good4790 i chords.2.2.1)

theorem good4864 : cert4864.Good :=
  have i : cert4864.real ∈ Ioo 0 actual.marker := inside (by decide) (by decide)
  Cert.good base_value.1 base_value.2 ok4864 i (known_chord good4790 good4847 i chords.2.2.2.1)

theorem good4870 : cert4870.Good :=
  have i : cert4870.real ∈ Ioo 0 actual.marker := inside (by decide) (by decide)
  Cert.good base_value.1 base_value.2 ok4870 i (known_chord good4847 good4864 i chords.2.2.2.2)

/-! ## 3. Full vectors and determinants -/

def full3500 : Vec Num := ⟨c (11938157400083627002645668295747) 203,
  c (513604923864593722595015442597) 233,
  c (13811184657014924890348659750068) 938828957698,
  c (1074295549691843672974262081629) 1552856716113,
  c (195393364260338068536834914871) 480561685933,
  c (319496579113810536408502978090) 660523759601⟩

def full1900 : Vec Num := ⟨c (11938157400083627002645668295747) 203,
  c (513604923864593722595015442597) 233,
  c (13417658522686140126559211000579) 884725109156,
  c (950238572812440816249477887017) 1474057789578,
  c (170722906294504739664615251404) 437828319501,
  c (278688576080613691237324677922) 600806104161⟩

def full4870 : Vec Num := ⟨c (11938157400083627002645668295747) 203,
  c (513604923864593722595015442597) 233,
  c (14369621306567110923286748884379) 1019178873482,
  c (1256661978181057113217822467495) 1672267944976,
  c (232697844145992789502876712745) 546431787038,
  c (381359805418988584710846901253) 752810439596⟩

def det3500 : Num := c (-177602953260763260511626541989) 237855619115
def det1900 : Num := c (-2961472892210558274018805626960) 220575428922
def det4870 : Num := c (537914262124786100100950077634) 262067456522

def coarse3500 : Compact.Cell 20 := ⟨-1776029532607632606,-1776029532607632602,true⟩
def coarse1900 : Compact.Cell 20 := ⟨-29614728922105582741,-29614728922105582737,true⟩
def coarse4870 : Compact.Cell 20 := ⟨5379142621247861001,5379142621247861004,true⟩

theorem det_ok : cert3500.detCheck full3500 det3500 = true ∧
    cert1900.detCheck full1900 det1900 = true ∧ cert4870.detCheck full4870 det4870 = true := by
  decide +kernel

theorem coarse_ok : nest20 det3500.cell coarse3500 = true ∧
    nest20 det1900.cell coarse1900 = true ∧ nest20 det4870.cell coarse4870 = true := by
  decide +kernel

/-- An interval for the undepthed divisor at `7/20` with endpoints on the `10⁻³¹` grid. -/
def divNear : Signed.DivCell 31 (7/20) (.site none) :=
  Cert.divCell base_value.2 good3500 det_ok.1 (by norm_num [Cert.real,cert3500])
def divLow : Signed.DivCell 31 (19/100) (.site none) :=
  Cert.divCell base_value.2 good1900 det_ok.2.1 (by norm_num [Cert.real,cert1900])
def divFar : Signed.DivCell 31 (487/1000) (.site none) :=
  Cert.divCell base_value.2 good4870 det_ok.2.2 (by norm_num [Cert.real,cert4870])

/-! The 20-digit forms, for tables over `SCell 20`. -/

def divNear20 : Signed.DivCell 20 (7/20) (.site none) := coarse divNear coarse3500 coarse_ok.1
def divLow20 : Signed.DivCell 20 (19/100) (.site none) := coarse divLow coarse1900 coarse_ok.2.1
def divFar20 : Signed.DivCell 20 (487/1000) (.site none) :=
  coarse divFar coarse4870 coarse_ok.2.2

/-! ## 4. The three signs, as conclusions -/

theorem near_negative : siteDiv none actual.point.2.1 (7/20) < 0 :=
  Promoted.guard_neg (c := det3500) divNear.sound (by decide +kernel)

/-- `Bind.left_undepthed` proves the same sign without a cell. This is a second route. -/
theorem low_negative : siteDiv none actual.point.2.1 (19/100) < 0 :=
  Promoted.guard_neg (c := det1900) divLow.sound (by decide +kernel)

theorem far_positive : 0 < siteDiv none actual.point.2.1 (487/1000) :=
  Promoted.guard_pos (c := det4870) divFar.sound (by decide +kernel)

/-- The open premise of `Signed.near_positive_of_gap` is false at the actual turn. -/
theorem near_gap : ¬ chosen.J (7/20) actual.point.2.1
      ((siteBlock none actual.point.2.1 (7/20)).solve zeroSix 1)-
    chosen.J (7/20) actual.point.2.1
      ((siteBlock (some 0) actual.point.2.1 (7/20)).solve zeroSix 1) < 107/10000 :=
  fun gap ↦ absurd (Signed.near_positive_of_gap gap) (not_lt.mpr near_negative.le)

/-! ## 5. Clients of the signed quotient -/

section Clients
variable {q : ℕ} {s : ℝ} {A : Six} {N : Finset Forest} {z : Site (SCell q)}

/-- Any valid numerator may be divided by the certified cells. The result keeps its flag. -/
theorem quotients {n : Compact.Cell 20} {r : ℝ} (h : Bound n r) :
    Bound (n.divideSigned coarse3500) (r/siteDiv none actual.point.2.1 (7/20)) ∧
    Bound (n.divideSigned coarse1900) (r/siteDiv none actual.point.2.1 (19/100)) ∧
    Bound (n.divideSigned coarse4870) (r/siteDiv none actual.point.2.1 (487/1000)) :=
  ⟨(divNear20.divide h (Compact.Cell.divideSigned_ok.mpr
      ⟨h.ok,rfl,Or.inr (by decide +kernel)⟩)).1,
    (divLow20.divide h (Compact.Cell.divideSigned_ok.mpr
      ⟨h.ok,rfl,Or.inr (by decide +kernel)⟩)).1,
    (divFar20.divide h (Compact.Cell.divideSigned_ok.mpr
      ⟨h.ok,rfl,Or.inl (by decide +kernel)⟩)).1⟩

/-- The branch at each slice. At `7/20` both cells are negated before the division. -/
theorem branches (n : Compact.Cell 20) : n.divideSigned coarse3500 = (-n)/(-coarse3500) ∧
    n.divideSigned coarse1900 = (-n)/(-coarse1900) ∧
      n.divideSigned coarse4870 = n/coarse4870 :=
  ⟨Compact.Cell.divideSigned_neg (by decide +kernel),
    Compact.Cell.divideSigned_neg (by decide +kernel),
    Compact.Cell.divideSigned_pos (by decide +kernel)⟩

/-- The promoted value with a supplied divisor cell in place of the table's own determinant. -/
theorem value_with (D : Signed.DivCell q s (.site none))
    (h : SiteRel (rel := Holds) N z (Promoted.blueSite s A)) (g : Signed.Pivot z none)
    (hs : s ∈ Ioo 0 actual.marker) {a u : Forest} {B : Vec (SCell q)} {b : SCell q}
    (hB : VecRel Holds B (vec (sourceVector none a u s actual.point.2.1)))
    (hb : Holds b (anchored none true (.node u a) actual.point.2.1))
    (v : (((blockOf z none).rhs z.K z.red B b).cell.divideSigned D.cell).ok = true) :
    Bound (((blockOf z none).rhs z.K z.red B b).cell.divideSigned D.cell)
      (stateA none true (.node u a) s actual.point.2.1).val := by
  obtain ⟨w,nd⟩ := D.divide (Signed.rhs_sound h none g hB hb) v
  have e : (stateA none true (.node u a) s actual.point.2.1).val =
      endRhs none a u actual.point.2.1 s/siteDiv none actual.point.2.1 s :=
    SliceReal.valueAt actual.cert.turn actual.cert.off hs none a u
      (Signed.pivots_real h none g) nd
  rw [e]
  exact w

/-- A site table at `7/20` that passes its determinant flag must take the negated branch. This
closes the case that `Signed.near_sign` leaves open. -/
theorem near_table (h : SiteRel (rel := Holds) N z (Promoted.blueSite (7/20) A))
    (g : Signed.Pivot z none) (v : (Signed.detCellOf z none).signFlag = true) :
    (Signed.detCellOf z none).hi < 0 := by
  rcases Signed.near_sign h g v with ⟨_,d⟩|⟨u,_⟩
  · exact absurd d (not_lt.mpr near_negative.le)
  exact u

theorem far_table (h : SiteRel (rel := Holds) N z (Promoted.blueSite (487/1000) A))
    (g : Signed.Pivot z none) (v : (Signed.detCellOf z none).signFlag = true) :
    0 < (Signed.detCellOf z none).lo := by
  rcases (Signed.siteCell h none g).sign v with ⟨l,_⟩|⟨_,d⟩
  · exact l
  exact absurd d (not_lt.mpr far_positive.le)
end Clients

end
end Domino.Motif.Eight.Arith.Det
