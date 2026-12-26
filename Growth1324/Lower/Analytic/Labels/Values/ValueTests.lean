module

public import Growth1324.Lower.Analytic.Labels.Values.ValueFormulas
public import Growth1324.Lower.Analytic.Labels.Division.DivisionByBlocks
public import Growth1324.Lower.Analytic.Turn.Sources.TwoPrecisions

/-! # Integer checks for the value and the undepthed divisor at the actual turn

All cells have 31 digits. The inputs are `timeBox`, `fine` and the price cells. A `Table`
holds the red functional and the two child vectors at one marker. A `Cert` holds three integer
points of the value axis. Every check is one Boolean on integers, and every sign is a
conclusion. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Det
open Forest Weights Set Spatial SharedRed
open Trajectory (actual)
noncomputable section

/-! ## 1. Cells and Boolean tests -/

abbrev Num := SCell 31
abbrev S31 : ℤ := Compact.scale 31

/-- A literal cell from its lower end and its width. -/
def c (lo w : ℤ) : Num := ⟨⟨lo,lo+w,true⟩⟩
def pt (n : ℤ) : Num := ⟨⟨n,n,true⟩⟩

def safeB (a : Num) : Bool := decide (0 < a.cell.lo ∨ a.cell.hi < 0)
def within (a b : Num) : Bool :=
  a.cell.ok && (b.cell.ok && decide (b.cell.lo ≤ a.cell.lo ∧ a.cell.hi ≤ b.cell.hi))
def vecWithin (a b : Vec Num) : Bool :=
  within a.empty b.empty && (within a.single b.single && (within a.val b.val &&
    (within a.l b.l && (within a.tree b.tree && within a.ll b.ll))))
def redWithin (a b : Red Num) : Bool :=
  within a.dl b.dl && (within a.dt b.dt && (within a.dll b.dll &&
    (within a.cs b.cs && within a.div b.div)))

def coefC : Coef Num :=
  ⟨⟨xBox⟩,⟨gamma⟩,⟨cBox⟩,⟨dBox⟩,⟨aBox⟩,⟨iBox⟩,⟨oBox⟩,⟨hBox⟩,⟨bBox⟩,⟨SharedRed.ell⟩,⟨SharedRed.m⟩⟩
def plainC : Local Num := ⟨⟨jBox⟩,⟨eBox⟩,⟨hBox⟩,⟨bBox⟩,⟨aBox⟩,⟨iBox⟩,⟨oBox⟩⟩
def timeC : Num := ⟨timeBox⟩
def redsC : Reds Num := ⟨⟨fine.u⟩,⟨fine.k⟩,⟨fine.du⟩,⟨fine.dk⟩⟩

structure Table where
  red : Red Num
  last : Vec Num
  whole : Vec Num

def rawShapes (s : Num) : Shapes Num :=
  shapesOf coefC.y timeC (pureOf redsC s) (cutOf redsC s timeC)

/-- The table encloses the three objects computed at the marker cell `s`. -/
def Table.check (t : Table) (s : Num) : Bool :=
  safeB coefC.x && (safeB s && (safeB (gapOf redsC s) &&
    (redWithin (redOf coefC s timeC) t.red &&
      (vecWithin (lastOf coefC plainC (rawShapes s)) t.last &&
        vecWithin (wholeOf coefC plainC (rawShapes s)) t.whole))))

/-- The four pivots of the elimination at a value cell. -/
def Table.solves (t : Table) (v : Num) : Bool :=
  safeB (simpleDenOf coefC timeC redsC.u) && (safeB (simpleDenOf coefC timeC v) &&
    (safeB (coupledOf coefC timeC redsC.u
        (simpleOf coefC timeC redsC.u t.last.empty t.whole.empty) t.last.empty) &&
      safeB (coupledOf coefC timeC v
        (simpleOf coefC timeC redsC.u t.last.empty t.whole.empty) t.last.empty)))

/-- The residual cell at the value cell `v`, for the anchor cell `a`. -/
def Table.res (t : Table) (a v : Num) : Num :=
  residualOf coefC t.red timeC redsC.u v t.last t.whole a

/-- One marker `k/10000`. `m` is a proposed lower bound and `l` and `r` are proposed bracket ends. All three
are integers over `10^31`. -/
structure Cert where
  k : ℤ
  tab : Table
  m : ℤ
  l : ℤ
  r : ℤ

def mark (k : ℤ) : Num := ⟨decimal k⟩

/-- Three strict residual signs. The last test checks `1 ≤ m ≤ r` and `1 ≤ l ≤ 13/5` after scaling. -/
def Cert.check (base : Num) (d : Cert) : Bool :=
  d.tab.check (mark d.k) && (d.tab.solves (pt d.m) && (d.tab.solves (pt d.l) &&
    (d.tab.solves (pt d.r) && (decide ((d.tab.res base (pt d.m)).cell.hi < 0) &&
      (decide ((d.tab.res base (pt d.l)).cell.hi < 0) &&
        (decide (0 < (d.tab.res base (pt d.r)).cell.lo) &&
          decide (S31 ≤ d.m ∧ S31 ≤ d.l ∧ 5*d.l ≤ 13*S31 ∧ d.m ≤ d.r)))))))

/-- Integer form of `secant_below` for three markers over a common denominator. -/
def chord (a b d : Cert) : Bool :=
  decide (a.k < b.k ∧ b.k < d.k ∧ d.m*(b.k-a.k) ≤ b.l*(d.k-a.k)-a.r*(d.k-b.k))

/-- The value cell of a certificate. -/
def Cert.hull (d : Cert) : Num := ⟨⟨d.l,d.r,true⟩⟩

def blockC (t : Table) (s : Num) (Q : Vec Num) : Block Num :=
  undepthedOf timeC Q (Vec.unit.restore coefC.y timeC (pureOf redsC s)) t.last

/-- The determinant cell. -/
def Cert.det (d : Cert) (Q : Vec Num) : Num :=
  (blockC d.tab (mark d.k) Q).divisor coefC d.tab.red

/-- The full vector is enclosed by `Q`, the three block pivots have strict signs, and the
determinant is enclosed by `D`. No sign of the determinant is tested. -/
def Cert.detCheck (d : Cert) (Q : Vec Num) (D : Num) : Bool :=
  d.tab.solves d.hull && (vecWithin
      (fullOf coefC timeC redsC.u d.hull d.tab.last d.tab.whole) Q &&
    (safeB ((blockC d.tab (mark d.k) Q).den coefC (blockC d.tab (mark d.k) Q).R.empty) &&
      (safeB ((blockC d.tab (mark d.k) Q).valDen coefC) &&
        (safeB ((blockC d.tab (mark d.k) Q).den coefC (blockC d.tab (mark d.k) Q).R.val) &&
          within (d.det Q) D))))

/-- Outward change of scale from 31 to 20 digits. -/
def nest20 (a : Compact.Cell 31) (b : Compact.Cell 20) : Bool :=
  a.ok && (b.ok && decide (b.lo*10^11 ≤ a.lo ∧ a.hi ≤ b.hi*10^11))

/-! ## 2. What the tests give -/

theorem safeB_iff {a : Num} : safeB a = true ↔ a.Safe := decide_eq_true_iff

theorem within_sound {a b : Num} {r : ℝ} (h : Holds a r) (w : within a b = true) :
    Holds b r := by
  simp only [within,Bool.and_eq_true,decide_eq_true_eq] at w
  obtain ⟨_,ok,l,u⟩ := w
  have g : Bound a.cell r := h
  exact ⟨ok,((Int.cast_le (R := ℝ)).mpr l).trans g.mem.1,
    g.mem.2.trans ((Int.cast_le (R := ℝ)).mpr u)⟩

theorem vecWithin_sound {a b : Vec Num} {A : Vec ℝ} (h : VecRel Holds a A)
    (w : vecWithin a b = true) : VecRel Holds b A := by
  simp only [vecWithin,Bool.and_eq_true] at w
  obtain ⟨e,j,v,l,t,d⟩ := w
  exact ⟨within_sound h.empty e,within_sound h.single j,within_sound h.val v,
    within_sound h.l l,within_sound h.tree t,within_sound h.ll d⟩

theorem redWithin_sound {a b : Red Num} {A : Red ℝ} (h : RedRel (rel := Holds) a A)
    (w : redWithin a b = true) : RedRel (rel := Holds) b A := by
  simp only [redWithin,Bool.and_eq_true] at w
  obtain ⟨l,t,d,s,v⟩ := w
  exact ⟨within_sound h.dl l,within_sound h.dt t,within_sound h.dll d,within_sound h.cs s,
    within_sound h.div v⟩

theorem nest20_sound {a : Compact.Cell 31} {b : Compact.Cell 20} {r : ℝ} (h : Bound a r)
    (w : nest20 a b = true) : Bound b r := by
  simp only [nest20,Bool.and_eq_true,decide_eq_true_eq] at w
  obtain ⟨_,ok,l,u⟩ := w
  have low : (b.lo:ℝ)*10^11 ≤ a.lo := by exact_mod_cast l
  have high : (a.hi:ℝ) ≤ b.hi*10^11 := by exact_mod_cast u
  refine ⟨ok,?_⟩
  obtain ⟨i,j⟩ := h.mem
  norm_num [Compact.Cell.Holds,Compact.scale] at i j ⊢
  constructor
  · linarith only [low,i]
  linarith only [high,j]

/-- The real number of an integer point. -/
def at31 (n : ℤ) : ℝ := (n:ℝ)/((S31 : ℤ):ℝ)

theorem pt_sound (n : ℤ) : Holds (pt n) (at31 n) := by
  have e : at31 n*((S31 : ℤ):ℝ) = n := div_mul_cancel₀ _ (Compact.Cell.pos 31).ne'
  exact ⟨rfl,e.ge,e.le⟩

theorem mark_sound (k : ℤ) : Holds (mark k) ((k:ℝ)/10000) := decimalBound k

theorem coef_sound : CoefRel (rel := Holds) coefC coefR :=
  ⟨xBound,gammaBound,(xBound.add eBound).add iBound,(xBound.add jBound).add oBound,aBound,
    iBound,oBound,hBound,bBound,const1.add (jBound.div xBound positiveX),mBound⟩

theorem plain_sound : LocalRel (rel := Holds) plainC (localR chosen) :=
  ⟨jBound,eBound,hBound,bBound,aBound,iBound,oBound⟩

theorem time_sound : Holds timeC actual.point.2.1 :=
  common ⟨actual.cert.widePoint.1.2.1,actual.cert.widePoint.2.2.1⟩

theorem time_domain : actual.point.2.1 ∈ Icc (0:ℝ) (9/50) := timeDomain time_sound

theorem reds_sound : RedsRel Holds redsC (realReds actual.point.2.1) := by
  obtain ⟨a,b,d,e⟩ := (wideTimes (x := actual.point) actual.cert.widePoint).1
  exact ⟨a,b,d,e⟩

/-- The actual marker is inside the marker range of the certified rectangle. -/
theorem marker_half : actual.marker < 1/2 := by
  obtain ⟨_,_,_,d,e,_⟩ := Station.geometry
  exact (actual.facts.1.2.trans d).trans_le e

theorem value_top : actual.point.2.2 ≤ 13/5 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,l⟩ := Station.geometry
  exact actual.cert.widePoint.2.2.2.trans l

structure Facts (t : Table) (s : ℝ) : Prop where
  red : RedRel (rel := Holds) t.red (redR s actual.point.2.1)
  last : VecRel Holds t.last (vec (lastSix s actual.point.2.1))
  whole : VecRel Holds t.whole (vec (wholeSix s actual.point.2.1))

theorem Table.sound {t : Table} {a : Num} {s : ℝ} (hs : Holds a s) (small : s ≤ 1)
    (ok : t.check a = true) :
    Facts t s ∧ Holds (pureOf redsC a) (pureValue s actual.point.2.1) := by
  simp only [Table.check,Bool.and_eq_true] at ok
  obtain ⟨gx,gs,gg,cr,cl,cw⟩ := ok
  have H := cellSound 31
  have p : Holds (pureOf redsC a) (pureValue s actual.point.2.1) :=
    pureRel H reds_sound hs (safeB_iff.mp gg)
  have q : Holds (cutOf redsC a timeC) (cutValue s actual.point.2.1) := by
    rw [← cut_real time_domain small]
    exact cutRel H reds_sound hs time_sound (safeB_iff.mp gg)
  have sh : ShapesRel (rel := Holds) (rawShapes a) (shapesR s actual.point.2.1) := by
    rw [← shapes_formula]
    exact H.shapesRel coef_sound.y time_sound p q
  exact ⟨⟨redWithin_sound (H.redRel coef_sound hs time_sound (safeB_iff.mp gx)
      (safeB_iff.mp gs)) cr,
    vecWithin_sound (H.lastRel coef_sound plain_sound sh) cl,
    vecWithin_sound (H.wholeRel coef_sound plain_sound sh) cw⟩,p⟩

theorem Table.solves_sound {t : Table} {v : Num} (ok : t.solves v = true) :
    SolveSafe coefC SCell.Safe timeC redsC.u v t.last t.whole := by
  simp only [Table.solves,Bool.and_eq_true] at ok
  obtain ⟨a,b,d,e⟩ := ok
  exact ⟨safeB_iff.mp a,safeB_iff.mp b,safeB_iff.mp d,safeB_iff.mp e⟩

theorem Facts.res {t : Table} {s : ℝ} (f : Facts t s) {a v : Num} {A y : ℝ} (ha : Holds a A)
    (hv : Holds v y) (g : t.solves v = true) :
    Holds (t.res a v) (vertical s actual.point.2.1 A y) := by
  rw [← residual_real]
  exact residualRel (cellSound 31) coef_sound time_sound reds_sound.u hv f.last f.whole
    (Table.solves_sound g) f.red ha

/-! ## 3. The zero-marker value from the turn -/

def markerBox : Num := ⟨⟨4874881332238150116321239879590,4874881332238150116321239899591,true⟩⟩
def valueBox : Num := ⟨⟨25474605422456207210116747556900,25474605422456207210116747666901,true⟩⟩

theorem marker_sound : Holds markerBox actual.marker := by
  have h := actual.facts.1
  norm_num [Station.left,Station.right,Station.center] at h
  obtain ⟨a,b⟩ := h
  refine ⟨rfl,?_⟩
  norm_num [Compact.Cell.Holds,Compact.scale,markerBox]
  constructor <;> linarith only [a,b]

theorem value_sound : Holds valueBox actual.point.2.2 := by
  have a : Station.zlo ≤ actual.point.2.2 := actual.cert.widePoint.1.2.2
  have b : actual.point.2.2 ≤ Station.zhi := actual.cert.widePoint.2.2.2
  norm_num [Station.zlo,Station.center] at a
  norm_num [Station.zhi,Station.center] at b
  refine ⟨rfl,?_⟩
  norm_num [Compact.Cell.Holds,Compact.scale,valueBox]
  constructor <;> linarith only [a,b]

/-- Table at the turn, four pivots, positive site coefficient, and the literal base cell. -/
def baseCheck (t : Table) (B : Num) : Bool :=
  t.check markerBox && (t.solves valueBox && (decide (0 < t.red.cs.cell.lo) &&
    (within (baseOf coefC t.red timeC redsC.u valueBox t.last t.whole) B &&
      decide (S31 ≤ B.cell.lo))))

theorem base_sound {t : Table} {B : Num} (ok : baseCheck t B = true) :
    Holds B (baseValue actual.point.2.1) ∧ 1 ≤ baseValue actual.point.2.1 := by
  simp only [baseCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨tc,g,cs,w,one⟩ := ok
  have small : actual.marker ≤ 1 := actual.cert.turn.small
  have f := (Table.sound marker_sound small tc).1
  have pos : 0 < chosen.cs actual.marker actual.point.2.1 := Promoted.guard_pos f.red.cs cs
  have e : baseValue actual.point.2.1 = actual.point.2.2+
      kernel8 (actual.marker,actual.point.2.1,actual.point.2.2)/
        chosen.cs actual.marker actual.point.2.1 := actual.cert.turn.base_formula
  have b : Holds (baseOf coefC t.red timeC redsC.u valueBox t.last t.whole)
      (baseValue actual.point.2.1) := by
    rw [e,← base_real _ _ _ pos.ne']
    exact baseRel (cellSound 31) coef_sound time_sound reds_sound.u value_sound f.last f.whole
      (Table.solves_sound g) f.red (Or.inl cs)
  have h := within_sound b w
  refine ⟨h,?_⟩
  have m : Bound B.cell (baseValue actual.point.2.1) := h
  have o : ((S31 : ℤ):ℝ) ≤ baseValue actual.point.2.1*((S31 : ℤ):ℝ) :=
    ((Int.cast_le (R := ℝ)).mpr one).trans m.mem.1
  exact le_of_mul_le_mul_right ((one_mul _).trans_le o) (Compact.Cell.pos 31)

/-! ## 4. The value at one marker -/

/-- The real marker of a certificate. -/
def Cert.real (d : Cert) : ℝ := (d.k:ℝ)/10000

theorem at31_mono {a b : ℤ} (h : a ≤ b) : at31 a ≤ at31 b :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) (Compact.Cell.pos 31).le

theorem at31_one {a : ℤ} (h : S31 ≤ a) : 1 ≤ at31 a :=
  (one_le_div (Compact.Cell.pos 31)).mpr (Int.cast_le.mpr h)

theorem at31_top {a : ℤ} (h : 5*a ≤ 13*S31) : at31 a ≤ 13/5 := by
  have i : (5:ℝ)*a ≤ 13*((S31 : ℤ):ℝ) := by exact_mod_cast h
  refine (div_le_iff₀ (Compact.Cell.pos 31)).mpr ?_
  linarith only [i]

/-- What a passed certificate says about its marker. -/
structure Cert.Good (d : Cert) : Prop where
  inside : d.real ∈ Ioo 0 actual.marker
  facts : Facts d.tab d.real
  pure : Holds (pureOf redsC (mark d.k)) (pureValue d.real actual.point.2.1)
  low : at31 d.l < markerValue actual.point.2.1 d.real
  high : markerValue actual.point.2.1 d.real < at31 d.r

theorem Cert.good {d : Cert} {B : Num} (hB : Holds B (baseValue actual.point.2.1))
    (bot : 1 ≤ baseValue actual.point.2.1) (ok : d.check B = true)
    (hs : d.real ∈ Ioo 0 actual.marker) (known : at31 d.m ≤ markerValue actual.point.2.1 d.real) :
    d.Good := by
  simp only [Cert.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨tc,gm,gl,gr,sm,sl,sr,im,il,iu,mr⟩ := ok
  have half : d.real ≤ 1/2 := (hs.2.trans marker_half).le
  obtain ⟨f,p⟩ := Table.sound (mark_sound d.k) (half.trans (by norm_num)) tc
  have v := actual.cert.turn.bracket_from (l := at31 d.l) (r := at31 d.r) hs half time_domain.2
    bot value_top known (at31_one im) ⟨at31_one il,at31_top iu⟩ (at31_mono mr)
    (Promoted.guard_neg (f.res hB (pt_sound _) gm) sm)
    (Promoted.guard_neg (f.res hB (pt_sound _) gl) sl)
    (Promoted.guard_pos (f.res hB (pt_sound _) gr) sr)
  exact ⟨hs,f,p,v.1,v.2⟩

/-- The lower endpoint of a base-value enclosure is a lower bound at any interior marker. -/
theorem known_base {d : Cert} {B : Num} (hB : Holds B (baseValue actual.point.2.1))
    (hs : d.real ∈ Ioo 0 actual.marker) (e : d.m = B.cell.lo) :
    at31 d.m ≤ markerValue actual.point.2.1 d.real := by
  have b : Bound B.cell (baseValue actual.point.2.1) := hB
  rw [e]
  exact ((div_le_iff₀ (Compact.Cell.pos 31)).mpr b.mem.1).trans
    (actual.cert.turn.value_strip (Ioo_subset_Icc_self hs)).1

/-- Later starts come from the chord of two earlier markers. -/
theorem known_chord {a b d : Cert} (ha : a.Good) (hb : b.Good) (hs : d.real ∈ Ioo 0 actual.marker)
    (ok : chord a b d = true) : at31 d.m ≤ markerValue actual.point.2.1 d.real := by
  simp only [chord,decide_eq_true_eq] at ok
  obtain ⟨ab,bd,e⟩ := ok
  have ab' : (a.k:ℝ) < b.k := Int.cast_lt.mpr ab
  have bd' : (b.k:ℝ) < d.k := Int.cast_lt.mpr bd
  have e' : (d.m:ℝ)*(b.k-a.k) ≤ b.l*(d.k-a.k)-a.r*(d.k-b.k) := by exact_mod_cast e
  refine secant_below actual.cert.turn.value_K.cv (Ioo_subset_Icc_self ha.inside)
    (Ioo_subset_Icc_self hs) (div_lt_div_of_pos_right ab' (by norm_num))
    (div_lt_div_of_pos_right bd' (by norm_num)) ha.high.le hb.low.le ?_
  have i := mul_le_mul_of_nonneg_right e'
    (inv_nonneg.mpr (mul_pos (Compact.Cell.pos 31) (show (0:ℝ) < 10000 by norm_num)).le)
  simp only [at31,Cert.real,div_eq_mul_inv]
  rw [mul_inv] at i
  linear_combination i

/-! ## 5. The undepthed divisor at one marker -/

theorem Cert.hull_sound {d : Cert} (g : d.Good) :
    Holds d.hull (markerValue actual.point.2.1 d.real) :=
  ⟨rfl,((div_le_iff₀ (Compact.Cell.pos 31)).mp g.low.le),
    ((le_div_iff₀ (Compact.Cell.pos 31)).mp g.high.le)⟩

/-- The integer cell `D` contains the real `siteDiv none`. Its sign is not used and not claimed. -/
theorem Cert.det_sound {d : Cert} (bot : 1 ≤ baseValue actual.point.2.1) (g : d.Good)
    {Q : Vec Num} {D : Num} (ok : d.detCheck Q D = true) :
    Bound D.cell (siteDiv none actual.point.2.1 d.real) := by
  simp only [Cert.detCheck,Bool.and_eq_true] at ok
  obtain ⟨gs,cq,go,gv,gi,cd⟩ := ok
  have H := cellSound 31
  have F := vecWithin_sound (fullRel H coef_sound time_sound reds_sound.u (Cert.hull_sound g)
    g.facts.last g.facts.whole (Table.solves_sound gs)) cq
  have P := H.vrestore coef_sound.y time_sound g.pure H.vunit
  have b := undepthedRel H time_sound F P g.facts.last
  have r := Promoted.divisorRel H coef_sound b g.facts.red (safeB_iff.mp go) (safeB_iff.mp gv)
    (safeB_iff.mp gi)
  have half : d.real ≤ 1/2 := (g.inside.2.trans marker_half).le
  have e : siteDiv none actual.point.2.1 d.real =
      (frozenBlock none (d.real,actual.point.2.1,
        markerValue actual.point.2.1 d.real)).divisor d.real :=
    actual.cert.turn.divisor_explicit actual.cert.off g.inside half time_domain.2 bot value_top
      none
  rw [e]
  exact within_sound r cd

/-- The same enclosure with the marker and the divisor in its type. -/
def Cert.divCell {d : Cert} (bot : 1 ≤ baseValue actual.point.2.1) (g : d.Good) {Q : Vec Num}
    {D : Num} (ok : d.detCheck Q D = true) {s : ℝ} (e : d.real = s) :
    Signed.DivCell 31 s (.site none) :=
  ⟨D.cell,by
    subst e
    exact Cert.det_sound bot g ok⟩

/-- The 20-digit cell that the slice tables use. -/
def coarse {s : ℝ} {i : Signed.Kind} (D : Signed.DivCell 31 s i) (b : Compact.Cell 20)
    (w : nest20 D.cell b = true) : Signed.DivCell 20 s i := ⟨b,nest20_sound D.sound w⟩

end
end Domino.Motif.Eight.Arith.Det
