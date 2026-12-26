module

public import Growth1324.Lower.Markers.Divisors.ClosedForms

/-! # The unit response and its comparison with zero feedback -/
@[expose] public section
namespace Domino.Motif.Eight
open Weights
noncomputable section

def responseDen (Q Z : Six) (r : ℝ) := 1-Q.empty-r*(chosen.x+Z.empty)

def responseLast (t : ℝ) (Q Z : Six) (r : ℝ) :=
  (t*(Q.empty+r*Z.empty)+(Q.l+r*Z.l))/responseDen Q Z r

def responseVec (t : ℝ) (Q Z : Six) (r : ℝ) : Six :=
  let l := responseLast t Q Z r
  let e := Q.empty+r*Z.empty
  let d := responseDen Q Z r
  ⟨0,0,(Q.val+r*Z.val)/(1-r*chosen.x),l,
    (t*chosen.y*(l+t)*e+(Q.tree+r*Z.tree))/d,
    (t*(l+t)*e+(l+t)*(Q.single+r*Z.single)+(Q.ll+r*Z.ll))/d⟩

def phiAt (s t : ℝ) (Q Z : Six) (r : ℝ) := chosen.J s t (responseVec t Q Z r)

theorem unit_response (m : Block) :
    m.solve zeroSix 1 = responseVec m.t m.Q m.Z m.R.val := by
  simp [Block.solve, Block.empty, Block.single, Block.ke, Block.kj, Block.valPart,
    Block.lastPart, Block.treePart, Block.twoPart, Block.den, Block.valDen, Block.coeff,
    zeroSix, responseVec, responseLast, responseDen]

theorem unit_solve_val {m n : Block} (ht : m.t = n.t) (hq : m.Q = n.Q)
    (hz : m.Z = n.Z) (hr : m.R.val = n.R.val) :
    m.solve zeroSix 1 = n.solve zeroSix 1 := by
  rw [unit_response,unit_response,ht,hq,hz,hr]

def siteQ (t s : ℝ) := (six blueCount chosen.blue s t).scale t
def siteZ (t s : ℝ) := (lastSix s t).scale t
def sitePhi (t s : ℝ) := phiAt s t (siteQ t s) (siteZ t s)

theorem response_some (t s : ℝ) (d : ℕ) :
    siteDiv (some d) t s = redDiv t s - sitePhi t s 0 := by
  rw [siteDiv,Block.divisor,unit_response]
  rfl

theorem response_none (t s : ℝ) :
    siteDiv none t s = redDiv t s - sitePhi t s (t*pureValue s t) := by
  rw [siteDiv,Block.divisor,unit_response]
  rfl

theorem at_promoted_site {t s : ℝ} {d : ℕ} (hz : siteDiv (some d) t s = 0) :
    redDiv t s = sitePhi t s 0 ∧
    siteDiv none t s = sitePhi t s 0 - sitePhi t s (t*pureValue s t) := by
  rw [response_some] at hz
  exact ⟨sub_eq_zero.mp hz, by rw [response_none, sub_eq_zero.mp hz]⟩

structure Six.NN (A : Six) : Prop where
  e : 0 ≤ A.empty
  j : 0 ≤ A.single
  v : 0 ≤ A.val
  l : 0 ≤ A.l
  tr : 0 ≤ A.tree
  ll : 0 ≤ A.ll

def pricedSix (Q Z : Six) := (Q.scale chosen.x).plus Z

theorem J_coeffs_pos {s t : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    0 < chosen.dl s t ∧ 0 < chosen.dt s t ∧ 0 < chosen.dll s t := by
  have a : 0 < chosen.leafExtra s := by
    norm_num [leafExtra,m,y,chosen]
    linarith
  have b : 0 < chosen.dt s t := by
    apply mul_pos ht
    norm_num [treeExtra,c,chosen]
    linarith
  have c' : 0 < chosen.dll s t := by
    apply mul_pos ht
    norm_num [twoExtra,d,chosen]
    linarith
  have y' : 0 < chosen.y := by norm_num [y,chosen]
  exact ⟨add_pos (mul_pos ht a) (mul_pos ht (add_pos (mul_pos y' b) c')),b,c'⟩

def ScaledLE (δ a b : ℝ) := 0 ≤ a ∧ δ*a ≤ b

variable {δ a b c f r : ℝ}

theorem ScaledLE.add (h : ScaledLE δ a b) (k : ScaledLE δ c f) :
    ScaledLE δ (a+c) (b+f) :=
  ⟨add_nonneg h.1 k.1, by rw [mul_add]; exact add_le_add h.2 k.2⟩

theorem ScaledLE.mul (h : ScaledLE δ a b) (hd : 0 < δ) (hc : 0 ≤ c) (hle : c ≤ f) :
    ScaledLE δ (c*a) (f*b) := by
  refine ⟨mul_nonneg hc h.1,?_⟩
  rw [mul_left_comm]
  exact mul_le_mul hle h.2 (mul_nonneg hd.le h.1) (hc.trans hle)

theorem ScaledLE.divide (h : ScaledLE δ a b)
    (hc : 0 < c) (hf : 0 < f) (hle : f ≤ δ*c) :
    0 ≤ a/c ∧ a/c ≤ b/f := by
  refine ⟨div_nonneg h.1 hc.le,(div_le_div_iff₀ hc hf).2 ?_⟩
  calc
    _ ≤ a*(δ*c) := mul_le_mul_of_nonneg_left hle h.1
    _ = δ*a*c := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h.2 hc.le

theorem scaled_coord (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ chosen.x*a+b) :
    ScaledLE (1-r*chosen.x) a (a+r*b) :=
  ⟨ha,by linarith only [mul_nonneg hr hb]⟩

theorem unit_response_mono {s t : ℝ} {Q Z : Six}
    (ht : 0 < t) (hs : 0 ≤ s) (hq : Q.NN) (hz : (pricedSix Q Z).NN)
    (hr : 0 ≤ r) (hd : 0 < 1-r*chosen.x) (he : 0 < 1-Q.empty)
    (hf : 0 < responseDen Q Z r) :
    Q.val ≤ phiAt s t Q Z 0 ∧
    phiAt s t Q Z 0 + r*(pricedSix Q Z).val/(1-r*chosen.x) ≤ phiAt s t Q Z r := by
  have dle : responseDen Q Z r ≤ (1-r*chosen.x)*(1-Q.empty) := by
    have z : 0 ≤ chosen.x*Q.empty+Z.empty := hz.e
    unfold responseDen
    linarith only [mul_nonneg hr z]
  have e := scaled_coord (b := Z.empty) hr hq.e hz.e
  have j := scaled_coord (b := Z.single) hr hq.j hz.j
  have ln := (e.mul hd ht.le le_rfl).add (scaled_coord (b := Z.l) hr hq.l hz.l)
  have l : 0 ≤ responseLast t Q Z 0 ∧ responseLast t Q Z 0 ≤ responseLast t Q Z r := by
    simpa only [responseLast,responseDen,zero_mul,add_zero,sub_zero] using ln.divide he hf dle
  have l0 := add_nonneg l.1 ht.le
  have ll := add_le_add l.2 (le_refl t)
  have ty := mul_pos ht (show 0 < chosen.y by norm_num [y,chosen])
  have tr := ((e.mul hd (mul_nonneg ty.le l0) (mul_le_mul_of_nonneg_left ll ty.le)).add
    (scaled_coord (b := Z.tree) hr hq.tr hz.tr)).divide he hf dle
  have two := (((e.mul hd (mul_nonneg ht.le l0) (mul_le_mul_of_nonneg_left ll ht.le)).add
    (j.mul hd l0 ll)).add (scaled_coord (b := Z.ll) hr hq.ll hz.ll)).divide he hf dle
  have val : (Q.val+r*Z.val)/(1-r*chosen.x) =
      Q.val + r*(pricedSix Q Z).val/(1-r*chosen.x) := by
    change _ = Q.val + r*(chosen.x*Q.val+Z.val)/(1-r*chosen.x)
    field_simp
    ring
  obtain ⟨dl,dt,dll⟩ := J_coeffs_pos ht hs
  have d0 : responseDen Q Z 0 = 1-Q.empty := by simp [responseDen]
  simp only [phiAt,J,responseVec,zero_mul,sub_zero,add_zero,div_one,d0,val]
  constructor
  · linarith only [mul_nonneg dl.le l.1,mul_nonneg dt.le tr.1,mul_nonneg dll.le two.1]
  · linarith only [mul_le_mul_of_nonneg_left l.2 dl.le,mul_le_mul_of_nonneg_left tr.2 dt.le,
      mul_le_mul_of_nonneg_left two.2 dll.le]

end
end Domino.Motif.Eight
