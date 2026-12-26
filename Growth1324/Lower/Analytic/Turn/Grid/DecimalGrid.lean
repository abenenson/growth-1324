module

public import Growth1324.Lower.Analytic.Turn.Grid.SignedInterval

/-! # A signed decimal grid with checked roots and directed division -/
@[expose] public section
namespace Domino.Motif.Eight.Pilot
open Saddle
set_option maxHeartbeats 400000
set_option maxRecDepth 2048

/-- Bounds in units of 10⁻⁶⁰. -/
structure Grid where
  lo : ℤ
  hi : ℤ
  ok : Bool := true

namespace Grid
def S : ℤ := 10^60

def constant (i : ℤ) : Grid := ⟨i,i,true⟩
def zero := constant 0
def one := constant S

def plus (x y : Grid) : Grid := ⟨x.lo+y.lo,x.hi+y.hi,x.ok && y.ok⟩
def neg (x : Grid) : Grid := ⟨-x.hi,-x.lo,x.ok⟩

def times (x y : Grid) : Grid :=
  let a := x.lo*y.lo
  let b := x.lo*y.hi
  let c := x.hi*y.lo
  let d := x.hi*y.hi
  ⟨min (min a b) (min c d) / S, -(-max (max a b) (max c d) / S),x.ok && y.ok⟩

def positiveDiv (x y : Grid) : Grid :=
  ⟨min (x.lo*S/y.lo) (x.lo*S/y.hi), -min (-x.hi*S/y.lo) (-x.hi*S/y.hi),
    x.ok && y.ok && decide (0 < y.lo)⟩

def radical (x : Grid) (l h : ℤ) : Grid :=
  ⟨l,h,x.ok && decide (0 < l ∧ 0 < h ∧ l*l ≤ x.lo*S ∧ x.hi*S ≤ h*h)⟩

instance : Add Grid := ⟨plus⟩
instance : Neg Grid := ⟨neg⟩
instance : Sub Grid := ⟨fun x y ↦ x + -y⟩
instance : Mul Grid := ⟨times⟩
instance : Div Grid := ⟨fun x y ↦ if y.hi < 0 then positiveDiv (-x) (-y) else positiveDiv x y⟩

noncomputable section
/-- Bounds interpreted over the reals. -/
def Holds (x : Grid) (a : ℝ) := (x.lo:ℝ) ≤ a*S ∧ a*S ≤ x.hi

theorem pos : (0:ℝ) < S := by norm_num [S]

open Box (floor_le ceil_ge)

variable {x y : Grid} {a b : ℝ}

theorem Holds.pos (h : x.Holds a) (hl : 0 < x.lo) : 0 < a := by
  have : (0:ℝ) < x.lo := by exact_mod_cast hl
  exact pos_of_mul_pos_left (this.trans_le h.1) Grid.pos.le

theorem Holds.add (h : x.Holds a) (k : y.Holds b) : (x+y).Holds (a+b) := by
  change (plus x y).Holds _
  simp only [Holds,plus,Int.cast_add,add_mul]
  exact ⟨add_le_add h.1 k.1,add_le_add h.2 k.2⟩

theorem Holds.neg (h : x.Holds a) : (-x).Holds (-a) := by
  change (Grid.neg x).Holds _
  simp only [Holds,Grid.neg,Int.cast_neg,neg_mul,neg_le_neg_iff]
  exact ⟨h.2,h.1⟩

theorem Holds.sub (h : x.Holds a) (k : y.Holds b) : (x-y).Holds (a-b) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

private theorem line {l h v : ℝ} (hl : l ≤ v) (hh : v ≤ h) (c : ℝ) :
    min (c*l) (c*h) ≤ c*v ∧ c*v ≤ max (c*l) (c*h) := by
  rcases le_total 0 c with hc|hc
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hl hc),
      le_max_of_le_right (mul_le_mul_of_nonneg_left hh hc)⟩
  exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hh hc),
    le_max_of_le_left (mul_le_mul_of_nonpos_left hl hc)⟩

theorem Holds.mul (h : x.Holds a) (k : y.Holds b) : (x*y).Holds (a*b) := by
  have hp : 0 < S := by decide
  let l := min (min (x.lo*y.lo) (x.lo*y.hi)) (min (x.hi*y.lo) (x.hi*y.hi))
  let u := max (max (x.lo*y.lo) (x.lo*y.hi)) (max (x.hi*y.lo) (x.hi*y.hi))
  have left := line k.1 k.2 x.lo
  have right := line k.1 k.2 x.hi
  have outer := line h.1 h.2 (b*S)
  rw [mul_comm _ (x.lo:ℝ),mul_comm _ (x.hi:ℝ),mul_comm _ (a*S)] at outer
  have H : (l:ℝ) ≤ a*b*S*S ∧ a*b*S*S ≤ (u:ℝ) := by
    unfold l u
    push_cast
    rw [show a*b*S*S = a*S*(b*S) by ring]
    exact ⟨(min_le_min left.1 right.1).trans outer.1,
      outer.2.trans (max_le_max left.2 right.2)⟩
  exact ⟨le_of_mul_le_mul_right ((floor_le l S hp).trans H.1) Grid.pos,
    le_of_mul_le_mul_right (H.2.trans (ceil_ge u S hp)) Grid.pos⟩

/-- Validate a proposed radical by integer multiplication. -/
theorem Holds.radical (h : x.Holds a) {l u : ℤ} (ok : (x.radical l u).ok = true) :
    0 < a ∧ (x.radical l u).Holds (Real.sqrt a) := by
  simp only [Grid.radical,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,hl,hu,hl',hu'⟩ := ok
  have hll : (l:ℝ)*l ≤ x.lo*S := by exact_mod_cast hl'
  have huu : (x.hi:ℝ)*S ≤ u*u := by exact_mod_cast hu'
  have pl : (0:ℝ) < l := by exact_mod_cast hl
  have pu : (0:ℝ) < u := by exact_mod_cast hu
  have low := hll.trans (mul_le_mul_of_nonneg_right h.1 Grid.pos.le)
  have high := (mul_le_mul_of_nonneg_right h.2 Grid.pos.le).trans huu
  have hp := (mul_pos pl pl).trans_le low
  have ha := pos_of_mul_pos_left (pos_of_mul_pos_left hp Grid.pos.le) Grid.pos.le
  have sq : a*S*S = (Real.sqrt a*S)*(Real.sqrt a*S) := by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt ha.le,mul_assoc]
  rw [sq] at low high
  have hs := mul_pos (Real.sqrt_pos.mpr ha) Grid.pos
  refine ⟨ha,?_,?_⟩
  · change (l:ℝ) ≤ Real.sqrt a*S
    nlinarith only [hs,low]
  change Real.sqrt a*S ≤ u
  nlinarith only [pu,high]

theorem Holds.ne (h : x.Holds a) (h0 : 0 < x.lo ∨ x.hi < 0) : a ≠ 0 := by
  rcases h0 with hp|hn
  · exact (h.pos hp).ne'
  have hm : (x.hi:ℝ) < 0 := by exact_mod_cast hn
  rintro rfl
  simpa using h.2.trans_lt hm

theorem Holds.divLower (h : x.Holds a) (k : y.Holds b) (l : 0 < y.lo) :
    ((x.positiveDiv y).lo:ℝ) ≤ a/b*S := by
  have hp := k.pos l
  have u : 0 < y.hi := by exact_mod_cast (mul_pos hp Grid.pos).trans_le k.2
  let q := (x.positiveDiv y).lo
  have e : (q:ℝ)*(b*S) ≤ (x.lo:ℝ)*S := by
    rcases le_total 0 (q:ℝ) with v|v
    · refine (mul_le_mul_of_nonneg_left k.2 v).trans ?_
      have j : q ≤ x.lo*S/y.hi := min_le_right _ _
      exact_mod_cast (mul_le_mul_of_nonneg_right j u.le).trans
        (Int.ediv_mul_le _ u.ne')
    refine (mul_le_mul_of_nonpos_left k.1 v).trans ?_
    have j : q ≤ x.lo*S/y.lo := min_le_left _ _
    exact_mod_cast (mul_le_mul_of_nonneg_right j l.le).trans
      (Int.ediv_mul_le _ l.ne')
  apply le_of_mul_le_mul_right _ (mul_pos hp Grid.pos)
  exact e.trans ((mul_le_mul_of_nonneg_right h.1 Grid.pos.le).trans
    (by apply le_of_eq; field_simp))

theorem Holds.divPositive (h : x.Holds a) (k : y.Holds b) (l : 0 < y.lo) :
    (x.positiveDiv y).Holds (a/b) := by
  refine ⟨h.divLower k l,?_⟩
  have e := h.neg.divLower k l
  rw [neg_div,neg_mul] at e
  change _ ≤ ((-((-x).positiveDiv y).lo:ℤ):ℝ)
  rw [Int.cast_neg]
  linarith only [e]

theorem Holds.divide (h : x.Holds a) (k : y.Holds b)
    (v : (x/y).ok = true) : (x/y).Holds (a/b) := by
  by_cases p : y.hi < 0
  · rw [show x/y = positiveDiv (-x) (-y) by change (if y.hi < 0 then positiveDiv (-x) (-y) else positiveDiv x y) = _; simp [p]]
    rw [← neg_div_neg_eq a b]
    exact h.neg.divPositive k.neg (neg_pos.mpr p)
  have e : x/y = positiveDiv x y := by change (if y.hi < 0 then positiveDiv (-x) (-y) else positiveDiv x y) = _; simp [p]
  rw [e] at v ⊢
  exact h.divPositive k (of_decide_eq_true (Bool.and_eq_true_iff.mp v).2)

end
end Grid


end Domino.Motif.Eight.Pilot
