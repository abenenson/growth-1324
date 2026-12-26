module

public import Growth1324.Lower.Analytic.Turn.Station.OrderedPoints
public import Growth1324.Lower.Analytic.Turn.Grid.DirectionalSlots

/-! # Directed decimal operations at a common precision -/
@[expose] public section
namespace Domino.Motif.Eight.Compact
open Saddle
set_option maxHeartbeats 400000
set_option maxRecDepth 2048

def scale (p : ℕ) : ℤ := 10^p

structure Cell (p : ℕ) where
  lo : ℤ
  hi : ℤ
  ok : Bool
  deriving DecidableEq

namespace Cell
variable {p : ℕ}

def constant (i : ℤ) : Cell p := ⟨i,i,true⟩
def zero : Cell p := constant 0
def one : Cell p := constant (scale p)

def plus (x y : Cell p) : Cell p := ⟨x.lo+y.lo,x.hi+y.hi,x.ok && y.ok⟩
def neg (x : Cell p) : Cell p := ⟨-x.hi,-x.lo,x.ok⟩

def times (x y : Cell p) : Cell p :=
  let a := x.lo*y.lo
  let b := x.lo*y.hi
  let c := x.hi*y.lo
  let d := x.hi*y.hi
  ⟨min (min a b) (min c d) / (scale p), -(-max (max a b) (max c d) / (scale p)),x.ok && y.ok⟩

def divide (x y : Cell p) : Cell p :=
  ⟨min (x.lo*(scale p)/y.lo) (x.lo*(scale p)/y.hi), -min (-x.hi*(scale p)/y.lo) (-x.hi*(scale p)/y.hi),
    x.ok && y.ok && decide (0 < y.lo)⟩

def radical (x : Cell p) (l h : ℤ) : Cell p :=
  ⟨l,h,x.ok && decide (0 < l ∧ 0 < h ∧ l*l ≤ x.lo*(scale p) ∧ x.hi*(scale p) ≤ h*h)⟩

instance : Add (Cell p) := ⟨plus⟩
instance : Neg (Cell p) := ⟨neg⟩
instance : Sub (Cell p) := ⟨fun x y ↦ x + -y⟩
instance : Mul (Cell p) := ⟨times⟩
instance : Div (Cell p) := ⟨divide⟩

noncomputable section
/-- Bounds interpreted over the reals. -/
def Holds (x : Cell p) (a : ℝ) := (x.lo:ℝ) ≤ a*(scale p) ∧ a*(scale p) ≤ x.hi

theorem pos (p : ℕ) : (0:ℝ) < (scale p) := by
  unfold scale
  positivity

open Box (floor_le ceil_ge)

variable {x y : Cell p} {a b : ℝ}

theorem Holds.pos (h : x.Holds a) (hl : 0 < x.lo) : 0 < a := by
  have : (0:ℝ) < x.lo := by exact_mod_cast hl
  exact pos_of_mul_pos_left (this.trans_le h.1) (Cell.pos p).le

theorem Holds.add (h : x.Holds a) (k : y.Holds b) : (x+y).Holds (a+b) := by
  change (plus x y).Holds _
  simp only [Holds,plus,Int.cast_add,add_mul]
  exact ⟨add_le_add h.1 k.1,add_le_add h.2 k.2⟩

theorem Holds.neg (h : x.Holds a) : (-x).Holds (-a) := by
  change (Cell.neg x).Holds _
  simp only [Holds,Cell.neg,Int.cast_neg,neg_mul,neg_le_neg_iff]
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
  have hp : 0 < (scale p) := by unfold scale; positivity
  let l := min (min (x.lo*y.lo) (x.lo*y.hi)) (min (x.hi*y.lo) (x.hi*y.hi))
  let u := max (max (x.lo*y.lo) (x.lo*y.hi)) (max (x.hi*y.lo) (x.hi*y.hi))
  have left := line k.1 k.2 x.lo
  have right := line k.1 k.2 x.hi
  have outer := line h.1 h.2 (b*(scale p))
  rw [mul_comm _ (x.lo:ℝ),mul_comm _ (x.hi:ℝ),mul_comm _ (a*(scale p))] at outer
  have H : (l:ℝ) ≤ a*b*(scale p)*(scale p) ∧ a*b*(scale p)*(scale p) ≤ (u:ℝ) := by
    unfold l u
    push_cast
    rw [show a*b*(scale p)*(scale p) = a*(scale p)*(b*(scale p)) by ring]
    exact ⟨(min_le_min left.1 right.1).trans outer.1,
      outer.2.trans (max_le_max left.2 right.2)⟩
  exact ⟨le_of_mul_le_mul_right ((floor_le l (scale p) hp).trans H.1) (Cell.pos p),
    le_of_mul_le_mul_right (H.2.trans (ceil_ge u (scale p) hp)) (Cell.pos p)⟩

/-- Validate a proposed radical by integer multiplication. -/
theorem Holds.radical (h : x.Holds a) {l u : ℤ} (ok : (x.radical l u).ok = true) :
    0 < a ∧ (x.radical l u).Holds (Real.sqrt a) := by
  simp only [Cell.radical,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,hl,hu,hl',hu'⟩ := ok
  have hll : (l:ℝ)*l ≤ x.lo*(scale p) := by exact_mod_cast hl'
  have huu : (x.hi:ℝ)*(scale p) ≤ u*u := by exact_mod_cast hu'
  have pl : (0:ℝ) < l := by exact_mod_cast hl
  have pu : (0:ℝ) < u := by exact_mod_cast hu
  have low := hll.trans (mul_le_mul_of_nonneg_right h.1 (Cell.pos p).le)
  have high := (mul_le_mul_of_nonneg_right h.2 (Cell.pos p).le).trans huu
  have hp := (mul_pos pl pl).trans_le low
  have ha := pos_of_mul_pos_left (pos_of_mul_pos_left hp (Cell.pos p).le) (Cell.pos p).le
  have sq : a*(scale p)*(scale p) = (Real.sqrt a*(scale p))*(Real.sqrt a*(scale p)) := by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt ha.le,mul_assoc]
  rw [sq] at low high
  have hs := mul_pos (Real.sqrt_pos.mpr ha) (Cell.pos p)
  refine ⟨ha,?_,?_⟩
  · change (l:ℝ) ≤ Real.sqrt a*(scale p)
    nlinarith only [hs,low]
  change Real.sqrt a*(scale p) ≤ u
  nlinarith only [pu,high]

theorem Holds.divLower (h : x.Holds a) (k : y.Holds b) (l : 0 < y.lo) :
    ((x.divide y).lo:ℝ) ≤ a/b*(scale p) := by
  have hp := k.pos l
  have u : 0 < y.hi := by exact_mod_cast (mul_pos hp (Cell.pos p)).trans_le k.2
  let q := (x.divide y).lo
  have e : (q:ℝ)*(b*(scale p)) ≤ (x.lo:ℝ)*(scale p) := by
    rcases le_total 0 (q:ℝ) with v|v
    · refine (mul_le_mul_of_nonneg_left k.2 v).trans ?_
      have j : q ≤ x.lo*(scale p)/y.hi := min_le_right _ _
      exact_mod_cast (mul_le_mul_of_nonneg_right j u.le).trans
        (Int.ediv_mul_le _ u.ne')
    refine (mul_le_mul_of_nonpos_left k.1 v).trans ?_
    have j : q ≤ x.lo*(scale p)/y.lo := min_le_left _ _
    exact_mod_cast (mul_le_mul_of_nonneg_right j l.le).trans
      (Int.ediv_mul_le _ l.ne')
  apply le_of_mul_le_mul_right _ (mul_pos hp (Cell.pos p))
  exact e.trans ((mul_le_mul_of_nonneg_right h.1 (Cell.pos p).le).trans
    (by apply le_of_eq; field_simp))

theorem Holds.divPositive (h : x.Holds a) (k : y.Holds b) (l : 0 < y.lo) :
    (x.divide y).Holds (a/b) := by
  refine ⟨h.divLower k l,?_⟩
  have e := h.neg.divLower k l
  rw [neg_div,neg_mul] at e
  change _ ≤ ((-((-x).divide y).lo:ℤ):ℝ)
  rw [Int.cast_neg]
  linarith only [e]

end
end Cell

end Domino.Motif.Eight.Compact
