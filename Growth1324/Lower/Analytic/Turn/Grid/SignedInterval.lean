module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Signed fixed-point intervals for the critical equations

The scale is independent of the forest weights. Each operation carries
a validity bit. Reciprocals require a positive denominator, and an
explicit square-root bracket is verified by squared endpoints.
-/
@[expose] public section
namespace Domino.Saddle

/-- Bounds in units of 10⁻¹². -/
structure Box where
  lo : ℤ
  hi : ℤ
  ok : Bool := true

namespace Box
def S : ℤ := 1000000000000

def constant (i : ℤ) : Box := ⟨i,i,true⟩
def zero := constant 0
def one := constant S

def plus (x y : Box) : Box := ⟨x.lo+y.lo,x.hi+y.hi,x.ok && y.ok⟩
def neg (x : Box) : Box := ⟨-x.hi,-x.lo,x.ok⟩

def times (x y : Box) : Box :=
  let a := x.lo*y.lo
  let b := x.lo*y.hi
  let c := x.hi*y.lo
  let d := x.hi*y.hi
  ⟨min (min a b) (min c d) / S, -(-max (max a b) (max c d) / S),x.ok && y.ok⟩

def recip (x : Box) : Box :=
  ⟨S*S / x.hi, -(-(S*S) / x.lo),x.ok && decide (0 < x.lo)⟩

def radical (x : Box) (l h : ℤ) : Box :=
  ⟨l,h,x.ok && decide (0 < l ∧ 0 < h ∧ l*l ≤ x.lo*S ∧ x.hi*S ≤ h*h)⟩

instance : Add Box := ⟨plus⟩
instance : Neg Box := ⟨neg⟩
instance : Sub Box := ⟨fun x y ↦ x + -y⟩
instance : Mul Box := ⟨times⟩
instance : Div Box := ⟨fun x y ↦ x*y.recip⟩

noncomputable section
/-- Bounds interpreted over the reals. -/
def Holds (x : Box) (a : ℝ) := (x.lo:ℝ) ≤ a*S ∧ a*S ≤ x.hi

theorem pos : (0:ℝ) < S := by norm_num [S]

theorem floor_le (m n : ℤ) (hn : 0 < n) : ((m/n:ℤ):ℝ)*n ≤ m := by
  exact_mod_cast Int.ediv_mul_le m hn.ne'

theorem ceil_ge (m n : ℤ) (hn : 0 < n) : (m:ℝ) ≤ ((-(-m/n):ℤ):ℝ)*n := by
  have := floor_le (-m) n hn
  push_cast at *
  linarith

variable {x y : Box} {a b : ℝ}

theorem Holds.pos (h : x.Holds a) (hl : 0 < x.lo) : 0 < a := by
  have : (0:ℝ) < x.lo := by exact_mod_cast hl
  exact pos_of_mul_pos_left (this.trans_le h.1) Box.pos.le

theorem Holds.add (h : x.Holds a) (k : y.Holds b) : (x+y).Holds (a+b) := by
  change (plus x y).Holds _
  simp only [Holds,plus,Int.cast_add,add_mul]
  exact ⟨add_le_add h.1 k.1,add_le_add h.2 k.2⟩

theorem Holds.neg (h : x.Holds a) : (-x).Holds (-a) := by
  change (Box.neg x).Holds _
  simp only [Holds,Box.neg,Int.cast_neg,neg_mul,neg_le_neg_iff]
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
  exact ⟨le_of_mul_le_mul_right ((floor_le l S hp).trans H.1) Box.pos,
    le_of_mul_le_mul_right (H.2.trans (ceil_ge u S hp)) Box.pos⟩

theorem Holds.recip (h : x.Holds a) (hl : 0 < x.lo) : x.recip.Holds a⁻¹ := by
  have ha := h.pos hl
  have hh : 0 < x.hi := by
    exact_mod_cast (mul_pos ha Box.pos).trans_le h.2
  have eq : a⁻¹ * S * (a*S) = (S:ℝ)*S := by field_simp
  have l := floor_le (S*S) x.hi hh
  have u := ceil_ge (S*S) x.lo hl
  rw [Int.cast_mul] at l u
  constructor
  · exact le_of_mul_le_mul_right
      (l.trans (eq.ge.trans (mul_le_mul_of_nonneg_left h.2
        (mul_pos (inv_pos.mpr ha) Box.pos).le))) (by exact_mod_cast hh)
  exact le_of_mul_le_mul_right
    ((mul_le_mul_of_nonneg_left h.1 (mul_pos (inv_pos.mpr ha) Box.pos).le).trans
      (eq.le.trans u)) (by exact_mod_cast hl)

theorem Holds.div (h : x.Holds a) (k : y.Holds b) (hl : 0 < y.lo) :
    (x/y).Holds (a/b) := by
  rw [div_eq_mul_inv]
  exact h.mul (k.recip hl)

/-- Validate a proposed radical by integer multiplication. -/
theorem Holds.radical (h : x.Holds a) {l u : ℤ} (ok : (x.radical l u).ok = true) :
    0 < a ∧ (x.radical l u).Holds (Real.sqrt a) := by
  simp only [Box.radical,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,hl,hu,hl',hu'⟩ := ok
  have hll : (l:ℝ)*l ≤ x.lo*S := by exact_mod_cast hl'
  have huu : (x.hi:ℝ)*S ≤ u*u := by exact_mod_cast hu'
  have pl : (0:ℝ) < l := by exact_mod_cast hl
  have pu : (0:ℝ) < u := by exact_mod_cast hu
  have low := hll.trans (mul_le_mul_of_nonneg_right h.1 Box.pos.le)
  have high := (mul_le_mul_of_nonneg_right h.2 Box.pos.le).trans huu
  have hp := (mul_pos pl pl).trans_le low
  have ha := pos_of_mul_pos_left (pos_of_mul_pos_left hp Box.pos.le) Box.pos.le
  have sq : a*S*S = (Real.sqrt a*S)*(Real.sqrt a*S) := by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt ha.le,mul_assoc]
  rw [sq] at low high
  have hs := mul_pos (Real.sqrt_pos.mpr ha) Box.pos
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

end
end Box
end Domino.Saddle
