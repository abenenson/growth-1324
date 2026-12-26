module

public import Growth1324.Lower.Finite.Sites.Replay.LinearWords

/-! # One word for eighty sites

One word belongs to one label or to one source. It has a lane of 192 bits for each site.

* In a bill word the bits 0 to 103 of a lane are the lower bill, in two parts of 52 bits. The bits 104 to 155 are
  the difference between the upper and the lower bill. The others are zero.
* In a discount word the bits 0 to 103 are the discount and the others are zero.

`low` and `high` cut the parts out as forms, so the test of a page and a reader at one site see the same number:
`read_low` and `read_high` say which. `billWord` and `feeWord` are tests of a stored word. They refuse a bit above
the layout and a lane that holds nothing.

A `Bank` is a tree of such words. `Bank.holds` proves in one pass that exactly the words of a range are there. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.SiteWords
open PackedSite
noncomputable section

/-! ## Parts of a lane -/

theorem digit_bit (x i b : ℕ) : (digit x i).testBit b = (decide (b < 192) && x.testBit (192*i+b)) := by
  rw [digit,radix,← pow_mul,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,Nat.add_comm b]

/-- For `s + m ≤ 192`, move bits `s, …, s+m-1` of each of the 80 lanes to its start. -/
def slice (z s m : ℕ) : ℕ := Nat.land (Nat.shiftRight z s) (D4Pack.rep (2^m-1))

theorem digit_slice {z s m i : ℕ} (hi : i < 80) (hm : s+m ≤ 192) :
    digit (slice z s m) i = digit z i / 2^s % 2^m := by
  refine Nat.eq_of_testBit_eq fun b ↦ ?_
  have small : 2^m-1 < radix :=
    (Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos).trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have r := congrArg (Nat.testBit · b) (digit_rep small hi)
  simp only [digit_bit,Nat.testBit_two_pow_sub_one] at r
  rw [digit_bit,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,digit_bit]
  change (decide (b < 192) && ((z >>> s) &&& D4Pack.rep (2^m-1)).testBit (192*i+b)) = _
  rw [Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_left_comm,r,show s+(192*i+b) = 192*i+(b+s) by omega]
  by_cases c : b < m
  · simp [c,show b+s < 192 by omega]
  · simp [c]

/-- The first 104 bits of a lane, in two parts. -/
def low (z : ℕ) : Form := .plus (.word (slice z 0 52)) (.times (.word (slice z 52 52)) (2^52))

/-- The lower number of a lane and its difference. -/
def high (z : ℕ) : Form := .plus (low z) (.word (slice z 104 52))

theorem read_low (a : Fin 80) (z : ℕ) : Form.read a (low z) = ((digit z a.val % 2^104 : ℕ) : ℤ) := by
  change ((digit (slice z 0 52) a.val+digit (slice z 52 52) a.val*2^52 : ℕ) : ℤ) = _
  rw [digit_slice a.isLt (by decide),digit_slice a.isLt (by decide),pow_zero,Nat.div_one,
    show 2^104 = 2^52*2^52 by decide,Nat.mod_mul,Nat.mul_comm (2^52) (_ % _)]

theorem read_high (a : Fin 80) (z : ℕ) :
    Form.read a (high z) = Form.read a (low z)+((digit z a.val / 2^104 % 2^52 : ℕ) : ℤ) := by
  rw [← digit_slice a.isLt (by decide)]
  exact Nat.cast_add _ _

/-! ## Tests of a stored word -/

/-- No bit at `m` or above in any lane, none past the last lane, and no lane whose first 104 bits are zero. -/
def wordOk (m z : ℕ) : Bool :=
  Nat.blt z (2^15360) && (Nat.beq (slice z 0 m) z && Form.le (.scalar 1) (low z))

def billWord : ℕ → Bool := wordOk 156
def feeWord : ℕ → Bool := wordOk 104

/-- What the test of a bill word proves for one site. -/
structure BillLane (z : ℕ) (a : Fin 80) : Prop where
  parts : digit (slice z 0 52) a.val < 2^52 ∧ digit (slice z 52 52) a.val < 2^52 ∧
    digit (slice z 104 52) a.val < 2^52
  clear : digit z a.val / 2^156 = 0
  lower : Form.read a (low z) = ((digit z a.val % 2^104 : ℕ) : ℤ)
  upper : Form.read a (high z) = Form.read a (low z)+((digit z a.val / 2^104 : ℕ) : ℤ)
  stored : 0 < Form.read a (low z)

/-- What the test of a discount word proves for one site. -/
structure FeeLane (z : ℕ) (a : Fin 80) : Prop where
  parts : digit (slice z 0 52) a.val < 2^52 ∧ digit (slice z 52 52) a.val < 2^52
  clear : digit z a.val / 2^104 = 0
  value : Form.read a (low z) = ((digit z a.val : ℕ) : ℤ)
  stored : 0 < Form.read a (low z)

theorem wordOk_lane {m z : ℕ} (hm : m ≤ 192) (h : wordOk m z = true) (a : Fin 80) :
    digit z a.val < 2^m ∧ 0 < Form.read a (low z) := by
  rw [wordOk,Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq] at h
  have e := digit_slice (z := z) (s := 0) (m := m) a.isLt (by omega)
  rw [h.2.1,pow_zero,Nat.div_one] at e
  exact ⟨e ▸ Nat.mod_lt _ (Nat.two_pow_pos m),Int.lt_iff_add_one_le.mpr (Form.le_sound h.2.2 a)⟩

theorem slice_lt (z s : ℕ) (hs : s+52 ≤ 192) (a : Fin 80) : digit (slice z s 52) a.val < 2^52 := by
  rw [digit_slice a.isLt hs]
  exact Nat.mod_lt _ (Nat.two_pow_pos 52)

theorem billWord_lane {z : ℕ} (h : billWord z = true) (a : Fin 80) : BillLane z a := by
  obtain ⟨lt,pos⟩ := wordOk_lane (by decide) h a
  refine ⟨⟨slice_lt z 0 (by decide) a,slice_lt z 52 (by decide) a,slice_lt z 104 (by decide) a⟩,
    Nat.div_eq_of_lt lt,read_low a z,?_,pos⟩
  rw [read_high,Nat.mod_eq_of_lt]
  exact Nat.div_lt_of_lt_mul (lt.trans_eq (by decide))

theorem feeWord_lane {z : ℕ} (h : feeWord z = true) (a : Fin 80) : FeeLane z a := by
  obtain ⟨lt,pos⟩ := wordOk_lane (by decide) h a
  refine ⟨⟨slice_lt z 0 (by decide) a,slice_lt z 52 (by decide) a⟩,Nat.div_eq_of_lt lt,?_,pos⟩
  rw [read_low,Nat.mod_eq_of_lt lt]

/-! ## Banks -/

/-- Words by number. The pivot is the last number on the left side. -/
inductive Bank where
  | leaf (key word : ℕ)
  | fork (pivot : ℕ) (left right : Bank)

namespace Bank

def get : Bank → ℕ → Option ℕ
  | leaf k w, i => bif Nat.beq i k then some w else none
  | fork p l r, i => bif Nat.ble i p then l.get i else r.get i

/-- The numbers are exactly `a, …, b-1`, each once, and every word passes. -/
def holds (ok : ℕ → Bool) : Bank → ℕ → ℕ → Bool
  | leaf k w, a, b => Nat.beq k a && (Nat.beq b (a+1) && ok w)
  | fork p l r, a, b => l.holds ok a (p+1) && r.holds ok (p+1) b

variable {ok : ℕ → Bool}

theorem holds_le {t : Bank} {a b : ℕ} (h : t.holds ok a b = true) : a < b := by
  induction t generalizing a b with
  | leaf k w =>
    simp only [holds,Bool.and_eq_true,Nat.beq_eq] at h
    omega
  | fork p l r hl hr =>
    rw [holds,Bool.and_eq_true] at h
    exact (hl h.1).trans (hr h.2)

/-- **A word of the range is there and passes.** -/
theorem holds_get {t : Bank} {a b : ℕ} (h : t.holds ok a b = true) {i : ℕ} (lo : a ≤ i) (hi : i < b) :
    ∃ w, t.get i = some w ∧ ok w = true := by
  induction t generalizing a b with
  | leaf k w =>
    simp only [holds,Bool.and_eq_true,Nat.beq_eq] at h
    obtain rfl : i = k := by omega
    exact ⟨w,by simp [get],h.2.2⟩
  | fork p l r hl hr =>
    rw [holds,Bool.and_eq_true] at h
    rw [get]
    by_cases c : i ≤ p
    · rw [Nat.ble_eq.mpr c]
      exact hl h.1 lo (by omega)
    · rw [Bool.eq_false_iff.mpr fun e ↦ c (Nat.ble_eq.mp e)]
      exact hr h.2 (by omega) hi

/-- Outside of the range there is nothing. -/
theorem holds_none {t : Bank} {a b : ℕ} (h : t.holds ok a b = true) {i : ℕ} (out : i < a ∨ b ≤ i) :
    t.get i = none := by
  induction t generalizing a b with
  | leaf k w =>
    simp only [holds,Bool.and_eq_true,Nat.beq_eq] at h
    have ne : Nat.beq i k = false := Bool.eq_false_iff.mpr fun e ↦ by
      have := Nat.eq_of_beq_eq_true e
      omega
    rw [get,ne]
    rfl
  | fork p l r hl hr =>
    rw [holds,Bool.and_eq_true] at h
    have x := holds_le h.1
    have y := holds_le h.2
    rw [get]
    by_cases c : i ≤ p
    · rw [Nat.ble_eq.mpr c]
      exact hl h.1 (by omega)
    · rw [Bool.eq_false_iff.mpr fun e ↦ c (Nat.ble_eq.mp e)]
      exact hr h.2 (by omega)

end Bank

end
end Domino.Motif.Bind.SiteWords
