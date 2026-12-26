module

public import Growth1324.Lower.Finite.Prices.Quotes.Stages
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # From mixed terms to a row of prices

The inputs here are numbers after lookup. Each mixed term uses ordinary
natural subtraction before packing. Each price floors the inner sums
before applying the second set of weights.
-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.QuoteLanes
open Bind.Rule.Lanes (pack lane pack_add pack_mul pack_congr lane_pack)
open Domino.Matched (force)
open Finset

/-- Select a short block before shifting to an individual field. The
block expression keeps its original arguments so all 64 reads can share it. -/
def digit (w A j : ℕ) : ℕ := force (Nat.div j 64) fun k ↦
  Nat.mod (Nat.shiftRight
    (Nat.mod (Nat.shiftRight A (Nat.mul (Nat.mul 64 w) k)) (Nat.pow 2 (Nat.mul 64 w)))
    (Nat.mul w (Nat.mod j 64))) (Nat.pow 2 w)

theorem digit_eq (w A j : ℕ) : digit w A j = A >>> (w*j) % 2^w := by
  rw [digit, Shard.force_eq]
  change ((A >>> (64*w*(j/64)) % 2^(64*w)) >>> (w*(j%64))) % 2^w = _
  have rem := Nat.mod_lt j (by decide : 0 < 64)
  have pos : 64*w*(j/64) + w*(j%64) = w*j := by
    conv_rhs => rw [← Nat.div_add_mod j 64]
    ring
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : i < w
  · have hi : w*(j%64)+i < 64*w := by
      have := Nat.mul_le_mul_left w rem
      rw [Nat.mul_succ, mul_comm w 64] at this
      omega
    simp [h, hi, ← Nat.add_assoc, pos]
  simp [h]

theorem digit_low (s m A j : ℕ) :
    digit (s+m) A j % 2^s = A >>> ((s+m)*j) % 2^s := by
  rw [digit_eq, pow_add, Nat.mod_mul_right_mod]

theorem digit_high (s m A j : ℕ) :
    digit (s+m) A j >>> s = A >>> ((s+m)*j+s) % 2^m := by
  rw [digit_eq, Nat.shiftRight_eq_div_pow, pow_add, Nat.mod_mul_right_div_self,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]

def bottom (x : ℕ) := x % 2^128
def upperEnd (x : ℕ) := Nat.add (bottom x) (Nat.shiftRight x 128)

theorem bottom_eq (A j : ℕ) : bottom (digit 192 A j) = low A j :=
  digit_low 128 64 A j

theorem upperEnd_eq (A j : ℕ) : upperEnd (digit 192 A j) = high A j := by
  change bottom (digit 192 A j) + (digit (128+64) A j >>> 128) = _
  rw [bottom_eq, digit_high]
  rfl

/-- Share the two column addresses. Both subtractions truncate in their own lane. -/
def term (G d A B I R own v : ℕ) : ℕ :=
  force v fun u ↦ force (digit 24 I u) fun addr ↦
  force (addr % 2^12) fun j ↦ force (Nat.shiftRight addr 12) fun k ↦
  force (digit 192 A j) fun x ↦ force (digit 192 B k) fun t ↦
  force (digit 192 B j) fun y ↦ force (digit 192 A k) fun z ↦
    Nat.add (Nat.div (Nat.mul (Nat.sub (Nat.sub (Nat.add (bottom x) (bottom t))
      (upperEnd y)) (upperEnd z)) one) d) (Nat.div (Nat.mul own (digit G R u)) one)

theorem term_eq (G d A B I R own v : ℕ) :
    term G d A B I R own v = mixAt G d A B I R own v := by
  have left : digit 24 I v % 2^12 = col I v := digit_low 12 12 I v
  have right : Nat.shiftRight (digit 24 I v) 12 = back I v := digit_high 12 12 I v
  simp only [term, Shard.force_eq, left, right, bottom_eq, upperEnd_eq, digit_eq G]
  rfl

/-- Append the low lane last, so consecutive partial words need not
share their low bits. The word under construction spans `n` lanes. -/
def chunk (L : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, start => force (chunk L f n (start+1)) fun z ↦
      Nat.add (f start) (Nat.shiftLeft z L)

theorem chunk_eq (L : ℕ) (f : ℕ → ℕ) (n start : ℕ) :
    chunk L f n start = pack L n (fun i ↦ f (start+i)) := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [chunk, Shard.force_eq, ih, pack]
    change f start + (_ <<< L) = _
    rw [Nat.shiftLeft_eq, mul_comm _ (2^L)]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

/-- A balanced block keeps only logarithmically many layers of partial
words. Bind indices, leaving the partial words as arithmetic expressions. -/
def half (L : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, s => f s
  | k+1, s => Nat.add (half L f k s)
      (Nat.shiftLeft (force (Nat.add s (Nat.pow 2 k)) (half L f k)) (Nat.mul L (Nat.pow 2 k)))

/-- Concatenate the blocks in the same order as the lanes within a block. -/
def blocks (L : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | b+1, start => force (blocks L f b (start+64)) fun z ↦
      Nat.add (half L f 6 start) (Nat.shiftLeft z (L*64))

theorem pack_append (L m n : ℕ) (f : ℕ → ℕ) :
    pack L (m+n) f = pack L m f + pack L n (fun i ↦ f (m+i)) * 2^(L*m) := by
  induction m generalizing f with
  | zero => simp [pack]
  | succ m ih =>
    rw [Nat.succ_add, pack, pack, ih, Nat.mul_succ, pow_add]
    simp only [Nat.succ_add]
    ring

theorem half_eq (L : ℕ) (f : ℕ → ℕ) (k s : ℕ) :
    half L f k s = pack L (2^k) (fun i ↦ f (s+i)) := by
  induction k generalizing s with
  | zero => simp [half, pack]
  | succ k ih =>
    rw [half, Shard.force_eq]
    change half L f k s + (half L f k (s+2^k) <<< (L*2^k)) = _
    rw [ih, ih, Nat.shiftLeft_eq, pow_succ, mul_two, pack_append]
    simp only [Nat.add_assoc]

theorem blocks_eq (L : ℕ) (f : ℕ → ℕ) (b start : ℕ) :
    blocks L f b start = pack L (64*b) (fun i ↦ f (start+i)) := by
  induction b generalizing start with
  | zero => rfl
  | succ b ih =>
    rw [blocks, Shard.force_eq, ih, half_eq, show (2:ℕ)^6 = 64 by decide, Nat.mul_succ 64 b, add_comm (64*b),
      pack_append L 64]
    change _ + (_ <<< (L*64)) = _
    rw [Nat.shiftLeft_eq]
    simp only [Nat.add_assoc]

def mixWord (L G d A B I R own b : ℕ) : ℕ :=
  blocks L (term G d A B I R own) b 0

theorem mixWord_eq (L G d A B I R own b : ℕ) :
    mixWord L G d A B I R own b = pack L (64*b) (mixAt G d A B I R own) := by
  rw [mixWord, blocks_eq]
  exact pack_congr fun i _ ↦ by rw [zero_add, term_eq]

theorem mixAt_lt {G d A B I R own v : ℕ} (hd : one ≤ d) (hG : 2*G ≤ 208) (ho : own < 2^G) :
    mixAt G d A B I R own v < 2^130 := by
  let x := low A (col I v) + low B (back I v) - high B (col I v) - high A (back I v)
  have a : low A (col I v) < 2^128 := Nat.mod_lt _ (Nat.two_pow_pos _)
  have b : low B (back I v) < 2^128 := Nat.mod_lt _ (Nat.two_pow_pos _)
  have dec : x * one / d ≤ x := Nat.div_le_of_le_mul (by
    rw [mul_comm x]
    exact Nat.mul_le_mul_right _ hd)
  have g : gain G R v < 2^G := Nat.mod_lt _ (Nat.two_pow_pos _)
  have cap : own * gain G R v ≤ 2^208 := by
    refine (Nat.mul_le_mul ho.le g.le).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have small : own * gain G R v / one < 2^129 := by
    rw [Nat.div_lt_iff_lt_mul (by decide +kernel : 0 < one)]
    exact cap.trans_lt (by decide +kernel)
  change x * one / d + own * gain G R v / one < 2^130
  unfold x at *
  omega

/-- The same loop applies to words in the inner sum and to numbers in
the outer sum. Force the index before the lookup, never the sparse prefix. -/
def weighted (W : ℕ) (E : ℕ → ℕ) (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => Nat.add (weighted W E l t)
      (force (partOf W l t) fun p ↦ Nat.mul (weight W l t) (E p))

theorem weighted_eq (W : ℕ) (E : ℕ → ℕ) (l n : ℕ) :
    weighted W E l n = ∑ t ∈ range n, weight W l t * E (partOf W l t) := by
  induction n with
  | zero => simp [weighted]
  | succ n ih =>
    rw [weighted, Shard.force_eq, ih, sum_range_succ]
    rfl

def sumWord (W : ℕ) (E : ℕ → ℕ) (l : ℕ) : ℕ :=
  weighted W E l (size l)

theorem pack_sum (L n m : ℕ) (f : ℕ → ℕ → ℕ) :
    pack L n (fun i ↦ ∑ t ∈ range m, f t i) =
      ∑ t ∈ range m, pack L n (f t) := by
  induction m with
  | zero =>
    simp only [range_zero, sum_empty]
    induction n with
    | zero => rfl
    | succ n ih => rw [pack, ih, mul_zero, add_zero]
  | succ m ih =>
    simp only [sum_range_succ]
    rw [pack_add, ih]

theorem sumWord_lane {L W n a : ℕ} {E : ℕ → ℕ} {e : ℕ → ℕ → ℕ} {l : ℕ} (room : a+W+8 ≤ L)
    (words : ∀ t < size l, E (partOf W l t) = pack L n (e (partOf W l t)))
    (small : ∀ t < size l, ∀ v < n, e (partOf W l t) v < 2^a) {v : ℕ} (hv : v < n) :
    lane L (sumWord W E l) v = sumAt W e l v := by
  have total : sumWord W E l = pack L n (sumAt W e l) := by
    rw [sumWord, weighted_eq]
    unfold sumAt
    rw [pack_sum L n (size l) (fun t i ↦ weight W l t * e (partOf W l t) i)]
    refine sum_congr rfl fun t ht ↦ ?_
    rw [words t (mem_range.mp ht), mul_comm, ← pack_mul]
    exact pack_congr fun i _ ↦ mul_comm _ _
  rw [total]
  refine lane_pack (fun i hi ↦ ?_) hv
  have bound (t : ℕ) (ht : t ∈ range (size l)) :
      weight W l t * e (partOf W l t) i ≤ 2^(a+W) := by
    have wt : weight W l t < 2^W := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [pow_add, mul_comm (weight W l t)]
    exact Nat.mul_le_mul (small t (mem_range.mp ht) i hi).le wt.le
  have count : size l < 2^8 := Nat.mod_lt _ (Nat.two_pow_pos _)
  refine (sum_le_sum bound).trans_lt ?_
  rw [sum_const, card_range, Nat.nsmul_eq_mul, mul_comm]
  refine (Nat.mul_lt_mul_of_pos_left count (Nat.two_pow_pos _)).trans_le ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) room

/-- Floor the selected lane before multiplying by its weight. -/
def inner (L T p : ℕ) : ℕ :=
  Nat.div (digit L T p) one

def price (L W T l : ℕ) : ℕ :=
  Nat.div (weighted W (inner L T) l (size l)) (10^32)

theorem price_eq (L W T l : ℕ) : price L W T l = priceAt L W T l := by
  have h : inner L T = fun p ↦ lane L T p / one := by
    funext p
    rw [inner, digit_eq]
    rw [Nat.shiftRight_eq_div_pow]
    rfl
  rw [price, weighted_eq, h]
  rfl

def rowTest (L W T : ℕ) (line q : ℕ → ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => (force (line n) fun l ↦ Nat.beq (price L W T l) (q n)) &&
      rowTest L W T line q n

theorem rowTest_ok {L W T n : ℕ} {line q : ℕ → ℕ} (h : rowTest L W T line q n = true) :
    ∀ j < n, priceAt L W T (line j) = q j := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    rw [rowTest, Shard.force_eq, Bool.and_eq_true, Nat.beq_eq, price_eq] at h
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
    · exact ih h.2 j lt
    exact h.1

end Domino.Motif.QuoteLanes
