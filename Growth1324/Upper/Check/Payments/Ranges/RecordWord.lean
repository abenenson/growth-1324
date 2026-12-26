import Growth1324.Upper.Check.Payments.Ranges.OneRow

/-! The rows of a site from the same record word as its slots.

The energy of a row is the middle coefficient of its outputs times the same outputs in reverse.
A few masked shifts reverse all eight rows at once, and two products a row then give the energy.
The upward prices of the eight rows come from one packed word. -/
namespace PriceSlots
open Packed Word22 CloseRule PriceRange
open TableCodec (Bank phi upAt)

/-! ## Lanes -/

def lane (W j : ℕ) : ℕ := (W >>> (128*j)) % 2^128

/-- The lanes below `n` that `p` selects. -/
def lanes (p : ℕ → Bool) (n : ℕ) : ℕ := digits 128 n fun j => if p j then 2^128-1 else 0

theorem lanes_bit (p : ℕ → Bool) (n j : ℕ) {b : ℕ} (hb : b < 128) :
    (lanes p n).testBit (128*j+b) = (decide (j < n) && p j) := by
  have small (i : ℕ) (_ : i < n) : (if p i then 2^128-1 else 0) < 2^128 := by
    split_ifs <;> norm_num
  by_cases h : j < n
  · have e := congrArg (fun z : ℕ => z.testBit b) (digits_read (s := 128) small h)
    simp only [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,hb,decide_true,Bool.true_and] at e
    rw [Nat.add_comm b] at e
    refine e.trans ?_
    cases p j
    · simp [h]
    · simp only [h,decide_true,Bool.true_and,ite_true,Nat.testBit_two_pow_sub_one,hb]
  · have lt : lanes p n < 2^(128*j+b) := (digits_lt small).trans_le
      (Nat.pow_le_pow_right (by decide) (by nlinarith))
    rw [Nat.testBit_lt_two_pow lt]
    simp [h]

theorem high_bit {X b : ℕ} (hb : ¬ b < 128) : (X % 2^128).testBit b = false := by
  rw [Nat.testBit_mod_two_pow,decide_eq_false hb,Bool.false_and]

theorem lane_select (p : ℕ → Bool) (n X j : ℕ) :
    lane (X &&& lanes p n) j = if j < n ∧ p j then lane X j else 0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  unfold lane
  by_cases hb : b < 128
  · have e := lanes_bit p n j hb
    split_ifs with h
    · simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_and,e,h.1,h.2,hb,
        decide_true,Bool.and_true]
    · have z : (decide (j < n) && p j) = false := by
        rw [Bool.and_eq_false_iff,decide_eq_false_iff_not]
        by_contra c
        rw [not_or,not_not,Bool.not_eq_false] at c
        exact h c
      simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_and,e,z,
        Bool.and_false,Nat.zero_testBit]
  · split_ifs
    · rw [high_bit hb,high_bit hb]
    · rw [high_bit hb,Nat.zero_testBit]

/-! ## Reversal -/

/-- Lanes that `A` selects move up by `d`, and the lanes `d` above them move down. -/
def swap (A d W : ℕ) : ℕ := ((W &&& A) <<< (128*d)) ||| ((W >>> (128*d)) &&& A)

theorem swap_bit (p : ℕ → Bool) (n d W j : ℕ) {b : ℕ} (hb : b < 128) :
    (swap (lanes p n) d W).testBit (128*j+b) =
      ((decide (d ≤ j) && (W.testBit (128*(j-d)+b) && (decide (j-d < n) && p (j-d)))) ||
        (W.testBit (128*(j+d)+b) && (decide (j < n) && p j))) := by
  have up : 128*d+(128*j+b) = 128*(j+d)+b := by ring
  rw [swap,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_and,
    Nat.testBit_shiftRight,up,lanes_bit p n j hb]
  congr 1
  by_cases h : d ≤ j
  · have a : 128*d ≤ 128*j+b := by omega
    have e : 128*j+b-128*d = 128*(j-d)+b := by omega
    rw [e,lanes_bit p n (j-d) hb]
    simp only [ge_iff_le,a,h]
  · have a : ¬ 128*d ≤ 128*j+b := by omega
    simp only [ge_iff_le,a,h,decide_false,Bool.false_and]

/-- Where lane `i` comes from in one step. The two moves never meet. -/
def comes (p : ℕ → Bool) (n d i k : ℕ) : Bool :=
  strict (i-d) fun a =>
    (decide (d ≤ i) && decide (a < n) && p a && !(p i) && decide (a = k)) ||
      (decide (i < n) && p i && !(decide (d ≤ i) && p a) && decide (i+d = k))

theorem swap_lane {p : ℕ → Bool} {n d W i k : ℕ} (h : comes p n d i k = true) :
    lane (swap (lanes p n) d W) i = lane W k := by
  apply Nat.eq_of_testBit_eq
  intro b
  unfold lane
  by_cases hb : b < 128
  · simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,hb,decide_true,Bool.true_and,
      swap_bit p n d W i hb]
    rw [comes,strict_eq,Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨a,b'⟩,c⟩,e⟩,f⟩ := h
      simp [a,b',c,e,← f]
    · simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
      obtain ⟨⟨⟨a,b'⟩,c⟩,f⟩ := h
      rw [← f]
      by_cases g : d ≤ i
      · have c' : p (i-d) = false := by simpa [g] using c
        simp [a,b',c']
      · simp [a,b',g]
  · rw [high_bit hb,high_bit hb]

/-- `A` holds the selection of each step. -/
def turn (A : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, W => W
  | t+1, W => strict (turn A t W) fun V => swap (A t) (2^t) V

/-- Lanes of a row that step `t` moves up. Rows are `w` lanes, and `2^h` of them take part. -/
def low_ (w h t i : ℕ) : Bool :=
  strict (i % w) fun j => decide (j < 2^h) && decide (j/2^t%2 = 0)

def partner (t j : ℕ) : ℕ := if j/2^t%2 = 0 then j+2^t else j-2^t

def source : ℕ → ℕ → ℕ
  | 0, j => j
  | t+1, j => source t (partner t j)

/-- Every index of the reversal, checked once for each tier. -/
def route (w h : ℕ) : Bool :=
  each (fun t => each (fun j => strict (partner t j) fun k => decide (k < 2^h) &&
    each (fun r => comes (low_ w h t) (8*w) (2^t) (w*r+j) (w*r+k)) 8) (2^h)) h &&
  each (fun j => decide (source h j = 2^h-1-j)) (2^h)

theorem turn_lane {w h : ℕ} (ok : route w h = true) {A : ℕ → ℕ}
    (hA : ∀ t, t < h → A t = lanes (low_ w h t) (8*w)) (W : ℕ) {r : ℕ} (hr : r < 8) (t : ℕ)
    (ht : t ≤ h) {j : ℕ} (hj : j < 2^h) :
    lane (turn A t W) (w*r+j) = lane W (w*r+source t j) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [route,Bool.and_eq_true] at ok
    have a := each_iff.mp (each_iff.mp ok.1 t (by omega)) j hj
    rw [strict_eq,Bool.and_eq_true] at a
    have b := each_iff.mp a.2 r hr
    rw [turn,strict_eq,hA t (by omega),swap_lane b,ih (by omega) (of_decide_eq_true a.1),source]

theorem turned {w h : ℕ} (ok : route w h = true) {A : ℕ → ℕ}
    (hA : ∀ t, t < h → A t = lanes (low_ w h t) (8*w)) (W : ℕ) {r : ℕ} (hr : r < 8) {j : ℕ}
    (hj : j < 2^h) : lane (turn A h W) (w*r+j) = lane W (w*r+(2^h-1-j)) := by
  rw [turn_lane ok hA W hr h le_rfl hj]
  rw [route,Bool.and_eq_true] at ok
  rw [of_decide_eq_true (each_iff.mp ok.2 j hj)]

/-! ## The middle coefficient -/

theorem convolve_two {s n k l : ℕ} (x y : Vec) (h : k+l ≤ n+1) :
    pack s n (fun j => total k fun i => x i * shifted l i y j) = pack s k x * pack s l y := by
  rw [linear s n k x (fun i => shifted l i y)]
  induction k with
  | zero => simp [pack,total]
  | succ k ih =>
    rw [total,ih (by omega),shifted_pack (by omega : k+l ≤ n),append s k 1]
    have e : pack s 1 (fun i => x (k+i)) = x k := by simp [pack]
    rw [e,Int.add_mul]
    congr 1
    ac_rfl

theorem total_range {n : ℕ} {f : Vec} {C : ℤ} (h : ∀ i, i < n → 0 ≤ f i ∧ f i ≤ C) :
    0 ≤ total n f ∧ total n f ≤ n*C := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have a := ih fun i hi => h i (by omega)
    have b := h n (by omega)
    rw [total]
    push_cast
    constructor <;> linarith [a.1,a.2,b.1,b.2]

theorem middle {n : ℕ} (hn : 0 < n) (cap : n ≤ 2^8) {x y : ℕ → ℕ}
    (hx : ∀ i, i < n → x i ≤ 2^90) (hy : ∀ i, i < n → y i ≤ 2^90) :
    ((((digits 256 n x * digits 256 n y) >>> (256*(n-1))) % 2^256 : ℕ) : ℤ) =
      total n fun i => (x i : ℤ) * y (n-1-i) := by
  have entry (i j : ℕ) (hi : i < n) : 0 ≤ (x i : ℤ) * shifted n i (fun q => (y q : ℤ)) j ∧
      (x i : ℤ) * shifted n i (fun q => (y q : ℤ)) j ≤ 2^90*2^90 := by
    have a : (x i : ℤ) ≤ 2^90 := by exact_mod_cast hx i hi
    unfold shifted
    split_ifs with g
    · have b : (y (j-i) : ℤ) ≤ 2^90 := by exact_mod_cast hy _ g.2
      exact ⟨by positivity,mul_le_mul a b (Int.natCast_nonneg _) (by norm_num)⟩
    · rw [mul_zero]
      norm_num
  have fit : Fits 256 (2*n-1) fun j => total n fun i =>
      (x i : ℤ) * shifted n i (fun q => (y q : ℤ)) j := fun j _ => by
    have a := total_range (n := n) fun i hi => entry i j hi
    have b : (n : ℤ) * (2^90*2^90) ≤ 2^8*(2^90*2^90) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (by positivity)
    have c : (2 : ℤ)^8*(2^90*2^90) < base 256 := by norm_num [base]
    exact ⟨a.1,by linarith [a.2]⟩
  have e := digit_at (j := n-1) (by omega) fit
  rw [convolve_two _ _ (by omega : n+n ≤ 2*n-1+1)] at e
  rw [Nat.shiftRight_eq_div_pow]
  push_cast
  rw [cast_digits,cast_digits]
  refine Eq.trans ?_ (e.trans (total_congr fun i hi => ?_))
  · norm_num [base]
  · rw [shifted,ite_eq_left (by omega)]

theorem total_pairs (n : ℕ) (g : Vec) :
    total (2*n) g = total n (fun j => g (2*j)) + total n fun j => g (2*j+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by ring,total,total,total,total,ih]
    ring

theorem digits_sub {s n : ℕ} {f g : ℕ → ℕ} (h : ∀ i, i < n → g i ≤ f i) :
    digits s n f - digits s n g = digits s n fun i => f i - g i := by
  refine Nat.sub_eq_of_eq_add ?_
  zify
  rw [cast_digits,cast_digits,cast_digits,← pack_add]
  refine pack_eq fun i hi => ?_
  rw [Nat.cast_sub (h i hi)]
  ring

/-! ## The energy of a row -/

/-- Select every other 128-bit lane starting at `a` using mask `E`, which selects `2^(h-1)` lanes in `rowsAt`. -/
def comb (E W a : ℕ) : ℕ := (W >>> (128*a)) &&& E

theorem comb_eq {E n : ℕ} (hE : E = digits 256 n fun _ => 2^128-1) (W a : ℕ) :
    comb E W a = digits 256 n fun j => lane W (2*j+a) := by
  have p := pick (fun _ => True) n (W >>> (128*a))
  simp only [ite_true] at p
  rw [comb,hE,p]
  exact digits_congr fun j _ => shift_field W a j

/-- The sum of `u*(2^90-u)` over the lanes of one parity. -/
def part (E rep n a b U R : ℕ) : ℕ :=
  (comb E U a * (2^90*rep - comb E R b)) >>> (256*(n-1)) % 2^256

theorem part_eq {E rep n a b U R : ℕ} (hE : E = digits 256 n fun _ => 2^128-1)
    (hrep : rep = digits 256 n fun _ => 1) (hn : 0 < n) (cap : n ≤ 2^8)
    (hu : ∀ j, j < n → lane U (2*j+a) ≤ 2^90)
    (back : ∀ j, j < n → lane R (2*(n-1-j)+b) = lane U (2*j+a)) :
    (part E rep n a b U R : ℤ) =
      total n fun j => (lane U (2*j+a) : ℤ) * (2^90 - lane U (2*j+a)) := by
  have hr (j : ℕ) (hj : j < n) : lane R (2*j+b) ≤ 2^90 := by
    have e := back (n-1-j) (by omega)
    rw [show n-1-(n-1-j) = j by omega] at e
    rw [e]
    exact hu _ (by omega)
  rw [part,comb_eq hE,comb_eq hE,hrep,← digits_const,digits_sub hr,
    middle hn cap hu fun _ _ => Nat.sub_le _ _]
  refine total_congr fun j hj => ?_
  rw [back j hj,Nat.cast_sub (hu j hj)]
  norm_num

/-! ## The upward prices -/

/-- Eight lanes, one for each reserve. -/
def upKit (c : Bank) : Kit :=
  ⟨(List.range 7).map fun q => digits 128 8 fun r => (c.int (7*r+q)+2^63).toNat,
    (pack 128 8 fun r => base 30*2^90 + delta 30 .up - 2^42 * total 7 fun q => c.int (7*r+q)).toNat,
    2^63 * digits 128 8 fun _ => 1,low 128 8 30,0⟩

def upField (q : ℕ) : ℕ := if q = 0 then 0 else 19+q

theorem upKit_is {c : Bank} (hs : c.stride = 64) (hb : c.bias = 2^63) :
    (upKit c).Is 30 7 128 8 (2^42) (2^63) (2^90) (2^90) (fun _ => .up)
      fun q r => c.int (7*r+q) := by
  have range (i : ℕ) := abs_le.mp (int_range c (s := 63) hs hb i)
  refine ⟨fun q hq => ?_,?_,?_,rfl,?_⟩
  · have e : (upKit c).at q = digits 128 8 fun r => (c.int (7*r+q)+2^63).toNat := by
      unfold Kit.at upKit
      simp [hq]
    rw [e,cast_digits]
    exact pack_eq fun r _ => Int.toNat_of_nonneg (by linarith [(range (7*r+q)).1])
  · refine Int.toNat_of_nonneg (CloseRule.pack_nonneg fun r _ => ?_)
    have a : |total 7 fun q => c.int (7*r+q)| ≤ 7*2^63 := by
      simp only [total,abs_le]
      constructor <;> linarith [(range (7*r+0)).1,(range (7*r+1)).1,(range (7*r+2)).1,
        (range (7*r+3)).1,(range (7*r+4)).1,(range (7*r+5)).1,(range (7*r+6)).1,
        (range (7*r+0)).2,(range (7*r+1)).2,(range (7*r+2)).2,
        (range (7*r+3)).2,(range (7*r+4)).2,(range (7*r+5)).2,(range (7*r+6)).2]
    have b := abs_le.mp a
    norm_num [base,delta] at *
    constructor <;> linarith [b.1,b.2]
  · change ((2^63 * digits 128 8 fun _ => 1 : ℕ) : ℤ) = _
    rw [← digits_const,cast_digits]
    exact pack_eq fun _ _ => by norm_num
  · change ((0 : ℕ) : ℤ) = _
    simp only [sub_self,pack_zero,Nat.cast_zero]

/-- The upward price of a reserve, with bias `2^90`. -/
theorem up_lane_read {φ c : Bank} (hs : c.stride = 64) (hb : c.bias = 2^63) {i : ℕ} {x : ℕ → ℕ}
    (hx : ∀ q, q < 26 → x q < 2^44) (read : ∀ q, q < 26 → phi φ i q = (x q : ℤ) - 2^42) {r : ℕ}
    (hr : r < 8) : (lane (word (upKit c) 30 7 fun q => x (upField q)) r : ℤ) =
      rd 30 .up (upAt φ c i r) + 2^90 := by
  have at_ (q : ℕ) (hq : q < 7) : upField q < 26 := by unfold upField; split_ifs <;> omega
  have near (l : ℕ) : |exact 7 (fun q => x (upField q)) (2^42) (fun q r => c.int (7*r+q)) l| +
      base 30 ≤ base 30 * 2^90 := by
    have a := bound (K := 7) (x := fun q => x (upField q)) (p := 2^42) (X := 2^44) (C := 2^63)
      (c := fun q r => c.int (7*r+q)) l (fun q hq => by
        have up : (x (upField q) : ℤ) < 2^44 := by exact_mod_cast hx _ (at_ q hq)
        have lo := Int.natCast_nonneg (x (upField q))
        rw [abs_le]
        constructor <;> linarith) (by positivity) fun q _ => int_range c (s := 63) hs hb _
    have b : ((7 : ℕ) : ℤ)*(2^44*2^63) + base 30 ≤ base 30*2^90 := by norm_num [base]
    linarith
  have enc := encodes (by decide) (upKit_is hs hb) (fits (fun l _ => near l) (by norm_num [base]))
  have room : Fits 128 8 fun l => rd 30 .up (exact 7 (fun q => x (upField q)) (2^42)
      (fun q r => c.int (7*r+q)) l) + 2^90 := fun l _ => by
    have a := out (a := 91) (o := .up) (near l) le_rfl (by norm_num [base])
    have w : base 91 ≤ base 128 := by norm_num [base]
    exact ⟨a.1,a.2.trans_le w⟩
  have e := Packed.read enc room hr
  rw [valueAt,sub_eq_iff_eq_add] at e
  refine e.trans ?_
  congr 2
  unfold exact upAt
  simp only [total,read 0 (by decide),read (20+0) (by decide),read (20+1) (by decide),
    read (20+2) (by decide),read (20+3) (by decide),read (20+4) (by decide),
    read (20+5) (by decide),upField]
  norm_num
  ring_nf

/-! ## The rows of a site -/

/-- The constants of the rows of one tier. `keep` selects the outputs, moved to the start of
their row, and `flip` holds the selection of each step of the reversal. -/
structure Turns where
  keep : ℕ
  flip : List ℕ

structure Turns.Is (g : Turns) (m h : ℕ) : Prop where
  keep : g.keep = lanes (fun i => decide (i % (2*m+1) < m)) (8*(2*m+1))
  flip : ∀ t, t < h → g.flip.getD t 0 = lanes (low_ (2*m+1) h t) (8*(2*m+1))
  route : route (2*m+1) h = true
  wide : 2^h ≤ 2*m+1
  tall : m ≤ 2^h
  cap : h ≤ 9
  pos : 0 < h

/-- One row, from its two parts, its upward price `y` and its rounded budget `b`. -/
def fits_ (m q y b : ℕ) : Bool :=
  decide (b+2 ≤ y) && strict (y-1-b) fun s =>
    decide (m*2^178 ≤ q + (s*2^20-2^18)*(s*2^20-2^18))

def rowAt (E rep n m V U R Y r : ℕ) : Bool :=
  strict (part E rep n ((2*m+1)*r) ((2*m+1)*r+1) U R +
      part E rep n ((2*m+1)*r+1) ((2*m+1)*r) U R) fun q => strict (lane Y r) fun y =>
    strict ((D*lane V ((2*m+1)*r+m) + (2^120+2^30-1-D*2^89)) / 2^30) fun b => fits_ m q y b

/-- The eight rows of the site whose record is `Z` and whose features are `x`. -/
def rowsAt (g : Turns) (c : Bank) (ones m h Z : ℕ) (x : ℕ → ℕ) : Bool :=
  strict (Z-(2^127-2^89)*ones) fun V => strict ((V >>> (128*(m+1))) &&& g.keep) fun U =>
    strict (turn (fun t => g.flip.getD t 0) h U) fun R =>
      strict (word (upKit c) 30 7 fun q => x (upField q)) fun Y =>
        strict (digits 256 (2^(h-1)) fun _ => 1) fun rep =>
          each (rowAt ((2^128-1)*rep) rep (2^(h-1)) m V U R Y) 8

/-- The two parts of a row add up to the sum over its outputs. -/
theorem energy_sum {n m a U R E rep : ℕ} {u : ℕ → ℕ} (pos : 0 < n) (cap : n ≤ 2^8)
    (tall : m ≤ 2*n) (hu : ∀ j, u j ≤ 2^90) (zero : ∀ j, m ≤ j → u j = 0)
    (laneU : ∀ j, j < 2*n → lane U (a+j) = u j)
    (laneR : ∀ j, j < 2*n → lane R (a+j) = u (2*n-1-j))
    (hE : E = digits 256 n fun _ => 2^128-1) (hrep : rep = digits 256 n fun _ => 1) :
    ((part E rep n a (a+1) U R + part E rep n (a+1) a U R : ℕ) : ℤ) =
      total m fun j => (u j : ℤ) * (2^90 - u j) := by
  have even (j : ℕ) (hj : j < n) : lane U (2*j+a) = u (2*j) := by
    rw [Nat.add_comm,laneU _ (by omega)]
  have odd (j : ℕ) (hj : j < n) : lane U (2*j+(a+1)) = u (2*j+1) := by
    rw [show 2*j+(a+1) = a+(2*j+1) by omega,laneU _ (by omega)]
  have p0 := part_eq (E := E) (rep := rep) (a := a) (b := a+1) (U := U) (R := R) hE hrep pos cap
    (fun j hj => (even j hj).symm ▸ hu _) fun j hj => by
      rw [even j hj,show 2*(n-1-j)+(a+1) = a+(2*(n-1-j)+1) by omega,laneR _ (by omega)]
      exact congrArg u (by omega)
  have p1 := part_eq (E := E) (rep := rep) (a := a+1) (b := a) (U := U) (R := R) hE hrep pos cap
    (fun j hj => (odd j hj).symm ▸ hu _) fun j hj => by
      rw [odd j hj,show 2*(n-1-j)+a = a+2*(n-1-j) by omega,laneR _ (by omega)]
      exact congrArg u (by omega)
  have cutoff := total_extend (f := fun j => (u j : ℤ) * (2^90 - u j)) tall fun j hj => by
    rw [zero j hj,Nat.cast_zero,zero_mul]
  rw [Nat.cast_add,p0,p1,← cutoff,total_pairs]
  exact congrArg₂ (· + ·) (total_congr fun j hj => by rw [even j hj])
    (total_congr fun j hj => by rw [odd j hj])

theorem half_cap {h : ℕ} (cap : h ≤ 9) : 2^(h-1) ≤ 2^8 :=
  Nat.pow_le_pow_right (by decide) (by omega)

theorem two_halves {h : ℕ} (pos : 0 < h) : 2*2^(h-1) = 2^h := by
  obtain ⟨q,rfl⟩ : ∃ q, h = q+1 := ⟨h-1,by omega⟩
  rw [Nat.add_sub_cancel,pow_succ,Nat.mul_comm]

set_option maxHeartbeats 1600000 in
theorem row_rule {φ c F : Bank} {g : Turns} {m h ones Z i : ℕ} {x : ℕ → ℕ} (gs : g.Is m h)
    (hm : 0 < m) (one : ones = digits 128 (8*(2*m+1)) fun _ => 1) (hs : c.stride = 64)
    (hb : c.bias = 2^63) (rd_ : Reads φ F 26 m i Z x) (sm : small ones Z = true)
    (ok : rowsAt g c ones m h Z x = true) {r : ℕ} (hr : r < 8) : RowRule φ c F m (8*i+r) := by
  obtain ⟨v,hv,eZ,eV⟩ := small_fields one rd_.room sm
  rw [rowsAt,strict_eq,strict_eq,strict_eq,strict_eq,strict_eq,each_iff,eV] at ok
  have t := ok r hr
  clear ok
  generalize hV : digits 128 (8*(2*m+1)) v = V at t
  have width := two_halves gs.pos
  have half_pos : 0 < 2^(h-1) := Nat.two_pow_pos _
  have wide := gs.wide
  have tall := gs.tall
  have ground : (2*m+1)*r + (2*m+1) ≤ 8*(2*m+1) := by nlinarith
  have laneV (f : ℕ) (hf : f < 8*(2*m+1)) : lane V f = v f := by
    rw [← hV,lane,Nat.shiftRight_eq_div_pow]
    exact digits_read (fun j hj => (hv j hj).trans (by norm_num)) hf
  have value (f : ℕ) (hf : f < 2*m+1) :
      TableCodec.field F m i r f = (v ((2*m+1)*r+f) : ℤ) - 2^89 := by
    have at_ : (2*m+1)*(8*i+r)+f = 8*(2*m+1)*i+((2*m+1)*r+f) := by ring
    have e : (Z >>> (128*((2*m+1)*r+f))) % 2^128 = v ((2*m+1)*r+f) + (2^127-2^89) := by
      rw [Nat.shiftRight_eq_div_pow]
      conv_lhs => rw [eZ]
      exact digits_read (fun j hj => by have := hv j hj; omega) (by omega)
    rw [TableCodec.field,at_,rd_.fields _ (by omega),e]
    norm_num
    ring
  -- the outputs, at the start of the row
  let u : ℕ → ℕ := fun j => if j < m then v ((2*m+1)*r+(m+1+j)) else 0
  have laneU (j : ℕ) (hj : j < 2^h) : lane ((V >>> (128*(m+1))) &&& g.keep) ((2*m+1)*r+j) = u j := by
    have res : ((2*m+1)*r+j) % (2*m+1) = j := by
      rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
    rw [gs.keep,lane_select,res]
    change _ = if j < m then _ else 0
    by_cases a : j < m
    · rw [ite_eq_left ⟨by omega,decide_eq_true a⟩,ite_eq_left a,← laneV _ (by omega)]
      unfold lane
      rw [← Nat.shiftRight_add]
      congr 2
      ring
    · rw [ite_eq_right fun b => a (of_decide_eq_true b.2),ite_eq_right a]
  have capU (j : ℕ) : u j ≤ 2^90 := by
    change (if j < m then _ else 0) ≤ _
    split_ifs with a
    · exact (hv _ (by omega)).le
    · exact Nat.zero_le _
  generalize hU : (V >>> (128*(m+1))) &&& g.keep = U at t laneU
  have laneR (j : ℕ) (hj : j < 2^h) :
      lane (turn (fun t => g.flip.getD t 0) h U) ((2*m+1)*r+j) = u (2^h-1-j) := by
    rw [turned gs.route gs.flip U hr hj,laneU _ (by omega)]
  generalize turn (fun t => g.flip.getD t 0) h U = R at t laneR
  rw [rowAt,strict_eq,strict_eq,strict_eq,fits_,strict_eq,Bool.and_eq_true,decide_eq_true_eq,
    decide_eq_true_eq] at t
  obtain ⟨room,energy⟩ := t
  have hE : (2^128-1) * (digits 256 (2^(h-1)) fun _ => 1) =
      digits 256 (2^(h-1)) fun _ => 2^128-1 := (digits_const _ _ _).symm
  rw [← width] at laneU laneR tall
  have sum := energy_sum (a := (2*m+1)*r) half_pos (half_cap gs.cap) tall capU
    (fun j hj => ite_eq_right (by omega)) laneU laneR hE rfl
  let f : Vec := fun j => (u j : ℤ) * (2^90 - u j)
  change _ = total m f at sum
  have square : squares m (output F m (8*i+r)) = m*2^178 - total m f := by
    have each_ (n : ℕ) (hn : n ≤ m) :
        total n (fun l => output F m (8*i+r) l * output F m (8*i+r) l) = n*2^178 - total n f := by
      induction n with
      | zero => simp [total]
      | succ n ih =>
        have e : output F m (8*i+r) n = (u n : ℤ) - 2^89 := by
          change TableCodec.field F m ((8*i+r)/8) ((8*i+r)%8) (m+1+n) = _
          rw [show (8*i+r)/8 = i by omega,show (8*i+r)%8 = r by omega,value _ (by omega)]
          change _ = (((if n < m then _ else 0 : ℕ) : ℤ)) - 2^89
          rw [ite_eq_left (by omega)]
        rw [total,total,ih (by omega),e]
        change _ = _ - (_ + (u n : ℤ) * (2^90 - u n))
        push_cast
        ring
    exact each_ m le_rfl
  have price := up_lane_read (φ := φ) (c := c) (x := x) hs hb rd_.narrow rd_.features hr
  generalize lane (word (upKit c) 30 7 fun q => x (upField q)) r = y at room energy price
  have budget : (((D*lane V ((2*m+1)*r+m) + (2^120+2^30-1-D*2^89)) / 2^30 : ℕ) : ℤ) =
      rd 30 .up ((2^30-424128020) * TableCodec.field F m i r m) + 2^90 := by
    rw [laneV _ (by omega),value m (by omega)]
    unfold rd
    rw [← Int.add_mul_ediv_left _ _ (Int.ne_of_gt (base_pos 30))]
    push_cast
    norm_num [delta,base]
    congr 1
    ring
  generalize (D*lane V ((2*m+1)*r+m) + (2^120+2^30-1-D*2^89)) / 2^30 = b at room energy budget
  have i8 : (8*i+r)/8 = i := by omega
  have r8 : (8*i+r)%8 = r := by omega
  have sl : slack φ c F m (8*i+r) = ((y-1-b : ℕ) : ℤ) := by
    rw [slack,i8,r8,Nat.sub_sub,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
    linarith [price,budget]
  have low1 : 1 ≤ y-1-b := by omega
  refine ⟨fun l hl => ?_,?_,?_⟩
  · have := hv ((2*m+1)*r+(m+1+l)) (by omega)
    rw [output,i8,r8,value _ (by omega)]
    omega
  · rw [sl]
    exact_mod_cast low1
  · rw [square,sl]
    have big : 2^18 ≤ (y-1-b)*2^20 := by omega
    have en : ((m*2^178 : ℕ) : ℤ) ≤ _ := Int.ofNat_le.mpr energy
    have root : (((y-1-b)*2^20-2^18 : ℕ) : ℤ) = ((y-1-b : ℕ) : ℤ)*2^20-2^18 := by
      rw [Nat.cast_sub big,Nat.cast_mul]
      norm_num
    have tick : ((2^178 : ℕ) : ℤ) = 2^178 := by norm_num
    rw [Nat.cast_add,sum,Nat.cast_mul,Nat.cast_mul,root,tick] at en
    rw [sq]
    linarith [en]

end PriceSlots
