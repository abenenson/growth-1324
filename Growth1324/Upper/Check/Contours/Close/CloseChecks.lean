import Growth1324.Upper.Check.Contours.Close.ComputedWords
import Growth1324.Upper.Check.Contours.Tiers.WordMasks

/-! One check per tier. The packed columns are compared with the stored matrix once, and every
close word then follows from them.

`cut` takes the coefficients of one lane out of the matrix before any field is read. The kernel
keeps each intermediate number, so reading fields straight from the matrix would keep a copy of
a large part of it for every field. -/
namespace CloseRule
open Packed Word22 Folded
open TableCodec (Bank modes)

/-! ## Evaluation -/

/-- `2^h` fields from address `a`, joined by halves. Each address is reduced once. -/
def pile (s : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, a => f a
  | h+1, a => pile s f h a + 2^(s*2^h) * strict (a+2^h) (pile s f h)

def fill (n : ℕ) (f : ℕ → ℕ) (j : ℕ) : ℕ := if j < n then f j else 0

def cut (W w l : ℕ) : ℕ := (W >>> (w*l)) % 2^w

/-- Biased coefficient, read from the matrix for l < m and q < k, computed from c at l = 2*m, and 2^127 otherwise. -/
def natCoef (M c : Bank) (k m r q l : ℕ) : ℕ :=
  if l < m then
    (if q < k then (cut (M.part 0) (128*(8*k)) l >>> (128*(k*r+q))) % 2^128 else 2^127)
  else if l = 2*m then (2^30 * upCoef c r q + 2^127).toNat else 2^127

def leaf (M c : Bank) (k m q j : ℕ) : ℕ :=
  strict (j % (2*m+1)) fun l => strict (j / (2*m+1)) fun t =>
    natCoef M c k m (closeSource t).val q l

/-- The packed column of feature `q`. -/
def column (M c : Bank) (k m h q : ℕ) : ℕ := pile 192 (fill ((2*m+1)*7) (leaf M c k m q)) h 0

/-- What `fix` and the sum of the columns must add up to. -/
def start (m h : ℕ) : ℕ := pile 192 (fill ((2*m+1)*7) fun j =>
  2^191 + (if j % (2*m+1) = 2*m then 2^60-1 else 2^59) + 2^42*(26*2^127)) h 0

/-- `rep` has a one in every lane. The other constants are multiples of it. -/
def Kit.of (col : List ℕ) (fix rep : ℕ) : Kit :=
  ⟨col,fix,2^127*rep,(2^60-1)*rep,(2^161-2^131)*rep⟩

/-! ## Correctness -/

theorem pile_eq (s : ℕ) (f : ℕ → ℕ) (h a : ℕ) :
    pile s f h a = digits s (2^h) fun j => f (a+j) := by
  induction h generalizing a with
  | zero => simp [pile,digits]
  | succ h ih =>
    rw [pile,strict_eq,ih,ih,pow_succ,Nat.mul_two,digits_split]
    simp only [Nat.add_assoc]

theorem digits_zero (s n : ℕ) : digits s n (fun _ => 0) = 0 := by
  rw [digits_const,Nat.zero_mul]

theorem fill_eq {s n h : ℕ} (hn : n ≤ 2^h) (f : ℕ → ℕ) :
    pile s (fill n f) h 0 = digits s n f := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hn
  rw [pile_eq,hd,digits_split]
  have tail : digits s d (fun i => fill n f (0+(n+i))) = 0 := by
    rw [digits_congr (g := fun _ => 0) fun i _ => by rw [fill,ite_eq_right (by omega)]]
    exact digits_zero s d
  rw [tail,Nat.mul_zero,Nat.add_zero]
  exact digits_congr fun i hi => by rw [Nat.zero_add,fill,ite_eq_left hi]

theorem cut_read (W k l d : ℕ) (hd : d < 8*k) :
    (cut W (128*(8*k)) l >>> (128*d)) % 2^128 = (W >>> (128*(8*k*l+d))) % 2^128 := by
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [cut,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases hb : b < 128
  · have a : 128*d+b < 128*(8*k) := by omega
    have e : 128*(8*k)*l+(128*d+b) = 128*(8*k*l+d)+b := by ring
    simp only [hb,a,e,decide_true,Bool.true_and]
  · simp only [hb,decide_false,Bool.false_and]

variable {φ M c : Bank} {k m h : ℕ}

theorem natCoef_eq (w : Widths φ M c) (size : 8*k*m ≤ M.total) (one : M.total ≤ M.per)
    {r : ℕ} (hr : r < 8) (q l : ℕ) :
    (natCoef M c k m r q l : ℤ) = coef M c k m r q l + 2^127 := by
  have range := (abs_le.mp (coef_range w k m r q l)).1
  unfold natCoef coef at *
  split_ifs at range ⊢ with hl hq hu
  · have a : k*r+q < 8*k := by nlinarith
    have b : 8*k*l+(k*r+q) < M.total := by nlinarith
    rw [cut_read _ _ _ _ a,Bank.int,ite_eq_left b,valueAt,w.close,w.closeBias,
      Nat.mod_eq_of_lt (b.trans_le one),Bank.part,Bank.part,Nat.div_eq_of_lt (b.trans_le one),
      Nat.zero_div]
    ring
  · norm_num
  · rw [Int.toNat_of_nonneg (by linarith)]
  · norm_num

theorem column_is (w : Widths φ M c) (size : 8*k*m ≤ M.total) (one : M.total ≤ M.per)
    (tall : (2*m+1)*7 ≤ 2^h) (q : ℕ) :
    (column M c k m h q : ℤ) = pack 192 ((2*m+1)*7) fun j => field M c k m q j + 2^127 := by
  rw [column,fill_eq tall,cast_digits]
  refine pack_eq fun j _ => ?_
  rw [leaf,strict_eq,strict_eq,natCoef_eq w size one (closeSource _).isLt]
  rfl

theorem start_is (tall : (2*m+1)*7 ≤ 2^h) :
    (start m h : ℤ) = pack 192 ((2*m+1)*7) fun j =>
      base 60 * 2^131 + delta 60 (modes m j) + 2^42*(26*2^127) := by
  rw [start,fill_eq tall,cast_digits]
  refine pack_eq fun j _ => ?_
  unfold modes
  split_ifs <;> norm_num [delta,base]

theorem total_ones (v : Vec) (β : ℤ) (K : ℕ) :
    total K (fun q => 1 * (v q + β)) = total K v + K*β := by
  induction K with
  | zero => simp [total]
  | succ K ih =>
    rw [total,total,ih]
    push_cast
    ring

/-- With correct widths, one sufficiently large matrix part and enough packing space, 26 column equalities, one sum and one product certify the kit. -/
theorem kit_for {col : List ℕ} {fix rep : ℕ} (w : Widths φ M c)
    (size : 8*k*m ≤ M.total) (one : M.total ≤ M.per) (tall : (2*m+1)*7 ≤ 2^h)
    (hrep : rep*(2^192-1) = 2^(192*((2*m+1)*7))-1)
    (hcol : ∀ q, q < 26 → col.getD q 0 = column M c k m h q)
    (hfix : fix + 2^42 * dot (fun _ => 1) (fun q => col.getD q 0) 26 = start m h) :
    (Kit.of col fix rep).For M c k m := by
  have ones : rep = digits 192 ((2*m+1)*7) fun _ => 1 := by
    have e : digits 192 ((2*m+1)*7) (fun _ => 1) * (2^192-1) = 2^(192*((2*m+1)*7))-1 :=
      (Fused.geometric 192 1 ((2*m+1)*7)).trans (Nat.mul_one _)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (hrep.trans e.symm)
  have scale (z : ℕ) : ((z*rep : ℕ) : ℤ) = pack 192 ((2*m+1)*7) fun _ => (z : ℤ) := by
    rw [ones,← digits_const,cast_digits]
  have cols (q : ℕ) (hq : q < 26) : (((Kit.of col fix rep).at q : ℕ) : ℤ) =
      pack 192 ((2*m+1)*7) fun j => field M c k m q j + 2^127 := by
    rw [← column_is w size one tall q,← hcol q hq]
    rfl
  refine ⟨cols,?_,?_,?_,?_⟩
  · have sum : ((dot (fun _ => 1) (fun q => col.getD q 0) 26 : ℕ) : ℤ) =
        pack 192 ((2*m+1)*7) fun j => total 26 fun q => 1 * (field M c k m q j + 2^127) := by
      rw [dot_cast,linear 192 _ 26 (fun _ => 1) (fun q j => field M c k m q j + 2^127)]
      refine total_congr fun q hq => ?_
      rw [← cols q hq]
      rfl
    have e := congrArg (Nat.cast : ℕ → ℤ) hfix
    rw [Nat.cast_add,Nat.cast_mul,sum,start_is tall] at e
    rw [show ((2^42 : ℕ) : ℤ) = 2^42 by norm_num,← pack_mul] at e
    have goal : pack 192 ((2*m+1)*7) (fun l => base 60 * 2^131 + delta 60 (modes m l) -
          2^42 * total 26 fun q => field M c k m q l) +
        pack 192 ((2*m+1)*7) (fun j => 2^42 * total 26 fun q => 1 * (field M c k m q j + 2^127)) =
        pack 192 ((2*m+1)*7) fun j =>
          base 60 * 2^131 + delta 60 (modes m j) + 2^42*(26*2^127) := by
      rw [← pack_add]
      refine pack_eq fun j _ => ?_
      rw [total_ones]
      push_cast
      ring
    exact add_right_cancel (e.trans goal.symm)
  · exact (scale (2^127)).trans (pack_eq fun _ _ => by norm_num)
  · change (2^60-1)*rep = low 192 _ 60
    rw [ones,← digits_const]
    rfl
  · exact (scale (2^161-2^131)).trans (pack_eq fun _ _ => by norm_num)

/-! ## The same word lane by lane -/

/-- One lane worked out by itself, as any test of a stored word has to do it. -/
def laneAt (x : ℕ → ℕ) (M c : Bank) (k m j : ℕ) : ℕ :=
  (rd 60 (modes m j) (total 26 fun q =>
    ((x q : ℤ) - 2^42) * ((leaf M c k m q j : ℤ) - 2^127)) + 2^161).toNat

def slow (φ M c : Bank) (k m h i : ℕ) : ℕ :=
  pile 192 (fill ((2*m+1)*7) (laneAt (feature φ i) M c k m)) h 0

/-- The packed constants play no part in `slow`, so it checks them independently. -/
theorem slow_eq {g : Kit} (kit : g.For M c k m) (w : Widths φ M c) (size : 8*k*m ≤ M.total)
    (one : M.total ≤ M.per) (tall : (2*m+1)*7 ≤ 2^h) (i : ℕ) :
    slow φ M c k m h i = rule g φ i := by
  have e : ((slow φ M c k m h i : ℕ) : ℤ) = (rule g φ i : ℕ) := by
    rw [slow,fill_eq tall,cast_digits]
    refine Eq.trans (pack_eq fun j hj => ?_) (rule_encodes w kit i).symm
    have same : (total 26 fun q => ((feature φ i q : ℤ) - 2^42) *
        ((leaf M c k m q j : ℤ) - 2^127)) = exact 26 (feature φ i) (2^42) (field M c k m) j := by
      refine total_congr fun q _ => ?_
      rw [leaf,strict_eq,strict_eq,natCoef_eq w size one (closeSource _).isLt,
        Int.add_sub_cancel]
      rfl
    rw [laneAt,same,Int.toNat_of_nonneg (rule_fits w i j hj).1]
  exact_mod_cast e

end CloseRule
