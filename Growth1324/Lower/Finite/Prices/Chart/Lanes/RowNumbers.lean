module

public import Growth1324.Lower.Finite.Prices.Chart.Lanes.PackedArithmetic
public import Growth1324.Lower.Finite.Prices.Chart.Lanes.RowProgram
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-! # The numbers of the row test as sums of lanes

Each word is written exactly as `pack L N f`. Then sums, products with one number and differences act on
`f`. Subtraction needs lane-wise order, and reading back a lane needs width bounds.
-/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 120000
namespace Domino.Checker.Direct.Chart.Whole.Rowwise
open Domino.Lanes
open Finset

theorem sumTo_eq (n : ℕ) (f : ℕ → ℕ) : sumTo n f = ∑ k ∈ range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ,← ih]; rfl

theorem shr_eq (x n : ℕ) : Nat.shiftRight x n = x / 2^n := Nat.shiftRight_eq_div_pow x n

theorem shl_eq (x n : ℕ) : Nat.shiftLeft x n = x * 2^n := Nat.shiftLeft_eq x n

theorem nth_eq (L x v : ℕ) : nth L x v = lane L x v := by
  change Nat.shiftRight x (L*v) % 2^L = x / 2^(L*v) % 2^L
  rw [shr_eq]

theorem pack_congr {L N : ℕ} {f g : ℕ → ℕ} (e : ∀ v < N, f v = g v) : pack L N f = pack L N g :=
  sum_congr rfl fun v hv ↦ by rw [e v (mem_range.mp hv)]

theorem pack_cut {L K N : ℕ} (le : K ≤ N) (f : ℕ → ℕ) :
    pack L N (fun k ↦ if k < K then f k else 0) = pack L K f := by
  unfold pack
  rw [← sum_subset (range_mono le)]
  · exact sum_congr rfl fun k hk ↦ congrArg (· * _) (ite_eq_left (mem_range.mp hk))
  · intro k _ hk
    exact (congrArg (· * _) (ite_eq_right fun lt ↦ hk (mem_range.mpr lt))).trans (zero_mul _)

theorem pack_sub {L N : ℕ} {f g : ℕ → ℕ} (le : ∀ v < N, g v ≤ f v) :
    pack L N f - pack L N g = pack L N fun v ↦ f v - g v := by
  have e : pack L N f = pack L N (fun v ↦ f v - g v) + pack L N g := by
    rw [← packAdd]
    exact pack_congr fun v hv ↦ (Nat.sub_add_cancel (le v hv)).symm
  rw [e,Nat.add_sub_cancel]

theorem pack_lane {L N v : ℕ} {f : ℕ → ℕ} (small : ∀ v < N, f v < 2^L) (hv : v < N) :
    lane L (pack L N f) v = f v := by
  rw [lanePack L N f small v,ite_eq_left hv]

/-- The even or the odd cells of a word. -/
theorem cells_eq (w c : ℕ) :
    cells c w = pack 384 32 fun v ↦ lane 192 w (2*v+c) := by
  have lt : cells c w < 2^(384*32) :=
    Nat.and_lt_two_pow _ (lowerLt 384 32 192 (by decide) (by decide))
  rw [← packFull 384 32 _ lt]
  refine pack_congr fun v hv ↦ ?_
  have mask : lane 384 (cells c w) v =
      if v < 32 then lane 384 (Nat.shiftRight w (192*c)) v % 2^192 else 0 :=
    laneMask 384 32 192 _ v (by decide) (by decide)
  have fine : lane 192 (Nat.shiftRight w (192*c)) (2*v+0) =
      lane 384 (Nat.shiftRight w (192*c)) v / 2^(192*0) % 2^192 :=
    laneRefine 192 2 _ v 0 (by decide)
  rw [mask,ite_eq_left hv]
  rw [Nat.mul_zero,pow_zero,Nat.div_one] at fine
  rw [← fine,laneShift 192 c w (2*v+0),Nat.add_zero]

/-- Words times numbers. -/
theorem products_eq (n : ℕ) (e a : ℕ → ℕ) (c : ℕ) :
    sumTo n (fun k ↦ Nat.mul (cells c (e k)) (a k)) =
      pack 384 32 fun v ↦ ∑ k ∈ range n, lane 192 (e k) (2*v+c) * a k := by
  rw [sumTo_eq]
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [sum_range_succ,ih]
    change _ + cells c (e n) * a n = _
    rw [cells_eq,← packScale,← packAdd]
    exact pack_congr fun v _ ↦ (sum_range_succ _ _).symm

theorem half_eq (e : ℕ → ℕ) (a : ℕ) : half e a = lane 6144 (e (a/2)) (a%2) := by
  rw [half,atNat_eq,nth_eq]; rfl

/-- Cell `v` of half a word is a cell of the word. -/
theorem half_cell (e : ℕ → ℕ) (r : ℕ) :
    lane 192 (half e (r/32)) (r%32) = lane 192 (e (r/64)) (r%64) := by
  have fine : lane 192 (e (r/64)) (32*(r/32%2)+r%32) =
      lane 6144 (e (r/64)) (r/32%2) / 2^(192*(r%32)) % 2^192 :=
    laneRefine 192 32 _ _ _ (by omega)
  rw [show 32*(r/32%2)+r%32 = r%64 by omega] at fine
  rw [half_eq,show r/32/2 = r/64 by omega,fine]
  rfl

theorem half_lt (e : ℕ → ℕ) (a : ℕ) : half e a < 2^6144 := by
  rw [half_eq]; exact laneLt _ _ _

/-- Modulo `2^S-1` a place `S+d` bits further is a place `d` bits further. -/
theorem fold_pack {S M : ℕ} (d n : ℕ) (c : ℕ → ℕ) (hM : 2^S = M+1) :
    pack (S+d) n c ≡ pack d n c [MOD M] := by
  have one : 2^S ≡ 1 [MOD M] := by
    rw [hM]
    simp [Nat.ModEq]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pack,pack,sum_range_succ,sum_range_succ]
    refine ih.add ?_
    rw [Nat.add_mul,pow_add,pow_mul]
    have q := ((one.pow n).mul_right (2^(d*n))).mul_left (c n)
    simpa only [one_pow,one_mul] using q

/-- One column of 32 out of up to nineteen half words. -/
theorem column_eq {K v : ℕ} (hK : K ≤ 18) (f : ℕ → ℕ) (small : ∀ k < K+1, f k < 2^6144) (hv : v < 32) :
    column (pack 6144 (K+1) f) v = pack 272 (K+1) fun k ↦ lane 192 (f k) v := by
  let e := pack 6144 (K+1) f
  let a := Nat.land (Nat.shiftRight e (192*v)) columnMask
  let t (k : ℕ) := lane 192 (f k) v
  have lt : a < 2^(6144*19) := Nat.and_lt_two_pow _ (lowerLt 6144 19 192 (by decide) (by decide))
  have form : a = pack 6144 (K+1) t := by
    rw [← packFull 6144 19 a lt,← pack_cut (show K+1 ≤ 19 by omega)]
    refine pack_congr fun k hk ↦ ?_
    have mask : lane 6144 a k = if k < 19 then lane 6144 (Nat.shiftRight e (192*v)) k % 2^192 else 0 :=
      laneMask 6144 19 192 _ k (by decide) (by decide)
    have whole : lane 192 (Nat.shiftRight e (192*v)) (32*k+0) =
        lane 6144 (Nat.shiftRight e (192*v)) k / 2^(192*0) % 2^192 := laneRefine 192 32 _ k 0 (by decide)
    have part : lane 192 e (32*k+v) = lane 6144 e k / 2^(192*v) % 2^192 := laneRefine 192 32 e k v hv
    rw [Nat.mul_zero,pow_zero,Nat.div_one] at whole
    rw [mask,ite_eq_left hk,← whole,laneShift 192 v e (32*k+0),Nat.add_zero,part,
      lanePack 6144 (K+1) f small k]
    split
    · rfl
    · rw [Nat.zero_div,Nat.zero_mod]
  have fit : ∀ k < K+1, t k < 2^272 := fun k _ ↦
    (laneLt 192 (f k) v).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
  have pos : 0 < 2^5872 := Nat.two_pow_pos _
  have room : pack 272 (K+1) t < 2^5872-1 := by
    have x := packLt fit
    have y : 2^(272*(K+1)) ≤ 2^5871 := Nat.pow_le_pow_right (by decide) (by omega)
    have z : 2^5872 = 2*2^5871 := by rw [← Nat.pow_succ']
    have p : 0 < 2^5871 := Nat.two_pow_pos _
    generalize 2^5871 = big at *
    omega
  change a % (2^5872-1) = pack 272 (K+1) t
  rw [form]
  have same : pack 6144 (K+1) t ≡ pack 272 (K+1) t [MOD 2^5872-1] :=
    fold_pack 272 (K+1) t (Nat.sub_add_cancel pos).symm
  exact Eq.trans same (Nat.mod_eq_of_lt room)

/-- The middle digit of the sum over a list of turns. -/
theorem digit_eq {m : ℕ} (hm : m ≤ 18) (l : List ℕ) (once : l.Nodup) (short : l.length ≤ 18)
    (x y : ℕ → ℕ → ℕ) (small : ∀ t ∈ l, ∀ k ≤ m, x t k < 2^128 ∧ y t k < 2^128) :
    lane 272 (l.map fun t ↦ pack 272 (m+1) (x t) * pack 272 (m+1) (y t)).sum m =
      (l.map fun t ↦ ∑ k ∈ range (m+1), x t k * y t (m-k)).sum := by
  rw [← List.sum_toFinset _ once,← List.sum_toFinset _ once]
  have card : l.toFinset.card ≤ 18 := (List.toFinset_card_le l).trans short
  have room : l.toFinset.card*((m+1)*(m+1))*(2^128*2^128) < 2^272 := by
    have a : l.toFinset.card*((m+1)*(m+1)) ≤ 18*(19*19) :=
      Nat.mul_le_mul card (Nat.mul_le_mul (by omega) (by omega))
    exact (Nat.mul_le_mul_right _ a).trans_lt (by norm_num)
  have d := middleDigit ℕ l.toFinset (2^272) m m (2^128) x y le_rfl
    (fun t ht ↦ small t (List.mem_toFinset.mp ht))
    (fun t _ k a b ↦ by rw [Nat.le_antisymm b a]) room
  rw [← d]
  change _ / 2^(272*m) % 2^272 = _
  rw [pow_mul]
  congr 2
  refine sum_congr rfl fun t _ ↦ ?_
  have form (f : ℕ → ℕ) : pack 272 (m+1) f = ∑ k ∈ range (m+1), f k * (2^272)^k :=
    sum_congr rfl fun k _ ↦ by rw [pow_mul]
  simp only [form,Ioc_self,sum_empty,Nat.mul_zero,Nat.add_zero]

end Domino.Checker.Direct.Chart.Whole.Rowwise
