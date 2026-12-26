module

public import Growth1324.Lower.Finite.Prices.Chart.Lanes.Statements
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-! # Reading packed arithmetic

The low part of a natural is the sum of its lanes weighted by their place values. Conversely, a sum of
bounded coefficients has the proposed lanes. These two directions let us reason
about entire words without any assumption on bits above a requested prefix.
-/

public section
set_option autoImplicit false
namespace Domino.Lanes
open Finset

theorem floorIff : FloorIff := by
  intro s d e hd
  rw [Nat.div_eq_iff hd]
  omega

theorem ceilIff : CeilIff := by
  intro s d e hd
  rw [Nat.div_eq_iff hd]
  omega

theorem twinRead : TwinRead := by
  intro P a b ha
  change _ ∧ (a + b * 2^P) >>> P = b
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha, Nat.shiftRight_eq_div_pow,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos P), Nat.div_eq_of_lt ha, zero_add]
  exact ⟨rfl, rfl⟩

theorem laneShift : LaneShift := by
  intro L s x v
  change lane L (x >>> (L*s)) v = _
  rw [lane, lane, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
    ← pow_add, add_comm (L*s), Nat.mul_add]

theorem laneMod (L N x v : ℕ) (hv : v < N) :
    lane L (x % 2^(L*N)) v = lane L x v := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : i < L
  · have h' : i + L*v < L*N := by
      have := Nat.mul_le_mul_left L hv
      rw [Nat.mul_succ] at this
      omega
    simp [h, h']
  simp [h]

theorem laneRefine : LaneRefine := by
  intro L C x v q hq
  change _ = lane L (x / 2^(L*C*v) % 2^(L*C)) q
  rw [laneMod L C _ q hq, lane, lane, Nat.div_div_eq_div_mul, ← pow_add,
    Nat.mul_add, Nat.mul_assoc L C v]

theorem laneLt (L x v : ℕ) : lane L x v < 2^L :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem packLanes (L N x : ℕ) : pack L N (lane L x) = x % 2^(L*N) := by
  unfold pack
  induction N with
  | zero => simp [Nat.mod_one]
  | succ N ih =>
    rw [sum_range_succ, ih, Nat.mul_succ, pow_add, Nat.mod_mul, lane, mul_comm (x / _ % _)]

theorem packFull (L N x : ℕ) (hx : x < 2^(L*N)) : pack L N (lane L x) = x := by
  rw [packLanes, Nat.mod_eq_of_lt hx]

theorem packLt {L N : ℕ} {f : ℕ → ℕ} (hf : ∀ v < N, f v < 2^L) :
    pack L N f < 2^(L*N) := by
  unfold pack
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, Nat.mul_succ, pow_add]
    have h := ih fun v hv ↦ hf v (by omega)
    have b := Nat.mul_le_mul_right (2^(L*N)) (hf N (by omega))
    rw [Nat.succ_mul, mul_comm (2^L)] at b
    omega

theorem lanePack : LanePack := by
  intro L N f hf v
  split
  next hv =>
    induction N with
    | zero => omega
    | succ N ih =>
      have h : ∀ i < N, f i < 2^L := fun i hi ↦ hf i (by omega)
      have step : pack L (N+1) f = pack L N f + f N * 2^(L*N) := sum_range_succ _ _
      by_cases lt : v < N
      · rw [← laneMod L N _ _ lt, step, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (packLt h), ih h lt]
      have eq : v = N := by omega
      rw [eq, step, lane, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt (packLt h), zero_add, Nat.mod_eq_of_lt (hf N (by omega))]
  next hv =>
    have h := (packLt hf).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_left L (le_of_not_gt hv)))
    rw [lane, Nat.div_eq_of_lt h, Nat.zero_mod]

theorem packAdd (L N : ℕ) (f g : ℕ → ℕ) :
    pack L N (fun v ↦ f v + g v) = pack L N f + pack L N g := by
  simp only [pack, add_mul, sum_add_distrib]

theorem packScale (L N c : ℕ) (f : ℕ → ℕ) :
    pack L N (fun v ↦ f v * c) = pack L N f * c := by
  rw [pack, pack, sum_mul]
  exact sum_congr rfl fun _ _ ↦ mul_right_comm _ _ _

/-- The coefficients may overflow in higher positions. First discard exactly
the suffix that cannot affect the digit in question. -/
theorem laneSum : LaneSum := by
  intro ι s L u c x h
  let f (v : ℕ) := ∑ k ∈ s, c k * lane L (x k) v
  let R := 2^(L*(u+1))
  have low : pack L (u+1) f = ∑ k ∈ s, c k * (x k % R) := by
    simp only [f, pack, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    change _ = c k * (x k % 2^(L*(u+1)))
    rw [← packLanes, pack, mul_sum]
    exact sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  have whole : ∑ k ∈ s, c k * x k =
      pack L (u+1) f + (∑ k ∈ s, c k * (x k / R)) * R := by
    rw [low, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, ← mul_add, mul_comm (x k / R), Nat.mod_add_div]
  have fit : ∀ v < u+1, f v < 2^L := fun v hv ↦ h v (by omega)
  rw [← laneMod L (u+1) _ u (by omega), whole]
  change lane L ((_ + _ * R) % R) u = f u
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (packLt fit),
    lanePack L (u+1) f fit, ite_eq_left (by omega)]

/-! ## Repeated masks -/

theorem repeatPack (L N c : ℕ) (hL : 0 < L) :
    ones L N * c = pack L N (fun _ ↦ c) := by
  have h := Nat.one_lt_two_pow hL.ne'
  rw [ones, pow_mul, ← geom_sum_mul_of_one_le h.le, Nat.mul_div_cancel _ (by omega),
    sum_mul, pack]
  exact sum_congr rfl fun i _ ↦ by rw [pow_mul, mul_comm]

theorem laneAnd (L x y v : ℕ) :
    lane L (Nat.land x y) v = lane L x v &&& lane L y v := by
  change lane L (x &&& y) v = _
  rw [lane, Nat.and_div_two_pow, Nat.and_mod_two_pow]
  rfl

theorem lowerLt (L N W : ℕ) (hL : 0 < L) (hW : W ≤ L) :
    lower L N W < 2^(L*N) := by
  rw [lower, repeatPack _ _ _ hL]
  apply packLt
  intro v _
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hW
  have := Nat.two_pow_pos W
  omega

theorem laneMask : LaneMask := by
  intro L N W x v hL hW
  have h : 2^W - 1 < 2^L := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hW
    have := Nat.two_pow_pos W
    omega
  rw [laneAnd, lower, repeatPack _ _ _ hL, lanePack _ _ _ (fun _ _ ↦ h)]
  split <;> simp

theorem clearRepeat (L N x c : ℕ) (hL : 0 < L) (hc : c < 2^L) :
    clear x (ones L N * c) = true ↔ ∀ v < N, lane L x v &&& c = 0 := by
  have fit : ∀ _v < N, c < 2^L := fun _ _ ↦ hc
  rw [clear, Nat.beq_eq, repeatPack _ _ _ hL]
  let z := Nat.land x (pack L N fun _ ↦ c)
  have hz : z < 2^(L*N) := Nat.and_lt_two_pow x (packLt (f := fun _ ↦ c) fit)
  have read (v : ℕ) (hv : v < N) : lane L z v = lane L x v &&& c := by
    unfold z
    rw [laneAnd, lanePack _ _ _ fit, ite_eq_left hv]
  change z = 0 ↔ _
  constructor
  · intro e v hv
    rw [← read v hv, e]
    simp [lane]
  intro h
  rw [← packFull L N z hz, pack]
  refine sum_eq_zero fun v hv ↦ ?_
  rw [read v (mem_range.mp hv), h v (mem_range.mp hv), zero_mul]

/-- The low part of the mask is zero. Its high part is all ones. -/
theorem highClear {L T a : ℕ} (ht : T ≤ L) (ha : a < 2^L) :
    a &&& (2^L - 2^T) = 0 ↔ a < 2^T := by
  have f : 2^L - 2^T = 2^T * (2^(L-T) - 1) := by
    rw [Nat.mul_sub, ← pow_add, Nat.add_sub_of_le ht, mul_one]
  have h : a / 2^T < 2^(L-T) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.sub_add_cancel ht]
    exact ha
  rw [f, Nat.ext_div_mod_iff (2^T), Nat.and_div_two_pow, Nat.and_mod_two_pow,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), Nat.mul_mod_right,
    Nat.and_zero, Nat.and_two_pow_sub_one_of_lt_two_pow h, Nat.zero_div, Nat.zero_mod]
  rw [eq_self, and_true, ← Nat.lt_one_iff, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), one_mul]

theorem clearIff : ClearIff := by
  intro L N T x hL ht
  have h : 2^L - 2^T < 2^L := Nat.sub_lt (Nat.two_pow_pos L) (Nat.two_pow_pos T)
  rw [upper, clearRepeat _ _ _ _ hL h]
  exact forall_congr' fun v ↦ forall_congr' fun _ ↦ highClear ht (laneLt L x v)

theorem laneJoin : LaneJoin := by
  intro L n K w hw k hk v hv
  rw [laneRefine _ _ _ _ _ hv]
  change lane (L*n) (pack (L*n) K w) k / 2^(L*v) % 2^L = _
  rw [lanePack _ _ _ hw, ite_eq_left hk]
  rfl

theorem laneDeal : LaneDeal := by
  intro L C Q x q c hL hq hc
  have hp : 0 < C := by omega
  have hB := Nat.mul_pos hL hp
  have hW : L ≤ L*C := Nat.le_mul_of_pos_right L hp
  let w (i : ℕ) := Nat.land (Nat.shiftRight x (L*i)) (lower (L*C) Q L)
  have fit (i : ℕ) (_ : i < C) : w i < 2^(L*C*Q) :=
    Nat.and_lt_two_pow _ (lowerLt _ _ _ hB hW)
  simp only [deal, ← Nat.mul_assoc (L*C) Q]
  rw [add_comm q, laneJoin (L*C) Q C w fit c hc q hq]
  unfold w
  rw [laneMask _ _ _ _ _ hB hW, ite_eq_left hq]
  have e := laneRefine L C (Nat.shiftRight x (L*c)) q 0 hp
  rw [add_zero, mul_zero, pow_zero, Nat.div_one, laneShift] at e
  exact e.symm

theorem laneSplit : LaneSplit := by
  intro W K N w hp room hw
  let L := W+K
  let lo := Nat.land w (lower L N W)
  let r (i : ℕ) := lane L w i % 2^W
  let d (i : ℕ) := lane L w i / 2^W
  have read (i : ℕ) (hi : i < N) : lane L lo i = r i := by
    unfold lo r
    rw [laneMask _ _ _ _ _ hp (by omega), ite_eq_left hi]
  have hlo : lo < 2^(L*N) := Nat.and_lt_two_pow _ (lowerLt _ _ _ hp (by omega))
  have low : pack L N r = lo := by
    refine Eq.trans ?_ (packFull L N lo hlo)
    exact sum_congr rfl fun i hi ↦ by rw [read i (mem_range.mp hi)]
  have splitWord : lo + pack L N d * 2^W = w := by
    rw [← low, ← packScale, ← packAdd]
    refine Eq.trans ?_ (packFull L N w hw)
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp only [r, d]
    rw [mul_comm (_ / _), Nat.mod_add_div]
  have fit (i : ℕ) (_ : i < N) : r i + d i < 2^L := by
    have hd : d i < 2^K := by
      unfold d
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), mul_comm, ← pow_add]
      exact laneLt L w i
    exact (Nat.add_lt_add (Nat.mod_lt _ (Nat.two_pow_pos _)) hd).trans_le room
  intro _ _ v hv
  refine ⟨read v hv, ?_⟩
  change lane L (lo + ((w-lo) >>> W)) v = r v + d v
  have diff : w - lo = pack L N d * 2^W := by omega
  rw [diff, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos _),
    ← low, ← packAdd, lanePack _ _ _ fit, ite_eq_left hv]

/-! ## Signed coefficients -/

/-- Peel off the low digit. The discrepancy is a multiple of the radix,
but its absolute value is strictly smaller than the radix. -/
theorem signedLanes : SignedLanes := by
  intro L N z D hL
  induction N generalizing z D with
  | zero => intro _ _ _ v hv; omega
  | succ N ih =>
    intro hD hz small
    let d (v : ℕ) := D (v+1)
    let a : ℤ := ∑ v ∈ range N, d v * 2^(L*v)
    have step : (z : ℤ) = a * 2^L + D 0 := by
      rw [hz, sum_range_succ', mul_zero, pow_zero, mul_one]
      unfold a
      rw [sum_mul]
      refine congrArg (· + D 0) (sum_congr rfl fun v _ ↦ ?_)
      rw [Nat.mul_succ, pow_add, ← mul_assoc]
    have splitZ : (z : ℤ) = (↑(z / 2^L) : ℤ) * 2^L + ↑(lane L z 0) := by
      have e : z = z / 2^L * 2^L + lane L z 0 := by
        rw [lane, mul_zero, pow_zero, Nat.div_one, mul_comm, Nat.div_add_mod]
      exact_mod_cast e
    have head : D 0 = lane L z 0 := by
      have dvd : (2:ℤ)^L ∣ D 0 - ↑(lane L z 0) := by
        refine ⟨(↑(z / 2^L) : ℤ) - a, ?_⟩
        rw [mul_sub, mul_comm _ (↑(z / 2^L) : ℤ), mul_comm _ a]
        omega
      apply Int.eq_of_sub_eq_zero
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd
      have b := abs_lt.mp (hD 0 (by omega))
      have c : (lane L z 0 : ℤ) < (2:ℤ)^(L-1) := by exact_mod_cast small 0 (by omega)
      have e : (2:ℤ)^L = (2:ℤ)^(L-1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel hL]
      omega
    have tail : (↑(z / 2^L) : ℤ) = a := by
      rw [head] at step
      exact mul_right_cancel₀ (pow_ne_zero L (by decide : (2:ℤ) ≠ 0))
        (add_right_cancel (splitZ.symm.trans step))
    have read (v : ℕ) : lane L (z / 2^L) v = lane L z (v+1) := by
      rw [lane, lane, Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_succ, add_comm L]
    intro v hv
    cases v with
    | zero => exact head
    | succ v =>
      rw [← read]
      exact ih (z / 2^L) d (fun i hi ↦ hD (i+1) (by omega)) tail
        (fun i hi ↦ by rw [read]; exact small _ (by omega)) v (by omega)

theorem subPack {L N x y : ℕ} (hx : x < 2^(L*N)) (hy : y < 2^(L*N))
    (h : ∀ v < N, lane L y v ≤ lane L x v) :
    pack L N (fun i ↦ lane L x i - lane L y i) + y = x := by
  conv_lhs => rhs; rw [← packFull L N y hy]
  rw [← packAdd]
  refine Eq.trans ?_ (packFull L N x hx)
  exact sum_congr rfl fun i hi ↦ by
    dsimp only
    rw [Nat.sub_add_cancel (h i (mem_range.mp hi))]

theorem laneSub : LaneSub := by
  intro L N x y hx hy h v hv
  let d (i : ℕ) := lane L x i - lane L y i
  have fit (i : ℕ) (_ : i < N) : d i < 2^L :=
    (Nat.sub_le _ _).trans_lt (laneLt L x i)
  have e : x-y = pack L N d := Nat.sub_eq_of_eq_add (subPack hx hy h).symm
  rw [e, lanePack _ _ _ fit, ite_eq_left hv]

theorem apartIff : ApartIff := by
  intro L N T x y hT hx hy ax ay
  rw [apart, Bool.and_eq_true, Nat.ble_eq, clearIff _ _ _ _ (by omega) (by omega)]
  constructor
  · rintro ⟨le, small⟩
    let D (i : ℕ) := (lane L x i : ℤ) - ↑(lane L y i)
    have fit (i : ℕ) (hi : i < N) : |D i| < (2:ℤ)^(L-1) := by
      have a : (lane L x i : ℤ) < (2:ℤ)^(L-1) := by exact_mod_cast ax i hi
      have b : (lane L y i : ℤ) < (2:ℤ)^(L-1) := by exact_mod_cast ay i hi
      unfold D
      rw [abs_lt]
      omega
    have castPack (u : ℕ) (hu : u < 2^(L*N)) :
        (u : ℤ) = ∑ i ∈ range N, (lane L u i : ℤ) * 2^(L*i) := by
      exact_mod_cast (packFull L N u hu).symm
    have e : (↑(x-y) : ℤ) = ∑ i ∈ range N, D i * 2^(L*i) := by
      simp only [D, sub_mul, sum_sub_distrib, Nat.cast_sub le, ← castPack x hx, ← castPack y hy]
    have limit : 2^T ≤ 2^(L-1) := Nat.pow_le_pow_right (by decide) (by omega)
    intro v hv
    have eq := signedLanes L N (x-y) D (by omega) fit e
      (fun i hi ↦ (small i hi).trans_le limit) v hv
    have := small v hv
    unfold D at eq
    omega
  intro h
  have le (i : ℕ) (hi : i < N) := (h i hi).1
  refine ⟨?_, fun v hv ↦ ?_⟩
  · have := subPack hx hy le
    omega
  rw [laneSub L N x y hx hy le v hv]
  exact (h v hv).2

/-- After a successful difference test, add the same bias to each lane.
The single bit at position T then detects a remainder at least d. -/
theorem underIff : UnderIff := by
  intro L N T d x y hT hd hx hy ax ay
  have hL : 0 < L := by omega
  have lim : 2^T * 2 ≤ 2^L := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hT
  have pos := Nat.two_pow_pos T
  let z := x-y + ones L N * (2^T-d)
  let r (i : ℕ) := lane L x i - lane L y i
  have test (h : ∀ i < N, lane L y i ≤ lane L x i ∧ r i < 2^T) :
      clear z (ones L N * 2^T) = true ↔ ∀ i < N, r i < d := by
    let f (i : ℕ) := r i + (2^T-d)
    have fit (i : ℕ) (hi : i < N) : f i < 2^(T+1) := by
      rw [pow_succ]
      unfold f
      have := (h i hi).2
      omega
    have fit' (i : ℕ) (hi : i < N) : f i < 2^L :=
      (fit i hi).trans_le (Nat.pow_le_pow_right (by decide) hT)
    have diff : x-y = pack L N r :=
      Nat.sub_eq_of_eq_add (subPack hx hy fun i hi ↦ (h i hi).1).symm
    have word : z = pack L N f := by
      unfold z f
      rw [diff, repeatPack _ _ _ hL, packAdd]
    rw [word, clearRepeat _ _ _ _ hL (by omega)]
    refine forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
    have bit := highClear (T := T) (Nat.le_succ T) (fit i hi)
    rw [show 2^(T+1) - 2^T = 2^T by rw [pow_succ]; omega] at bit
    rw [lanePack _ _ _ fit', ite_eq_left hi, bit]
    unfold f
    omega
  rw [under, Bool.and_eq_true, apartIff L N T x y hT hx hy ax ay]
  constructor
  · rintro ⟨h, hc⟩ i hi
    exact ⟨(h i hi).1, (test h).mp hc i hi⟩
  intro h
  have b (i : ℕ) (hi : i < N) : lane L y i ≤ lane L x i ∧ r i < 2^T :=
    ⟨(h i hi).1, (h i hi).2.trans_le hd⟩
  exact ⟨b, (test b).mpr fun i hi ↦ (h i hi).2⟩

/-! ## Extracting a coefficient from a product

The total coefficient bound is stronger than a bound on each coefficient.
It controls even the sum of all contributions below the selected position.
-/
theorem coefficient {ι : Type} {B : ℕ} (s : Finset ι) (v p : ι → ℕ) (k : ℕ)
    (cap : ∑ i ∈ s, v i < B) :
    (∑ i ∈ s, v i * B^p i) / B^k % B = ∑ i ∈ s, if p i = k then v i else 0 := by
  have hb : 0 < B := Nat.zero_lt_of_lt cap
  let lo (i : ι) := if p i < k then v i * B^p i else 0
  let mid (i : ι) := if p i = k then v i else 0
  let hi (i : ι) := if k < p i then v i * B^(p i - (k+1)) else 0
  have split (i : ι) : v i * B^p i = lo i + (mid i + hi i * B) * B^k := by
    rcases lt_trichotomy (p i) k with h|h|h
    · simp [lo, mid, hi, h, h.ne, h.not_gt]
    · simp [lo, mid, hi, h]
    · simp only [lo, mid, hi, ite_eq_left h, ite_eq_right h.not_gt, ite_eq_right h.ne',
        zero_add]
      rw [mul_assoc (v i) _ B, ← pow_succ, mul_assoc, ← pow_add,
        show p i - (k+1) + 1 + k = p i by omega]
  have low : ∑ i ∈ s, lo i < B^k := by
    cases k with
    | zero => simp [lo]
    | succ k =>
      rw [pow_succ']
      refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right cap (pow_pos hb k))
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      dsimp [lo]
      split
      · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by omega))
      exact Nat.zero_le _
  have center : ∑ i ∈ s, mid i < B := by
    refine lt_of_le_of_lt (sum_le_sum fun i _ ↦ ?_) cap
    unfold mid
    split <;> omega
  simp only [split, sum_add_distrib, ← sum_mul]
  rw [Nat.add_mul_div_right _ _ (pow_pos hb k), Nat.div_eq_of_lt low,
    zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt center]

theorem middleDigit : MiddleDigit := by
  intro ι s B m w c x y hw bound flat room
  have expand (t : ι) (ht : t ∈ s) :
      (∑ k ∈ range (w+1), y t k * B^k) + y t w * ∑ k ∈ Ioc w m, B^k =
        ∑ k ∈ range (m+1), y t k * B^k := by
    have interval : Ioc w m = Ico (w+1) (m+1) := by
      ext k
      simp only [mem_Ioc, mem_Ico]
      omega
    rw [← sum_range_add_sum_Ico (fun k ↦ y t k * B^k) (Nat.succ_le_succ hw),
      mul_sum, interval]
    refine congrArg (_ + ·) (sum_congr rfl fun k hk ↦ ?_)
    rw [flat t ht k (by have := mem_Ico.mp hk; omega) (by have := mem_Ico.mp hk; omega)]
  let S := s ×ˢ (range (m+1) ×ˢ range (m+1))
  let f (t : ι × ℕ × ℕ) := x t.1 t.2.1 * y t.1 t.2.2
  have cap : ∑ t ∈ S, f t < B := by
    have h (t : ι × ℕ × ℕ) (ht : t ∈ S) : f t ≤ c*c := by
      simp only [S, mem_product, mem_range, Nat.lt_succ_iff] at ht
      exact Nat.mul_le_mul (bound _ ht.1 _ ht.2.1).1.le (bound _ ht.1 _ ht.2.2).2.le
    refine (sum_le_sum h).trans_lt ?_
    simpa only [sum_const, Nat.nsmul_eq_mul, S, card_product, card_range] using room
  have d := coefficient S f (fun t ↦ t.2.1 + t.2.2) m cap
  simp only [S, sum_product, f] at d
  refine (congrArg (fun n : ℕ ↦ n / B^m % B) ?_).trans (d.trans ?_)
  · refine sum_congr rfl fun t ht ↦ ?_
    rw [expand t ht, sum_mul]
    simp only [mul_sum, pow_add]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  refine sum_congr rfl fun t _ ↦ sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  rw [sum_eq_single_of_mem (m-i) (mem_range.mpr (by omega)), ite_eq_left (by omega)]
  intro j _ ne
  exact ite_eq_right (by omega)

end Domino.Lanes
