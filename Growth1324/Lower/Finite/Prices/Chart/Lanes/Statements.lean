module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Data.Nat.Bitwise

/-! # Lanes of a natural number: definitions and statements

The statements are independent of charts. The contracts specify their own conditions on
lane widths and values. A statement `Foo : Prop` is a contract. Its proof is a theorem `foo : Foo` in another
file.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Lanes
open Finset

/-! ## Shared definitions -/

/-- Lane `v` of `x`, with `L` bits in a lane. -/
def lane (L x v : ℕ) : ℕ := x / 2^(L*v) % 2^L

/-- Sum `f v * 2^(L*v)` for `v < N`. Each coefficient occupies its own lane if all fit in `L` bits. -/
def pack (L N : ℕ) (f : ℕ → ℕ) : ℕ := ∑ v ∈ range N, f v * 2^(L*v)

/-- For `L > 0`, one in each of `N` lanes. -/
def ones (L N : ℕ) : ℕ := (2^(L*N)-1) / (2^L-1)

/-- For `W ≤ L`, the mask of bits `0, …, W-1` in each of the first `N` lanes. -/
def lower (L N W : ℕ) : ℕ := ones L N * (2^W-1)

/-- The bits `T, …, L-1` of each lane. -/
def upper (L N T : ℕ) : ℕ := ones L N * (2^L-2^T)

/-- No bit of the mask `m` is set in `x`. -/
def clear (x m : ℕ) : Bool := Nat.beq (Nat.land x m) 0

/-- `C` classes of cells. Class `c` is shifted down before it is masked, and then has `Q` lanes of
`C` cells each. -/
def deal (L C Q x : ℕ) : ℕ :=
  ∑ c ∈ range C, Nat.land (Nat.shiftRight x (L*c)) (lower (L*C) Q L) * 2^(L*C*(Q*c))

/-- Under `ApartIff`'s width and operand bounds, test for no borrow and lane differences below `2^T`. -/
def apart (L N T x y : ℕ) : Bool :=
  Nat.ble y x && clear (x-y) (upper L N T)

/-- Under the bounds in `UnderIff`, test that every lane difference lies in `[0,d)`. -/
def under (L N T d x y : ℕ) : Bool :=
  apart L N T x y && clear (x-y + ones L N * (2^T-d)) (ones L N * 2^T)

/-! ## Masks and positions -/

/-- A mask of upper bits tests the range of every lane. -/
def ClearIff : Prop := ∀ L N T x : ℕ, 0 < L → T ≤ L →
  (clear x (upper L N T) = true ↔ ∀ v < N, lane L x v < 2^T)

/-- A mask of lower bits reads every lane modulo `2^W`, and leaves nothing above lane `N`. -/
def LaneMask : Prop := ∀ L N W x v : ℕ, 0 < L → W ≤ L →
  lane L (Nat.land x (lower L N W)) v = if v < N then lane L x v % 2^W else 0

def LaneShift : Prop := ∀ L s x v : ℕ, lane L (Nat.shiftRight x (L*s)) v = lane L x (v+s)

/-- `C` short lanes in one long lane. -/
def LaneRefine : Prop := ∀ L C x v q : ℕ, q < C →
  lane L x (C*v+q) = lane (L*C) x v / 2^(L*q) % 2^L

/-- Cell `C*q+c` of the source is lane `q+Q*c` of the result. -/
def LaneDeal : Prop := ∀ L C Q x q c : ℕ, 0 < L → q < Q → c < C →
  lane (L*C) (deal L C Q x) (q+Q*c) = lane L x (C*q+c)

/-- Words of `n` lanes put side by side. -/
def LaneJoin : Prop := ∀ (L n K : ℕ) (w : ℕ → ℕ), (∀ k < K, w k < 2^(L*n)) →
  ∀ k < K, ∀ v < n, lane L (∑ t ∈ range K, w t * 2^(L*n*t)) (n*k+v) = lane L (w k) v

/-- A cell stores a `W`-bit lower end and a `K`-bit width. For `2^W + 2^K ≤ 2^(W+K)` the two words are correct
if `w` has no bit in lane `N` or higher. This bound is a hypothesis, so the join must test it. -/
def LaneSplit : Prop := ∀ W K N w : ℕ, 0 < W + K → 2^W+2^K ≤ 2^(W+K) → w < 2^((W+K)*N) →
  let lo := Nat.land w (lower (W+K) N W)
  let hi := lo + Nat.shiftRight (w-lo) W
  ∀ v < N, lane (W+K) lo v = lane (W+K) w v % 2^W ∧
    lane (W+K) hi v = lane (W+K) w v % 2^W + lane (W+K) w v / 2^W

/-! ## Sums without a carry -/

def LanePack : Prop := ∀ (L N : ℕ) (f : ℕ → ℕ), (∀ v < N, f v < 2^L) →
  ∀ v, lane L (pack L N f) v = if v < N then f v else 0

/-- Numbers times blocks. Only the lanes up to `u` must have room. -/
def LaneSum : Prop := ∀ (ι : Type) (s : Finset ι) (L u : ℕ) (c x : ι → ℕ),
  (∀ v ≤ u, ∑ k ∈ s, c k * lane L (x k) v < 2^L) →
    lane L (∑ k ∈ s, c k * x k) u = ∑ k ∈ s, c k * lane L (x k) u

/-! ## Differences without a borrow -/

/-- For positive lane width, a signed expansion of `z` agrees with its lanes below `N` if both satisfy the half-radix bounds. -/
def SignedLanes : Prop := ∀ (L N z : ℕ) (D : ℕ → ℤ), 0 < L →
  (∀ v < N, |D v| < 2^(L-1)) → (z : ℤ) = ∑ v ∈ range N, D v * 2^(L*v) →
  (∀ v < N, lane L z v < 2^(L-1)) → ∀ v < N, D v = lane L z v

/-- For bounded words with lanes below `2^(L-1)` and `T < L`, the test detects borrows and differences at least `2^T`. -/
def ApartIff : Prop := ∀ L N T x y : ℕ, T+1 ≤ L → x < 2^(L*N) → y < 2^(L*N) →
  (∀ v < N, lane L x v < 2^(L-1)) → (∀ v < N, lane L y v < 2^(L-1)) →
  (apart L N T x y = true ↔
    ∀ v < N, lane L y v ≤ lane L x v ∧ lane L x v - lane L y v < 2^T)

def LaneSub : Prop := ∀ L N x y : ℕ, x < 2^(L*N) → y < 2^(L*N) →
  (∀ v < N, lane L y v ≤ lane L x v) →
  ∀ v < N, lane L (x-y) v = lane L x v - lane L y v

/-! ## Quotients -/

/-- One test for the remainders of all lanes. -/
def UnderIff : Prop := ∀ L N T d x y : ℕ, T+1 ≤ L → d ≤ 2^T → x < 2^(L*N) → y < 2^(L*N) →
  (∀ v < N, lane L x v < 2^(L-1)) → (∀ v < N, lane L y v < 2^(L-1)) →
  (under L N T d x y = true ↔
    ∀ v < N, lane L y v ≤ lane L x v ∧ lane L x v - lane L y v < d)

def FloorIff : Prop := ∀ s d e : ℕ, 0 < d → (s / d = e ↔ e*d ≤ s ∧ s-e*d < d)

/-- The quotient is written as `Domino.Checker.ceilDiv` unfolds. -/
def CeilIff : Prop := ∀ s d e : ℕ, 0 < d → ((s+d-1) / d = e ↔ s ≤ e*d ∧ e*d-s < d)

/-! ## The middle digit -/

/-- Two numbers in one, `P` bits apart. -/
def TwinRead : Prop := ∀ P a b : ℕ, a < 2^P →
  (a+b*2^P) % 2^P = a ∧ Nat.shiftRight (a+b*2^P) P = b

/-- The middle digit of a sum of products. The second factor repeats its digit `w` up to `m`, so its
upper digits come from one multiplication. -/
def MiddleDigit : Prop := ∀ (ι : Type) (s : Finset ι) (B m w c : ℕ) (x y : ι → ℕ → ℕ), w ≤ m →
  (∀ t ∈ s, ∀ k ≤ m, x t k < c ∧ y t k < c) →
  (∀ t ∈ s, ∀ k, w ≤ k → k ≤ m → y t k = y t w) →
  s.card*((m+1)*(m+1))*(c*c) < B →
  (∑ t ∈ s, (∑ k ∈ range (m+1), x t k * B^k) *
      ((∑ k ∈ range (w+1), y t k * B^k) + y t w * ∑ k ∈ Ioc w m, B^k)) / B^m % B =
    ∑ t ∈ s, ∑ k ∈ range (m+1), x t k * y t (m-k)

end Domino.Lanes
