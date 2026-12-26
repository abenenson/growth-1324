import Growth1324.Upper.Rounding.Packed.Projection
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Filter.AtTopBot.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A packed word of rounded dot products, computed with one multiplication per feature.

Coefficients are signed, so each column stores them with a bias `β`, and the features carry
their own bias `p`. `fix` corrects for `p` and `ones` for `β`. The subtraction is the
truncated one on naturals. `raw_eq` shows that it never truncates, and `room` gives both the
sign guard and the carry guard of every lane from bounds on the fields. -/
namespace CloseRule
open Packed

def dot (x g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => dot x g j + x j * g j

/-- The packed constants of one tier. -/
structure Kit where
  col : List ℕ
  fix : ℕ
  ones : ℕ
  mask : ℕ
  lift : ℕ

def Kit.at (k : Kit) (j : ℕ) : ℕ := k.col.getD j 0

variable (k : Kit) (t K : ℕ) (x : ℕ → ℕ)

def raw : ℕ := k.fix + dot x k.at K - k.ones * dot x (fun _ => 1) K

/-- All lanes at once: one shift, then the bias of the plan. -/
def word : ℕ := masked t (raw k K x) k.mask + k.lift

/-- What the constants stand for. `c j l` is the coefficient of feature `j` in lane `l`. -/
structure Kit.Is (s n : ℕ) (p β b B : ℤ) (m : ℕ → Mode) (c : ℕ → ℕ → ℤ) : Prop where
  col : ∀ j, j < K → (k.at j : ℤ) = pack s n (fun l => c j l + β)
  fix : (k.fix : ℤ) = pack s n fun l => base t * b + delta t (m l) - p * total K (fun j => c j l)
  ones : (k.ones : ℤ) = pack s n fun _ => β
  mask : k.mask = low s n t
  lift : (k.lift : ℤ) = pack s n fun _ => B - b

/-- The exact number in lane `l` before rounding. -/
def exact (p : ℤ) (c : ℕ → ℕ → ℤ) (l : ℕ) : ℤ := total K fun j => ((x j : ℤ) - p) * c j l

variable {k t K x} {s n a : ℕ} {p β b B X C : ℤ} {m : ℕ → Mode} {c : ℕ → ℕ → ℤ}

theorem total_congr {f g : Vec} (h : ∀ j, j < K → f j = g j) : total K f = total K g := by
  induction K with
  | zero => rfl
  | succ K ih => rw [total,total,ih fun j hj => h j (by omega),h K (by omega)]

theorem dot_cast (x g : ℕ → ℕ) (K : ℕ) :
    (dot x g K : ℤ) = total K fun j => (x j : ℤ) * g j := by
  induction K with
  | zero => rfl
  | succ K ih => rw [dot,total,Nat.cast_add,Nat.cast_mul,ih]

theorem shift (u v : Vec) (p β : ℤ) (K : ℕ) :
    total K (fun j => u j * (v j + β)) - p * total K v =
      total K (fun j => (u j - p) * v j) + total K (fun j => u j * 1) * β := by
  induction K with
  | zero => simp [total]
  | succ K ih =>
    simp only [total] at ih ⊢
    linarith [ih]

theorem pack_nonneg {f : Vec} (h : Fits s n f) : 0 ≤ pack s n f := by
  rw [← fits_cast h]
  exact Int.natCast_nonneg _

/-- The truncated subtraction is exact, and each lane holds its rounded input. -/
theorem raw_eq (h : k.Is t K s n p β b B m c)
    (fit : Fits s n (adjusted t b m (exact K x p c))) :
    (raw k K x : ℤ) = pack s n (adjusted t b m (exact K x p c)) := by
  have prod : (dot x k.at K : ℤ) =
      pack s n fun l => total K fun j => (x j : ℤ) * (c j l + β) := by
    rw [dot_cast,linear s n K (fun j => (x j : ℤ)) (fun j l => c j l + β)]
    exact total_congr fun j hj => by rw [h.col j hj]
  have side : (k.ones : ℤ) * (dot x (fun _ => 1) K : ℕ) =
      pack s n fun _ => total K (fun j => (x j : ℤ) * 1) * β := by
    rw [dot_cast,h.ones,pack_mul,Int.mul_comm]
    rfl
  have sum : (k.fix : ℤ) + (dot x k.at K : ℕ) =
      pack s n (adjusted t b m (exact K x p c)) + k.ones * (dot x (fun _ => 1) K : ℕ) := by
    rw [prod,side,h.fix,← pack_add,← pack_add]
    refine pack_eq fun l _ => ?_
    have e := shift (fun j => (x j : ℤ)) (fun j => c j l) p β K
    simp only [adjusted,exact]
    linarith [e]
  have low := pack_nonneg fit
  have le : k.ones * dot x (fun _ => 1) K ≤ k.fix + dot x k.at K := by
    zify
    linarith
  rw [raw,Nat.cast_sub le,Nat.cast_add,Nat.cast_mul]
  linarith

theorem encodes (ht : t ≤ s) (h : k.Is t K s n p β b B m c)
    (fit : Fits s n (adjusted t b m (exact K x p c))) :
    Encodes s n B (fun l => rd t (m l) (exact K x p c l)) (word k t K x) := by
  unfold Encodes word
  rw [Nat.cast_add,h.mask,signed ht fit (raw_eq h fit),h.lift,← pack_add]
  refine pack_eq fun l _ => ?_
  have e : adjusted t b m (exact K x p c) l / base t =
      rd t (m l) (exact K x p c l) + b := by
    unfold adjusted rd
    exact Int.add_mul_ediv_left _ _ (Int.ne_of_gt (base_pos t))
  rw [e]
  ring

theorem bound (l : ℕ) (hx : ∀ j, j < K → |(x j : ℤ) - p| ≤ X) (hX : 0 ≤ X)
    (hc : ∀ j, j < K → |c j l| ≤ C) : |exact K x p c l| ≤ K * (X * C) := by
  unfold exact
  induction K with
  | zero => simp [total]
  | succ K ih =>
    have a := ih (fun j hj => hx j (by omega)) (fun j hj => hc j (by omega))
    have e : |((x K : ℤ) - p) * c K l| ≤ X * C := by
      rw [abs_mul]
      exact mul_le_mul (hx K (by omega)) (hc K (by omega)) (abs_nonneg _) hX
    rw [total]
    refine (abs_add_le _ _).trans ?_
    push_cast
    linarith

/-- No lane is negative before the shift, and none carries into the next one. -/
theorem room {y : ℤ} {l : ℕ} (hy : |y| + base t ≤ base t * b) (hs : 2 * (base t * b) ≤ base s) :
    0 ≤ y + delta t (m l) + base t * b ∧ y + delta t (m l) + base t * b < base s := by
  have d := offset_lt t (m l)
  have e := abs_le.mp (show |y| ≤ base t * b - base t by linarith)
  constructor <;> linarith [e.1,e.2,d.1,d.2]

theorem fits (hy : ∀ l, l < n → |exact K x p c l| + base t ≤ base t * b)
    (hs : 2 * (base t * b) ≤ base s) : Fits s n (adjusted t b m (exact K x p c)) :=
  fun l hl => room (hy l hl) hs

/-- The rounded lanes also keep to the narrower field of the plan. -/
theorem out {y : ℤ} {o : Mode} (hy : |y| + base t ≤ base t * b) (hb : b ≤ B)
    (ha : b + B ≤ base a) : 0 ≤ rd t o y + B ∧ rd t o y + B < base a := by
  have d := offset_lt t o
  have pos := base_pos t
  have e := abs_le.mp (show |y| ≤ base t * b - base t by linarith)
  have lo : -b ≤ rd t o y := by
    unfold rd
    rw [Int.le_ediv_iff_mul_le pos]
    linarith [e.1,d.1]
  have hi : rd t o y < b := by
    unfold rd
    rw [Int.ediv_lt_iff_lt_mul pos]
    linarith [e.2,d.2]
  constructor <;> linarith

/-- Upward rounding after scaling by 2^30 and shifting by 60 equals upward rounding with a shift of 30. -/
theorem up_scaled (u : ℤ) : rd 60 .up (2^30 * u) = rd 30 .up u := by
  simp only [rd,delta,base]
  norm_num
  omega

theorem rd_zero (o : Mode) : rd t o 0 = 0 := by
  have h := exact_multiple t 0 o
  rwa [Int.mul_zero] at h

end CloseRule
