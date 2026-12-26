import Growth1324.Upper.Check.Rows.Blocks.SignRange
import Growth1324.Upper.Check.Guards.CoefficientReads

open Packed ExactGap Coefficient
namespace BlockZ

def scaled (r : ℕ) (n : ℤ) : ℚ := n / (2:ℚ)^(40+r)

theorem scaledLE (r : ℕ) (n m : ℤ) : scaled r n ≤ scaled r m ↔ n ≤ m := by
  rw [scaled,scaled,div_le_div_iff_of_pos_right (by positivity),Int.cast_le]

theorem scaledLT (r : ℕ) (n m : ℤ) : scaled r n < scaled r m ↔ n < m := by
  rw [scaled,scaled,div_lt_div_iff_of_pos_right (by positivity),Int.cast_lt]

theorem scaledAdd (r : ℕ) (n m : ℤ) : scaled r n + scaled r m = scaled r (n+m) := by
  simp [scaled,add_div]

theorem scaledPrice (r : ℕ) (w : ℤ) : price w = scaled r (w * base r) := by
  unfold price U scaled base
  rw [pow_add]
  push_cast
  field_simp
  norm_num

theorem scaledTick (r : ℕ) : tick = scaled r (base r) := by
  simpa [tick,price] using scaledPrice r 1

theorem half (r : ℕ) : tick/2 = scaled (r+1) (base r) := by
  rw [scaledTick r,scaled,scaled,← Nat.add_assoc,pow_succ]
  field_simp

theorem twice (r : ℕ) : base (r+1) = 2 * base r := by
  unfold base
  rw [Nat.pow_succ,Int.natCast_mul,mul_comm]
  rfl

theorem nearest (r : ℕ) (n w : ℤ) :
    nearestOK (scaled (r+1) n) (price w) = true ↔
      inside (r+1) (n - w * base (r+1) + base r) := by
  have sub (a b : ℤ) : scaled (r+1) a - scaled (r+1) b = scaled (r+1) (a-b) := by
    simp [scaled,sub_div]
  have neg (a : ℤ) : -scaled (r+1) a = scaled (r+1) (-a) := by simp [scaled,neg_div]
  rw [nearestOK,decide_eq_true_eq,half r,scaledPrice (r+1),neg,sub,scaledLE,scaledLT,inside]
  have := twice r
  omega

theorem ceiling (r : ℕ) (n w : ℤ) :
    ceilingOK (scaled r n) (price w) = true ↔
      inside r (n - w * base r + (base r - 1)) := by
  rw [ceilingOK,decide_eq_true_eq,scaledTick r,scaledPrice r,scaledAdd,scaledLE,scaledLT,inside]
  omega

theorem offsetCeiling (r : ℕ) (n w off : ℤ) :
    ceilingOK (scaled r n + price off) (price w) = true ↔
      inside r (n - w * base r + (off * base r + base r - 1)) := by
  rw [scaledPrice r off,scaledAdd,ceiling]
  rw [show n + off * base r - w * base r + (base r - 1) = n - w * base r + (off * base r + base r - 1) by ring]

def pad (P : Policy) (j : Field) : Bool :=
  decide (j ≠ 0 ∧ P.width ≤ j.val ∧ j.val < 20)

def lo (P : Policy) (r : ℕ) (j : Field) : ℤ :=
  if j = 0 then P.offset * base (r+1) + base (r+1) - 1
  else if j.val < P.width then base r
  else if j.val < 20 then 0 else base (r+1) - 1

def bits (P : Policy) (r : ℕ) (j : Field) := if pad P j then 0 else r+1

theorem field (P : Policy) (r : ℕ) (n w : FreeRound.Vec) (j : Field) :
    fieldOK P (fun i => scaled (r+1) (n i)) w j = true ↔
      (pad P j → w j = 0) ∧
      inside (bits P r j) (n j - w j * base (r+1) + lo P r j) := by
  unfold fieldOK unpack bits lo pad
  by_cases z : j = 0
  · simp [z,offsetCeiling]
  by_cases a : j.val < P.width
  · simp [z,a,not_le.mpr a,nearest]
  by_cases b : j.val < 20
  · simp [z,a,b,le_of_not_gt a]
    have hz : scaled (r+1) (n j) = 0 ↔ n j = 0 := by simp [scaled]
    rw [hz,inside,show base 0 = 1 by rfl]
    by_cases h : w j = 0 <;> simp [h]; omega
  simp [z,a,b,ceiling]

end BlockZ
