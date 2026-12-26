import Growth1324.Upper.Check.Payments.Columns.ColumnReceipts

namespace PayShift
open PayPack

/-- Shift the magnitude and restore the sign, even for a malformed biased field. -/
def scale (bits : ℕ) (z : ℤ) : ℤ :=
  let v : ℤ := Nat.shiftLeft z.natAbs bits
  if z < 0 then -v else v

theorem scale_eq (bits : ℕ) (z : ℤ) : scale bits z = Packed.base bits * z := by
  unfold scale Packed.base
  rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Int.natCast_mul, mul_comm _ z]
  split
  · next h => rw [Int.ofNat_natAbs_of_nonpos (le_of_lt h),neg_mul,neg_neg]
  · next h => rw [Int.ofNat_natAbs_of_nonneg (le_of_not_gt h)]

def combine (s k : ℕ) (l r : Cell) : Cell :=
  (l.1 + scale (s*k) r.1, max l.2 r.2)

theorem combine_eq (s k : ℕ) (l r : Cell) :
    combine s k l r = PayPack.combine s k l r := by
  unfold combine PayPack.combine
  rw [scale_eq]

/-- Pass the absolute starting index to both halves. The left length fixes the shift. -/
def build (s : ℕ) (β : ℤ) (f : Packed.Vec) : ℕ → ℕ → ℕ → Cell
  | 0, _, _ => (0,0)
  | fuel+1, n, a =>
    if n = 0 then (0,0) else if n = 1 then (f a + β, |f a|) else
    let k := n/2
    combine s k (build s β f fuel k a) (build s β f fuel (n-k) (a+k))

theorem build_eq (s : ℕ) (β : ℤ) (f : Packed.Vec) (fuel n a : ℕ) :
    build s β f fuel n a = tree s β fuel n (fun i => f (a+i)) := by
  induction fuel generalizing n a with
  | zero => rfl
  | succ fuel ih =>
    rw [build,tree]
    split
    · rfl
    split
    · rfl
    simp only [combine_eq,ih,Nat.add_assoc]

def balanced (s : ℕ) (β : ℤ) (n : ℕ) (f : Packed.Vec) := build s β f n n 0

theorem balanced_eq (s : ℕ) (β : ℤ) (n : ℕ) (f : Packed.Vec) :
    balanced s β n f = tree s β n n f := by
  simp only [balanced,build_eq,Nat.zero_add]

def source (s n : ℕ) (β : ℤ) (f : Packed.Vec) (c : Cell) :=
  decide (c = balanced s β n f ∧ c.2 ≤ β ∧ c.2 + β < Packed.base s)

theorem source_eq (s n : ℕ) (β : ℤ) (f : Packed.Vec) (c : Cell) :
    source s n β f c = PayPack.source s n β f c := by
  simp only [source,PayPack.source,balanced_eq]

def ones (s n : ℕ) (o : ℤ) := decide (o = (balanced s 0 n (fun _ => 1)).1)

theorem ones_eq (s n : ℕ) (o : ℤ) : ones s n o = onesOK s n o := by
  simp only [ones,onesOK,balanced_eq]

def column {n : ℕ} (s : ℕ) (β : ℤ) (a : Fin n → FreeRound.Vec) (r : Row) (j : Fin 26) :=
  source s n β (fun i => extend a i j) (r j)

theorem column_eq {n : ℕ} (s : ℕ) (β : ℤ) (a : Fin n → FreeRound.Vec) (r : Row) :
    column s β a r = columnOK s β a r := by
  funext j
  exact source_eq _ _ _ _ _

end PayShift
