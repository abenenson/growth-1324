import Growth1324.Upper.Check.Payments.Rows.SignedFields
import Growth1324.Upper.Rounding.Packed.Square

open Packed
namespace BlockZ

/-- t bits below the sign. Unselected positions are still biased. -/
def bias (t n : ℕ) := pack (t+1) n (fun _ => base t)
def mask (t n : ℕ) (sel : ℕ → Bool) (w : ℕ → ℕ) :=
  digits (t+1) n fun i => if sel i then 2^(t+1) - 2^(w i) else 0
def target (t n : ℕ) (sel : ℕ → Bool) :=
  digits (t+1) n fun i => if sel i then 2^t else 0
def test (p c : ℤ) (m a : ℕ) := decide ((p+c).toNat &&& m = a)
def inside (w : ℕ) (x : ℤ) := 0 ≤ x ∧ x < base w

theorem digit {d t w : ℕ} (hd : d < 2^(t+1)) (hw : w ≤ t) :
    d &&& (2^(t+1) - 2^w) = 2^t ↔ 2^t ≤ d ∧ d < 2^t + 2^w := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hw
  have p := Nat.two_pow_pos w
  have m : 2^(w+k+1) - 2^w = (2^(k+1)-1) <<< w := by
    rw [Nat.shiftLeft_eq,Nat.sub_mul,one_mul,mul_comm,← pow_add,Nat.add_assoc]
  have b : d / 2^w < 2^(k+1) := by
    rw [Nat.div_lt_iff_lt_mul p,mul_comm,← pow_add,← Nat.add_assoc]
    exact hd
  have a := top_piece (Nat.mod_lt d p) b
  rw [Nat.mod_add_div,← m] at a
  rw [a,pow_add 2 w k,Nat.mul_right_inj p.ne',Nat.div_eq_iff p,Nat.mul_comm (2^k)]
  omega

theorem unique {s n : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ i, i < n → f i < 2^s) (hg : ∀ i, i < n → g i < 2^s) :
    digits s n f = digits s n g ↔ ∀ i, i < n → f i = g i := by
  induction n generalizing f g with
  | zero => simp [digits]
  | succ n ih =>
    rw [digits,digits,PayPack.splitEq (hf 0 (by omega)) (hg 0 (by omega)),
      ih (f := fun i => f (i+1)) (g := fun i => g (i+1))
        (fun i hi => hf _ (by omega)) (fun i hi => hg _ (by omega))]
    constructor
    · rintro ⟨h,r⟩ (_|i) hi
      · exact h
      exact r i (by omega)
    exact fun h => ⟨h _ (by omega),fun i hi => h _ (by omega)⟩
/-- For a packed word with fitting entries and admissible selected widths, biasing gives a nonnegative word and the mask test checks precisely the selected ranges. -/
theorem range {t n : ℕ} {p : ℤ} {f : Packed.Vec} (sel : ℕ → Bool) (w : ℕ → ℕ)
    (hp : p = pack (t+1) n f)
    (fit : ∀ i, i < n → |f i| < base t)
    (width : ∀ i, i < n → sel i → w i ≤ t) :
    0 ≤ p + bias t n ∧
    (test p (bias t n) (mask t n sel w) (target t n sel) = true ↔
      ∀ i, i < n → sel i → inside (w i) (f i)) := by
  have fits : Fits (t+1) n (fun i => f i + base t) := by
    intro i hi
    have g := abs_lt.mp (fit i hi)
    dsimp only
    unfold base at *
    rw [Nat.pow_succ,Int.natCast_mul]
    omega
  have eq : p + bias t n = (digits (t+1) n (fun i => (f i + base t).toNat) : ℤ) := by
    rw [hp,bias,← pack_add,fits_cast fits]
  have d (i : ℕ) (hi : i < n) : (f i + base t).toNat < 2^(t+1) := by
    have h := (fits i hi).2
    have := Nat.two_pow_pos (t+1)
    dsimp only at h
    unfold base at *
    omega
  have m (i : ℕ) (_ : i < n) :
      (if sel i then 2^(t+1) - 2^(w i) else 0) < 2^(t+1) := by
    have pw := Nat.two_pow_pos (w i)
    have pt := Nat.two_pow_pos (t+1)
    split <;> omega
  have a (i : ℕ) (_ : i < n) : (if sel i then 2^t else 0) < 2^(t+1) := by
    have := Nat.two_pow_pos t
    rw [Nat.pow_succ]
    split <;> omega
  refine ⟨eq.symm ▸ Int.natCast_nonneg _,?_⟩
  rw [test,decide_eq_true_eq,eq,Int.toNat_natCast,mask,target,digits_and d m,
    unique (fun i hi => Nat.and_le_left.trans_lt (d i hi)) a]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  by_cases h : sel i
  · simp only [h,ite_true,true_implies,digit (d i hi) (width i hi h),inside]
    have := (fits i hi).1
    dsimp only at this
    unfold base at *
    omega
  simp [h]

theorem zeroTest {s n : ℕ} {f : Packed.Vec} (fit : ∀ i, i < n → |f i| < base s) :
    pack s n f = 0 ↔ ∀ i, i < n → f i = 0 := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack]
    let v := pack s n (fun i => f (i+1))
    have tail := ih (f := fun i => f (i+1)) fun i hi => fit _ (by omega)
    constructor
    · intro e
      have z : v = 0 := by
        by_contra hn
        have h : (1 : ℤ) ≤ |v| := by have := abs_pos.mpr hn; omega
        have u := mul_le_mul_of_nonneg_left h (base_pos s).le
        rw [mul_one,← abs_of_pos (base_pos s),← abs_mul] at u
        have b : base s * v = -f 0 := by change f 0 + base s * v = 0 at e; omega
        rw [b,abs_neg,abs_of_pos (base_pos s)] at u
        exact (fit 0 (by omega)).not_ge u
      change f 0 + base s * v = 0 at e
      rw [z,mul_zero,add_zero] at e
      rintro (_|i) hi
      · exact e
      exact tail.mp z i (by omega)
    intro h
    rw [h 0 (by omega),tail.mpr (fun i hi => h _ (by omega)),mul_zero,add_zero]

end BlockZ
