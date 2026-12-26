import Growth1324.Upper.Check.Contours.Close.CloseChecks
import Growth1324.Upper.Check.Walks.TableTree

/-! Packed linear combinations with lanes of 256 bits, and fields of a row that was cut out of a
packed number. -/
namespace PacketFields
open Packed Word22 Assembly
open CloseRule (cut)

def lift (n : ℕ) : ℤ := pack 256 n fun _ => 2^200

theorem sum_fin (n : ℕ) (f : ℕ → ℤ) : ∑ p : Fin n, f p.val = total n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Fin.sum_univ_castSucc,total,← ih]; rfl

def pos {k : ℕ} (c : Col k) : ℕ := (finProdFinEquiv c).val

theorem pos_eq {k : ℕ} (c : Col k) : pos c = c.2.val + k*c.1.val := rfl

theorem sum_pos (k : ℕ) (f : ℕ → ℤ) : ∑ c : Col k, f (pos c) = total (8*k) f :=
  (Equiv.sum_comp finProdFinEquiv fun p : Fin (8*k) => f p.val).trans (sum_fin _ f)

theorem total_abs {f : Vec} {c : ℤ} {n : ℕ} (h : ∀ j, j < n → |f j| ≤ c) : |total n f| ≤ n*c := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have a := ih fun j hj => h j (by omega)
    have b := h n (by omega)
    rw [total]
    push_cast
    linarith [abs_add_le (total n f) (f n)]

/-- A packed linear combination read at lane `q`. -/
theorem lane {n K : ℕ} {a : Vec} {f : ℕ → Vec} {q : ℕ} (hq : q < n) (hK : K ≤ 2^8)
    (ha : ∀ j, j < K → |a j| ≤ 2^127) (hf : ∀ j, j < K → ∀ i, i < n → |f j i| ≤ 2^63) :
    valueAt 256 q (2^200) (total K (fun j => a j * pack 256 n (f j)) + lift n).toNat =
      total K fun j => a j * f j q := by
  have fits : Fits 256 n fun i => (total K fun j => a j * f j i) + 2^200 := by
    intro i hi
    have b : |total K fun j => a j * f j i| ≤ K*(2^127*2^63) := total_abs fun j hj => by
      rw [abs_mul]
      exact mul_le_mul (ha j hj) (hf j hj i hi) (abs_nonneg _) (by positivity)
    have c : (K : ℤ)*(2^127*2^63) ≤ 2^8*(2^127*2^63) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (by positivity)
    have d := abs_le.mp (b.trans c)
    norm_num [base] at d ⊢
    constructor <;> linarith [d.1,d.2]
  have e : (((total K (fun j => a j * pack 256 n (f j)) + lift n).toNat : ℕ) : ℤ) =
      pack 256 n fun i => (total K fun j => a j * f j i) + 2^200 := by
    rw [lift,← linear,← pack_add]
    exact Int.toNat_of_nonneg (CloseRule.pack_nonneg fits)
  exact read (b := 2^200) e fits hq

theorem field_cut (W s n i j : ℕ) (hj : j < n) :
    (cut W (s*n) i >>> (s*j)) % 2^s = (W >>> (s*(n*i+j))) % 2^s := by
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [cut,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases hb : b < s
  · have a : s*j+b < s*n :=
      lt_of_lt_of_le (by rw [Nat.mul_succ]; omega) (Nat.mul_le_mul_left s (Nat.succ_le_of_lt hj))
    have e : s*n*i+(s*j+b) = s*(n*i+j)+b := by ring
    simp only [hb,a,e,decide_true,Bool.true_and]
  · simp only [hb,decide_false,Bool.false_and]

end PacketFields
