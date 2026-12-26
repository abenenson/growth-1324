import Growth1324.Upper.Rounding.Order.PackingGuards

/-! Integer matrix contraction and biased feature evaluation. -/
namespace Folded.Order.Arithmetic
open Contour Error Finset Packed

abbrev Table (I J : Type) := I → J → ℤ

/-- The integer is an exact numerator, before any rounding. -/
def Rep (s : ℕ) (p : ℤ) (x : ℝ) : Prop := (p : ℝ) = 2^s * x

variable {s t : ℕ} {a b : ℤ} {x y : ℝ} {J K L : Type}

theorem decoded (s : ℕ) (a : ℤ) : Rep s a ((a : ℝ) / 2^s) := by
  exact (mul_div_cancel₀ _ (pow_ne_zero s (two_ne_zero : (2:ℝ) ≠ 0))).symm

theorem times (ha : Rep s a x) (hb : Rep t b y) : Rep (s+t) (a*b) (x*y) := by
  unfold Rep at *
  rw [Int.cast_mul, ha, hb, pow_add, mul_mul_mul_comm]

theorem minus (ha : Rep s a x) (hb : Rep s b y) : Rep s (a-b) (x-y) := by
  unfold Rep at *
  rw [Int.cast_sub, ha, hb, mul_sub]

theorem raiseBy (t : ℕ) (ha : Rep s a x) : Rep (t+s) (2^t*a) x := by
  unfold Rep at *
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ha, pow_add, mul_assoc]

theorem totalRep [Fintype J] {p : J → ℤ} {f : Folded.Vec J}
    (h : ∀ j, Rep s (p j) (f j)) : Rep s (∑ j, p j) (∑ j, f j) := by
  unfold Rep at *
  rw [Int.cast_sum, mul_sum]
  exact sum_congr rfl fun j _ => h j

theorem coeff (ha : Rep (90+s) a x) : Coefficient x (rd s .nearest a) := by
  refine ⟨s,a,?_,rfl⟩
  unfold Rep at ha
  rw [div_eq_iff (pow_ne_zero s (two_ne_zero : (2:ℝ) ≠ 0)), ha, pow_add]
  ring

variable [Fintype J] (A : Table J J) (C : Table L J)

/-- Row i of A against row k of C. All columns participate. -/
def cross (i : J) (k : L) : ℤ := ∑ d, A i d * C k d

def closeCoeff (s : ℕ) (i : J) (k : L) := rd s .nearest (cross A C i k)

variable {T : Mat J J} {U : Mat L J}

theorem project_exact (hT : ∀ i d, Rep 40 (A i d) (T i d))
    (hU : ∀ k d, Rep (50+s) (C k d) (U k d)) (i : J) (k : L) :
    Rep (90+s) (cross A C i k) (projected T U i k) := by
  rw [show 90+s = 40+(50+s) by omega]
  exact totalRep fun d => times (hT i d) (hU k d)

theorem close_exact (hT : ∀ i d, Rep 40 (A i d) (T i d))
    (hU : ∀ k d, Rep (50+s) (C k d) (U k d)) (i : J) (k : L) :
    Coefficient (projected T U i k) (closeCoeff A C s i k) := by
  exact coeff (project_exact A C hT hU i k)

variable [Fintype K] {n : ℕ} (e : Site ≃ Fin n) (pick : K ↪ Fin 26) (B : Book)

def literal (i : Fin n) (j : K) : ℕ :=
  (B.phi (e.symm i))[(pick j).val]?.getD 0

/-- The correction is paid once for the active columns of the chosen row. -/
def biased (v : K → ℕ) (c : K → ℤ) : ℤ :=
  (∑ j, (v j : ℤ) * c j) - 2^42 * ∑ j, c j

theorem corrected (v : K → ℕ) (c : K → ℤ) :
    biased v c = ∑ j, ((v j : ℤ) - 2^42) * c j := by
  simp only [biased, sub_mul, sum_sub_distrib, mul_sum]

theorem raw_exact (i : Fin n) (c : K → ℤ) :
    (biased (literal e pick B i) c : ℝ) = 2^40 * ∑ j, features e pick B i j * c j := by
  rw [corrected, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Int.cast_mul, ← mul_assoc]
  exact congrArg (· * (c j : ℝ)) (by
    simp only [features, literal, Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
    rw [mul_div_cancel₀ _ (pow_ne_zero 40 (two_ne_zero : (2:ℝ) ≠ 0))])

theorem dot_product (i : Fin n) (c : K → ℤ) {f : Folded.Vec K}
    (hc : ∀ j, Coefficient (f j) (c j)) {u : ℤ}
    (hu : u = rd 60 .nearest (biased (literal e pick B i) c)) :
    Product (features e pick B i) f u := by
  exact ⟨c,_,hc,raw_exact e pick B i c,hu⟩

/-- Select the active rows only after the full contraction. -/
theorem product_at (s : ℕ) (hT : ∀ i d, Rep 40 (A i d) (T i d))
    (hU : ∀ k d, Rep (50+s) (C k d) (U k d))
    (row : K → J) (k : L) (i : Fin n) {u : ℤ}
    (hu : u = rd 60 .nearest
      (biased (literal e pick B i) (fun j => closeCoeff A C s (row j) k))) :
    Product (features e pick B i) (fun j => projected T U (row j) k) u := by
  exact dot_product e pick B i _ (fun j => close_exact A C hT hU (row j) k) hu

end Folded.Order.Arithmetic
