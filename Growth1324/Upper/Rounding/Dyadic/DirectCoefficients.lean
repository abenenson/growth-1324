import Growth1324.Upper.Rounding.Dyadic.MatrixProduct

/-! Direct coefficients and strict signed packed readback. -/
namespace Folded.Order.Arithmetic
open Contour Error Finset Packed

variable {J K L : Type} [Fintype J] (A : Table J J) (C : Table L J)
    {T : Mat J J} {U : Mat L J}

/-- Align the alpha term with the unrounded contraction at the common exponent. -/
def directNum (i : J) (k : L) :=
  2^10 * (424128020 * C k i) - cross A C i k

def directCoeff (s : ℕ) (i : J) (k : L) := rd s .nearest (directNum A C i k)

theorem alpha_rep : Rep 30 424128020 (alpha : ℝ) := by
  norm_num [Rep, alpha]

theorem direct_exact {s : ℕ} (hT : ∀ i d, Rep 40 (A i d) (T i d))
    (hU : ∀ k d, Rep (50+s) (C k d) (U k d)) (i : J) (k : L) :
    Coefficient ((alpha : ℝ)*U k i - projected T U i k) (directCoeff A C s i k) := by
  have aligned := raiseBy 10 (times alpha_rep (hU k i))
  rw [show 10+(30+(50+s)) = 90+s by omega] at aligned
  exact coeff (minus aligned (project_exact A C hT hU i k))

/-- A packed operation with one field selected for inspection. -/
structure Slice where
  stride : ℕ
  count : ℕ
  lane : ℕ
  fields : Packed.Vec
  modes : ℕ → Mode
  bias : ℤ
  input : ℤ
  biasWord : ℤ
  offsets : ℕ
  mask : ℕ

def result (R : Slice) (t : ℕ) : ℤ :=
  valueAt R.stride R.lane R.bias (roundInt t R.input R.biasWord R.offsets R.mask)

def fitsAll (s n : ℕ) (f : Packed.Vec) : Bool :=
  decide (∀ j : Fin n, 0 ≤ f j.val ∧ f j.val < base s)

theorem fits_of {s n : ℕ} {f : Packed.Vec} (ok : fitsAll s n f = true) : Fits s n f := by
  unfold fitsAll at ok
  exact fun i hi => of_decide_eq_true ok ⟨i,hi⟩

/-- Both checks range over every lane including unrelated modes. -/
def readOK (R : Slice) (t : ℕ) (z : ℤ) : Bool :=
  decide (t < R.stride ∧ R.lane < R.count ∧ R.modes R.lane = .nearest ∧
    R.fields R.lane = z ∧ R.input = pack R.stride R.count R.fields ∧
    R.biasWord = pack R.stride R.count (fun _ => R.bias) ∧
    (R.offsets : ℤ) = pack R.stride R.count (fun j => delta t (R.modes j)) ∧
    R.mask = low R.stride R.count t ∧
    fitsAll R.stride R.count (fun j => R.fields j + base t * R.bias) = true ∧
    fitsAll R.stride R.count (adjusted t R.bias R.modes R.fields) = true)

theorem read_ok {R : Slice} {t : ℕ} {z : ℤ} (h : readOK R t z = true) :
    result R t = rd t .nearest z := by
  unfold readOK at h
  obtain ⟨ht,hl,hm,rfl,hx,hb,ho,mask,pre,post⟩ := of_decide_eq_true h
  exact nearest_read ht hx hb ho mask (fits_of pre) (fits_of post) hl hm

theorem no_carry {R : Slice} {t : ℕ} {z : ℤ} (h : readOK R t z = true)
    (j : ℕ) (hj : j < R.count) :
    R.fields j + delta t (R.modes j) + base t * R.bias < base R.stride := by
  unfold readOK at h
  obtain ⟨_,_,_,_,_,_,_,_,_,post⟩ := of_decide_eq_true h
  exact (fits_of post j hj).2

structure Boundary where
  dotWord : Slice
  tokenWord : Slice
  sumWord : Slice

def scaledToken (u : ℤ) : ℤ := ((Q : ℤ) - 424128020) * u

def boundaryOK (R : Boundary) (z u x : ℤ) : Bool :=
  decide (readOK R.dotWord 60 z = true ∧ readOK R.tokenWord 30 (scaledToken u) = true ∧
    readOK R.sumWord 0 (result R.tokenWord 30 + result R.dotWord 60) = true ∧
    x = result R.sumWord 0)

theorem joint {R : Boundary} {z u x : ℤ} (ok : boundaryOK R z u x = true) :
    x = combine u (rd 60 .nearest z) := by
  unfold boundaryOK at ok
  obtain ⟨hp,hu,ha,rfl⟩ := of_decide_eq_true ok
  rw [read_ok ha, zero_shift, read_ok hu, read_ok hp]
  rfl

variable [Fintype K] {n : ℕ} (e : Site ≃ Fin n) (pick : K ↪ Fin 26) (B : Book)

theorem direct_at (s : ℕ) (hT : ∀ i d, Rep 40 (A i d) (T i d))
    (hU : ∀ k d, Rep (50+s) (C k d) (U k d))
    (row : K → J) (k : L) (i : Fin n) {u x : ℤ} {R : Boundary}
    (ok : boundaryOK R (biased (literal e pick B i)
      (fun j => directCoeff A C s (row j) k)) u x = true) :
    Direct (features e pick B i) (fun j => U k (row j))
      (fun j => projected T U (row j) k) u x := by
  exact ⟨_,dot_product e pick B i _ (fun j => direct_exact A C hT hU (row j) k) rfl,joint ok⟩

end Folded.Order.Arithmetic
