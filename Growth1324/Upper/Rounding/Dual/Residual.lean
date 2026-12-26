import Growth1324.Upper.Rounding.Dual.DualRows
import Growth1324.Upper.Reader.History

/-! All actions use the list of edges from the signed kernel, including repeated entries. -/
noncomputable section
namespace Folded
open Signed Signed.Gap.RealGap Finset

variable {I J L K : Type} [Fintype J]

def token (B : Kernel I) (f : Vec I) (i : I) := row f (B i)

theorem row_dot (r : Row I) (A : Mat I J) (x : Vec J) :
    dot (fun j => row (tr A j) r) x = row (mv A x) r := by
  induction r with
  | nil => simp [dot, row]
  | cons p t ih =>
    obtain ⟨i,w⟩ := p
    change dot (fun j => (w : ℝ) * A i j + row (tr A j) t) x =
      (w : ℝ) * dot (A i) x + row (mv A x) t
    rw [← ih]
    simp only [dot, add_mul, sum_add_distrib, mul_sum, mul_assoc]

theorem token_linear (B : Kernel I) (A : Mat I J) (x : Vec J) (i : I) :
    token B (mv A x) i = ∑ j, token B (tr A j) i * x j := by
  exact (row_dot (B i) A x).symm

theorem row_add_mul (r : Row I) (f g : Vec I) (c : ℝ) :
    row (fun i => f i + c * g i) r = row f r + c * row g r := by
  induction r with
  | nil => simp [row]
  | cons p t ih =>
    change (p.2 : ℝ) * (f p.1 + c * g p.1) + row (fun i => f i + c * g i) t =
      ((p.2 : ℝ) * f p.1 + row f t) + c * ((p.2 : ℝ) * g p.1 + row g t)
    rw [ih]
    ring

variable (α : ℝ) (B : Kernel I) (P : Mat I J) (T : Mat J J)

/-- P evaluates the untransformed destination at the queried reserve and state. -/
def residual (i : I) : Vec J := fun j =>
  α * P i j + (1-α) * token B (tr (mm P T) j) i - mm P T i j

theorem residual_action (i : I) (x : Vec J) :
    dot (residual α B P T i) x =
      α * mv P x i + (1-α) * token B (mv P (mv T x)) i - mv P (mv T x) i := by
  rw [← compose, token_linear]
  simp only [residual, dot, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib,
    mul_assoc, mul_sum, mv]

/-- The matrix T Uᵀ. Its second index selects the dual output. -/
def projected (U : Mat L J) : Mat J L := mm T (tr U)

def field (U : Mat L J) (k : L) : Vec I := mv P (tr (projected T U) k)

/-- Computed without forming the residual. -/
def folded (U : Mat L J) (i : I) : Vec L := fun k =>
  α * mv P (U k) i + (1-α) * token B (field P T U k) i - field P T U k i

theorem fold (U : Mat L J) (i : I) :
    mv U (residual α B P T i) = folded α B P T U i := by
  funext k
  change dot (U k) _ = _
  have swap (x y : Vec J) : dot x y = dot y x := by simp only [dot, mul_comm]
  rw [swap, residual_action]
  rfl

/-- A row for every slot, even if several slots refer to one destination. -/
def slots (Φ : Mat I K) : Mat (Fin 8 × I) (Fin 8 × K) :=
  fun i j => if i.1 = j.1 then Φ i.2 j.2 else 0

variable [Fintype K]

theorem eval_slots (Φ : Mat I K) (x : Vec (Fin 8 × K)) (r : Fin 8) (i : I) :
    mv (slots Φ) x (r,i) = ∑ j, Φ i j * x (r,j) := by
  unfold mv dot
  rw [Fintype.sum_prod_type_right]
  simp [slots, ite_mul]

variable {n : ℕ} (e : Contour.Site ≃ Fin n) (b : Scan.Bias)

theorem eight_linear (A : Mat (Reserve n) J) (x : Vec J) (i : Reserve n) :
    row (mv A x) (Scan.B e b i) = ∑ j, row (tr A j) (Scan.B e b i) * x j := by
  exact token_linear (Scan.B e b) A x i

theorem top_free (x : Vec (Reserve n)) (i : Fin n) :
    token (Scan.B e b) x (7,i) = token (Scan.G e b) (fun j => x (7,j)) i := by
  exact Scan.sameFree e b x i

theorem eight_fold (Φ : Mat (Fin n) K) (M : Mat (Fin 8 × K) (Fin 8 × K))
    (U : Mat L (Fin 8 × K)) (r : Fin 8) (i : Fin n) (k : L) :
    mv U (residual α (Scan.B e b) (slots Φ) M (r,i)) k =
      α * (∑ j, Φ i j * U k (r,j)) +
      (1-α) * token (Scan.B e b)
        (fun z => ∑ j, Φ z.2 j * projected M U (z.1,j) k) (r,i) -
      (∑ j, Φ i j * projected M U (r,j) k) := by
  have eq : field (slots Φ) M U k =
      fun z => ∑ j, Φ z.2 j * projected M U (z.1,j) k := by
    funext z
    exact eval_slots Φ _ z.1 z.2
  rw [fold, folded, eq, eval_slots]

end Folded
