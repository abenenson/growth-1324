import Growth1324.Upper.Rounding.Error.NearestStep
import Growth1324.Upper.Rounding.Error.NormBudget

/-! From local nearest operations to the dual lift on the actual signed kernels. -/
noncomputable section
namespace Folded.Error
open Contour Signed Finset

variable {K L D : Type} [Fintype K] {n : ℕ}
  (e : Site ≃ Fin n) (b : Scan.Bias) (a : State → ℕ) (Φ : Mat (Fin n) K)

/-- Combine the direct part before the nearest coefficient/product shifts. -/
def Direct (φ w t : Vec K) (u x : ℤ) : Prop :=
  ∃ p, Product φ (fun j => (alpha : ℝ)*w j - t j) p ∧ x = combine u p

theorem direct_error {φ w t : Vec K} {v : ℝ} {u x : ℤ}
    (mass : ∑ j, |φ j| ≤ 104) (h : Direct φ w t u x) (hv : err v u ≤ 41/16) :
    err ((alpha : ℝ)*dot φ w + (1-(alpha : ℝ))*v - dot φ t) x ≤ 3 := by
  obtain ⟨p,hp,rfl⟩ := h
  have he := residual_error hv (product_error mass hp)
  have eq : dot φ (fun j => (alpha : ℝ)*w j - t j) = (alpha : ℝ)*dot φ w - dot φ t := by
    simp only [dot, mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [eq] at he
  rw [add_comm, add_sub_assoc]
  exact he

/-- The projected input, local steps and final direct summand for one reserve field. -/
def ReserveField (T : Mat (Fin 8 × K) (Fin 8 × K)) (W₀ : Mat L (Fin 8 × K))
    (k : L) (x : Reserve n → ℤ) : Prop :=
  ∃ (F : Reserve n → ℤ) (U : Fin 8 → State → ℤ),
    (∀ z, Product (Φ z.2) (fun j => projected T W₀ (z.1,j) k) (F z)) ∧
    Eight e a F U ∧ ∀ r i, Direct (Φ i) (fun j => W₀ k (r,j))
      (fun j => projected T W₀ (r,j) k) (U r (Scan.init e i)) (x (r,i))
/-- Under the parsed weight, feature mass and reserve operation hypotheses, the folded field error is at most three ticks. -/
theorem reserve_X (T : Mat (Fin 8 × K) (Fin 8 × K)) (W₀ : Mat L (Fin 8 × K))
    (k : L) (x : Reserve n → ℤ) (hw : Parsed b a)
    (mass : ∀ i, ∑ j, |Φ i j| ≤ 104) (h : ReserveField e a Φ T W₀ k x)
    (z : Reserve n) :
    err (folded alpha (Scan.B e b) (slots Φ) T W₀ z k) (x z) ≤ 3 := by
  obtain ⟨F,U,hf,hu,hp⟩ := h
  obtain ⟨r,i⟩ := z
  rw [← fold, eight_fold]
  apply direct_error (mass i) (hp r i)
  rw [← boundary]
  exact eight_error e b a _ (parsed_weight b a hw) hu
    (fun t => product_error (mass t.2) (hf t)) _ _

/-- Free fields omit reserve indexing and reserve shifts, retaining the arithmetic rounding shifts. -/
def FreeField (T : Mat K K) (W₀ : Mat L K) (k : L) (x : Fin n → ℤ) : Prop :=
  ∃ (F : Fin n → ℤ) (U : State → ℤ),
    (∀ i, Product (Φ i) (tr (projected T W₀) k) (F i)) ∧
    Free e a F U ∧ ∀ i, Direct (Φ i) (W₀ k) (tr (projected T W₀) k)
      (U (Scan.init e i)) (x i)
/-- Under the parsed weight, feature mass and free operation hypotheses, the folded field error is at most three ticks. -/
theorem free_X (T : Mat K K) (W₀ : Mat L K) (k : L) (x : Fin n → ℤ) (hw : Parsed b a)
    (mass : ∀ i, ∑ j, |Φ i j| ≤ 104) (h : FreeField e a Φ T W₀ k x) (i : Fin n) :
    err (folded alpha (Scan.G e b) Φ T W₀ i k) (x i) ≤ 3 := by
  obtain ⟨F,U,hf,hu,hp⟩ := h
  exact direct_error (mass i) (hp i) (free_error e b a (field Φ T W₀ k)
    (parsed_weight b a hw) hu (fun j => product_error (mass j) (hf j)) i)

variable [DecidableEq K] [Fintype D]

/-- Lift from local operations and raw tests given the guard, parsed weights, mass and dimension bounds, and a lower bound on slack. -/
theorem reserve_checked (T : Mat (Fin 8 × K) (Fin 8 × K)) (H Z : Mat D (Fin 8 × K))
    (σ η : Vec (Fin 8 × K)) (V : Vec (Reserve n)) (h : Guard σ η)
    (hw : Parsed b a) (mass : ∀ i, ∑ j, |Φ i j| ≤ 104)
    (hm : Fintype.card (D ⊕ (Fin 8 × K)) ≤ 174)
    (X : Reserve n → D ⊕ (Fin 8 × K) → ℤ) (s : Reserve n → ℤ)
    (localOps : ∀ k, ReserveField e a Φ T (W (reserve 8 K) H η Z) k (fun i => X i k))
    (lower : ∀ i, units (s i) ≤ slack alpha (Scan.B e b) V i)
    (test : ∀ i, Test (X i) (s i)) :
    Lift (reserve 8 K) H σ alpha (Scan.B e b) (slots Φ) T V := by
  exact checked _ H Z σ η _ _ T V h hm X s lower test fun i k =>
    reserve_X e b a Φ T _ k _ hw mass (localOps k) i

/-- Free analogue with the identity difference and the unshifted kernel. -/
theorem free_checked (T : Mat K K) (H Z : Mat D K) (σ η : Vec K) (V : Vec (Fin n))
    (h : Guard σ η) (hw : Parsed b a) (mass : ∀ i, ∑ j, |Φ i j| ≤ 104)
    (hm : Fintype.card (D ⊕ K) ≤ 174)
    (X : Fin n → D ⊕ K → ℤ) (s : Fin n → ℤ)
    (localOps : ∀ k, FreeField e a Φ T (W free H η Z) k (fun i => X i k))
    (lower : ∀ i, units (s i) ≤ slack alpha (Scan.G e b) V i)
    (test : ∀ i, Test (X i) (s i)) :
    Lift free H σ alpha (Scan.G e b) Φ T V := by
  exact checked _ H Z σ η _ _ T V h hm X s lower test fun i k =>
    free_X e b a Φ T _ k _ hw mass (localOps k) i

end Folded.Error
