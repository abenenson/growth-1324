module

public import Growth1324.Forest.Entropy
public import Growth1324.Forest.RowLaw

@[expose] public section

/-! Prefix laws and their deterministic images. -/

noncomputable section
open MeasureTheory Filter Topology Finset
namespace Growth1324.Forest.ProjectedEntropy
open RowLaw Entropy

variable {k m n : ℕ}

def table (P : Law k) (n : ℕ) : Word k n → ℝ := prob P

theorem nonneg (P : Law k) (z : Word k n) : 0 ≤ table P n z :=
  measureReal_nonneg

theorem total (P : Law k) (n : ℕ) : ∑ z, table P n z = 1 := by
  simpa [table] using (pref_mean P (fun _ : Word k n ↦ (1 : ℝ))).symm

theorem shifted {P : Law k} (hP : RowLaw.Stationary P)
    (d : Word k m → Word k n) (t : ℕ)
    (hd : ∀ x, d (pref m x) = pref n (shift t x)) (g : Word k n → ℝ) :
    ∑ z, table P m z * g (d z) = ∑ w, table P n w * g w := by
  unfold table
  rw [← pref_mean P (fun z ↦ g (d z)), ← pref_mean P g]
  simp_rw [hd]
  have h : AEStronglyMeasurable (fun x ↦ g (pref n x))
      ((P : Measure (W k)).map (shift t)) := by
    rw [hP.map_shift]
    exact (pref_integrable P g).aestronglyMeasurable
  rw [← integral_map (continuous_shift t).measurable.aemeasurable h, hP.map_shift]

theorem arrays {P : Law k} (hP : RowLaw.Stationary P) :
    Entropy.Stationary (table P) := by
  classical
  refine ⟨fun _ z ↦ nonneg P z, total P, ?_, ?_⟩
  · intro n w
    have hd : ∀ x : W k, Fin.tail (pref (n+1) x) = pref n (shift 1 x) := by
      intro x
      funext j
      change x (j.val + 1) = x (1 + j.val)
      rw [Nat.add_comm]
    have e := shifted hP (fun z : Word k (n+1) ↦ Fin.tail z) 1 hd
      (fun v ↦ if v = w then 1 else 0)
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) ↦ Fin k)),
      Fintype.sum_prod_type] at e
    simpa [mul_ite] using e
  · intro n w
    have hd : ∀ x : W k, Fin.init (pref (n+1) x) = pref n (shift 0 x) := by
      intro x
      funext j
      change x j.val = x (0 + j.val)
      rw [Nat.zero_add]
    have e := shifted hP (fun z : Word k (n+1) ↦ Fin.init z) 0 hd
      (fun v ↦ if v = w then 1 else 0)
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) ↦ Fin k)),
      Fintype.sum_prod_type] at e
    simpa [mul_ite] using e

/-- The infimum of the entropy of the initial letter given the next `s` letters.
For stationary laws, `block_rate` identifies this entropy rate with the limit
of the entropy of the first `n` letters divided by `n`. -/
def rate (P : Law k) : ℝ := ⨅ s, Entropy.h (table P) s

theorem block_rate {P : Law k} (hP : RowLaw.Stationary P) :
    Tendsto (fun n : ℕ ↦ H (table P n) / n) atTop (𝓝 (rate P)) :=
  (arrays hP).block_rate

def imageLaw (P : Law 4) (i : Fin 2) (T : ℕ) : Projected T → ℝ :=
  push (delete i) (table P T)

variable (P : Law 4) (i : Fin 2)

theorem image_nonneg (a : Projected n) : 0 ≤ imageLaw P i n a :=
  push_nonneg _ (nonneg P) a

theorem image_total (n : ℕ) : ∑ a, imageLaw P i n a = 1 :=
  (mass_push _ _).trans (total P n)

theorem image_occ (T : ℕ) (w : Word 2 n) :
    ∑ a, imageLaw P i T a * occ a w = expected P i T w :=
  (sum_push (delete i) (table P T) (fun a ↦ occ a w)).trans
    (expected_sum i T P w).symm

theorem continuous_table (k n : ℕ) : Continuous fun P : Law k ↦ table P n :=
  continuous_pi fun z ↦ continuous_prob z

theorem continuous_image (T : ℕ) : Continuous fun R : Law 4 ↦ imageLaw R i T := by
  apply continuous_pi
  intro a
  unfold imageLaw push
  apply continuous_finsetSum
  intro z _
  split
  · exact continuous_prob z
  · exact continuous_const

end Growth1324.Forest.ProjectedEntropy
