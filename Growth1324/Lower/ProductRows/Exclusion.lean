module

public import Growth1324.Lower.ProductRows.Telescope
public import Growth1324.Lower.IntegerSplit

@[expose] public section

/-!
# No supersolution satisfying the coordinate lower bound

If a sheet is accepted, no vector on all shapes lies above its own image under the map of the sheet and
above the bound 2 ^ (-loss). The map uses one injective list of coordinates, for the inputs and for the
extension by zero.
-/

namespace Growth1324.Lower.ProductRows.Sheet
open IntegerSplit
noncomputable section
variable {n : ℕ} (T : Sheet n)

/-- The rounded-down output has at most the potential of the output. -/
theorem out_pot {h : ℝ} {lines : ℕ → List Line} {incoming : Fin n → ℕ} (A : T.Accepted lines incoming h)
    (j : Fin n) {y : ℝ} (hy : 0 < y) :
    pot T.scale (T.z (T.out j).2) y ≤ pot T.scale (T.outAt j) (h ^ (T.out j).1 * y) := by
  obtain ⟨lt, o0⟩ := A.outputs j
  have hs : (0 : ℝ) < T.scale := by exact_mod_cast A.scale
  have hz : (0 : ℝ) < T.z (T.out j).2 := by exact_mod_cast A.positive _ lt
  have ho : (0 : ℝ) < T.outAt j := by exact_mod_cast o0
  have hh := zpow_pos A.price (T.out j).1
  have down : (T.outAt j : ℝ) * T.scale ≤ T.power (T.out j).1 * T.z (T.out j).2 := by
    exact_mod_cast Nat.div_mul_le_self _ _
  have power : (T.power (T.out j).1 : ℝ) ≤ h ^ (T.out j).1 * T.scale := (div_le_iff₀ hs).1 (A.powers _)
  have le : (T.outAt j : ℝ) ≤ h ^ (T.out j).1 * T.z (T.out j).2 := by
    refine le_of_mul_le_mul_right (down.trans ?_) hs
    calc
      _ ≤ h ^ (T.out j).1 * T.scale * T.z (T.out j).2 := mul_le_mul_of_nonneg_right power hz.le
      _ = _ := by ring
  unfold pot
  apply Real.log_le_log (by positivity)
  rw [div_div_eq_mul_div, div_div_eq_mul_div, div_le_div_iff₀ hz ho]
  calc
    _ = y * T.scale * T.outAt j := by ring
    _ ≤ y * T.scale * (h ^ (T.out j).1 * T.z (T.out j).2) := mul_le_mul_of_nonneg_left le (by positivity)
    _ = _ := by ring

/-- The exclusion on the coordinates themselves. -/
theorem excludes (h : ℝ) (lines : ℕ → List Line) (incoming : Fin n → ℕ) (A : T.Accepted lines incoming h) :
    ¬ ∃ u : Fin n → ℝ, T.eval h u ≤ u ∧ ∀ j, (2 : ℝ) ^ (-(T.loss : ℤ)) ≤ u j := by
  rintro ⟨u, le, low⟩
  have hu (j : Fin n) : 0 < u j := lt_of_lt_of_le (by positivity) (low j)
  have sup := T.dot_supported h lines incoming u A hu
  have balance := T.dot_telescope h lines incoming u A hu
  have each (j : Fin n) : (gain (T.weight j) (T.outAt j) (T.z (1 + j.val)) : ℝ) -
      T.loss * ((incoming j : ℝ) - T.weight j) ≤ incoming j * pot T.scale (T.z (1 + j.val)) (u j) -
        T.weight j * pot T.scale (T.z (T.out j).2) (T.value h u (T.out j).2) := by
    obtain ⟨lt, o0⟩ := A.outputs j
    have x0 : 0 < T.z (1 + j.val) := A.positive _ (by unfold size first; omega)
    have v0 := (sup _ lt).1
    have part := coordinate (y := T.eval h u j) A.scale o0 x0 (mul_pos (zpow_pos A.price _) v0) (le j)
      (A.enough j) (from_power x0 (A.inputs j) (low j))
    have out := mul_le_mul_of_nonneg_left (T.out_pot A j v0) (Nat.cast_nonneg (α := ℝ) (T.weight j))
    unfold eval at part
    linarith only [part, out]
  have sum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => each j
  rw [Finset.sum_sub_distrib (fun j => (incoming j : ℝ) * pot T.scale (T.z (1 + j.val)) (u j))] at sum
  have score : (0 : ℝ) < ∑ j, ((gain (T.weight j) (T.outAt j) (T.z (1 + j.val)) : ℝ) -
      T.loss * ((incoming j : ℝ) - T.weight j)) - T.charge lines := by
    exact_mod_cast A.score
  linarith only [balance, sum, score]

/-- One injective list `coord` is used for reading v and for the extension by zero. -/
theorem excludes_on {ι : Type*} (h : ℝ) (lines : ℕ → List Line) (incoming : Fin n → ℕ) (coord : Fin n → ι)
    (inj : Function.Injective coord) (A : T.Accepted lines incoming h) :
    ¬ ∃ v : ι → ℝ, T.extended h coord v ≤ v ∧ ∀ i, (2 : ℝ) ^ (-(T.loss : ℤ)) ≤ v i := by
  rintro ⟨v, le, low⟩
  refine T.excludes h lines incoming A ⟨v ∘ coord, fun j => ?_, fun j => low (coord j)⟩
  exact (inj.extend_apply (T.eval h (v ∘ coord)) 0 j).symm.trans_le (le (coord j))

end
end Growth1324.Lower.ProductRows.Sheet

open Growth1324.Lower.ProductRows
