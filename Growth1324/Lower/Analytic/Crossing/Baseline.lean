module

public import Growth1324.Lower.Analytic.Crossing.TargetTest
public import Growth1324.Lower.Analytic.Crossing.RedRootBounds

/-! # Enclosing the debited baseline across the crossing tile -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

def base8 : ℝ := 13962428658110000 / 10^16

def sizeLeft : ℝ := 17707916032808755427971961 / 10^26

/-- Price the logarithm once at the lower face. -/
theorem log_face :
    |Real.log (reciprocal8 * base8 / sizeLeft) + 332951988959401459/10^18| ≤ 1/10^18 := by
  let q := reciprocal8 * base8 / sizeLeft
  have h := Real.sum_range_sub_log_div_le
    (show |(q-1)/(q+1)| < 1 by norm_num [q,base8,sizeLeft,reciprocal8]) 13
  rw [show (1+(q-1)/(q+1))/(1-(q-1)/(q+1)) = q by
    norm_num [q,base8,sizeLeft,reciprocal8],abs_le] at h
  rw [abs_le]
  norm_num [Finset.sum_range_succ,q,base8,sizeLeft,reciprocal8] at h ⊢
  constructor <;> linarith only [h.1,h.2]

/-- Only the size varies. A linear majorant suffices for the log variation. -/
theorem size_drift {t : ℝ} (ht : t ∈ turnSizes) :
    0 ≤ Real.log t - Real.log sizeLeft ∧ Real.log t - Real.log sizeLeft < 1/10^24 := by
  have pos : 0 < sizeLeft := by norm_num [sizeLeft]
  have lt : 0 < t := pos.trans_le ht.1
  refine ⟨sub_nonneg.mpr (Real.log_le_log pos ht.1),?_⟩
  rw [← Real.log_div lt.ne' pos.ne']
  apply lt_of_le_of_lt (Real.log_le_sub_one_of_pos (div_pos lt pos))
  rw [sub_lt_iff_lt_add,div_lt_iff₀ pos]
  exact ht.2.trans_lt (by norm_num [sizeLeft])

theorem beta8_range {m : Menu} (f : Frozen m) (eq : f.base = base8)
    {t : ℝ} (ht : t ∈ turnSizes) :
    |beta8 f t + 332951998959401459 / 10^18| < 2/10^18 := by
  have lo : 0 < sizeLeft := by norm_num [sizeLeft]
  have pos : 0 < reciprocal8 * base8 := by norm_num [reciprocal8,base8]
  have e := log_face
  rw [Real.log_div pos.ne' lo.ne',abs_le] at e
  rw [beta8,Frozen.baseline,eq,Real.log_div pos.ne' (lo.trans_le ht.1).ne',abs_lt]
  obtain ⟨a,b⟩ := size_drift ht
  constructor <;> linarith only [e.1,e.2,a,b]

end
end Domino.Motif.Eight
