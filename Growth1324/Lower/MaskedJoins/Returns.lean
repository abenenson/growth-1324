module

public import Growth1324.Lower.MaskedJoins.Residual

@[expose] public section

namespace Growth1324.Lower.MaskedJoins
open BlockRenewal
open scoped ENNReal Classical
noncomputable section
variable {α : Type}

theorem list_sum (f : List α → ℝ≥0∞) :
    ∑' J, f J = f [] + ∑' i, ∑' J, f (i::J) := by
  rw [tsum_eq_add_tsum_ite []]
  apply congrArg (f [] + ·)
  have eq : vol (fun J => J ≠ []) f = vol (fun _ : α × List α => True)
      (fun z => f (z.1 :: z.2)) := by
    apply vol_map (fun z : α × List α => z.1 :: z.2)
    · simp
    · exact fun _ _ _ _ e => Prod.ext (List.cons.inj e).1 (List.cons.inj e).2
    · rintro (_ | ⟨i,J⟩) h
      · contradiction
      · exact ⟨(i,J),trivial,rfl⟩
  simp only [vol,tsum_prod',ite_true] at eq
  refine Eq.trans ?_ eq
  apply tsum_congr
  intro J
  by_cases e : J = [] <;> simp [e]

def convolution (w : α → ℝ≥0∞) (g : List α → ℝ≥0∞) :=
  mass (fun z : List α × List α => z.1 ++ z.2) (fun z => pay w z.1 * g z.2)

theorem convolution_at (w : α → ℝ≥0∞) (g : List α → ℝ≥0∞) (J : List α) :
    convolution w g J = g J +
      ∑' i, ∑' l, ∑' t, if i::(l ++ t) = J then w i * (pay w l * g t) else 0 := by
  rw [convolution,mass_point,tsum_prod',list_sum]
  simp [pay_cons,show pay w [] = 1 from rfl,mul_ite,mul_assoc]

/-- Split off the entire sequence of all-singleton first returns.
Each complete word is accounted for via its finite prefix splits,
so the argument also works before any finiteness estimate. -/
theorem renew (w : α → ℝ≥0∞) (f g : List α → ℝ≥0∞) (nil : f [] = g [])
    (step : ∀ i J, f (i::J) = g (i::J) + w i * f J) :
    ∑' J, f J = (1 - ∑' i, w i)⁻¹ * ∑' J, g J := by
  have eq : f = convolution w g := by
    funext J
    induction J with
    | nil => simp [nil,convolution_at]
    | cons i J ih =>
      rw [step,convolution_at,ih,convolution,mass_point,tsum_prod']
      apply congrArg (g (i::J) + ·)
      rw [tsum_eq_single i]
      · simp only [List.cons.injEq,true_and,← ENNReal.tsum_mul_left,mul_ite,mul_one,mul_zero]
      · intro a ne
        simp [ne]
  rw [eq,convolution,mass_total,tsum_prod',← all_lengths]
  simp only [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]

variable {B : Library}

def total (v : Index B → ℝ) (f : Series B) :=
  ∑' J, pay (nn v) J * f J

theorem total_return (v : Index B → ℝ) (f : Series B) (g : Index B → Series B)
    (r : Index B → ℝ≥0∞) (nil : f [] = 0)
    (step : ∀ i J, f (i::J) = g i J + r i * f J) :
    total v f = (1 - ∑' i, nn v i * r i)⁻¹ * ∑' i, nn v i * total v (g i) := by
  let G : Series B := fun J => match J with
    | [] => 0
    | i::J => nn v i * (pay (nn v) J * g i J)
  unfold total
  rw [renew (fun i => nn v i * r i) _ G (by simp [G,nil]) ?_,list_sum G]
  · simp only [G,zero_add,ENNReal.tsum_mul_left]
  · intro i J
    rw [step,pay_cons]
    simp only [G,mul_add]
    ac_rfl

end
end Growth1324.Lower.MaskedJoins
