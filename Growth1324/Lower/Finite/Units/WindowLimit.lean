module

public import Growth1324.Lower.Finite.Units.MissedMarks

/-! # Removing the finite-window errors

Choose a small fixed margin for the window, then let the number
of independent units grow. The variance contribution and floor rounding error
are bounded independently of this number.
-/
@[expose] public section
namespace Domino.Transport.Batch
open Real
noncomputable section

variable {μ V M L D Q E T : ℝ} {C : ℕ}

theorem small_fee {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    ∃ ε : ℝ, 0 < ε ∧ ε < a ∧ ε*c < b := by
  obtain ⟨ε,he,hle⟩ := exists_between (show 0 < min a (b/(c+1)) by positivity)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hle
  exact ⟨ε,he,h₁,by linarith only [he,(lt_div_iff₀ (by positivity : 0 < c+1)).mp h₂]⟩

private theorem cut_window {ε : ℝ} (he : 0 < ε) (he' : ε < μ/2)
    (C : ℕ) (R : ℝ) :
    ∃ m k : ℕ, R < m ∧ 0 < m ∧
      ((C+k:ℕ):ℝ) + ε*m ≤ m*μ ∧ m*μ-k ≤ 2*ε*m+1 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max R (C/ε))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hm
  have h : 0 < (m:ℝ) := lt_of_le_of_lt (by positivity) h₂
  have h₃ := (div_lt_iff₀ he).mp h₂
  let k := ⌊m*(μ-2*ε)⌋₊
  have lo : (k:ℝ) ≤ m*(μ-2*ε) :=
    Nat.floor_le (mul_nonneg h.le (by linarith only [he']))
  have hi : (m:ℝ)*(μ-2*ε) < k+1 := Nat.lt_floor_add_one _
  refine ⟨m,k,h₁,by exact_mod_cast h,?_,?_⟩
  · push_cast
    linarith only [h₃,lo]
  · linarith only [hi]

theorem window_limit (hμ : 0 < μ) (hv : 0 ≤ V) (hM : 0 ≤ M) (hl : L ≤ 0)
    (bound : ∀ (m k : ℕ) (ε : ℝ), 0 < m → 0 < ε → ((C+k:ℕ):ℝ) + ε*m ≤ m*μ →
      m*Q + 2*(2*C + 2*(ε*m+V/ε+(m*μ-k)))*L +
        (k*(2*(E/μ)) - k*(2*(M*(m*V/(ε*m)^2)))) ≤ D + m*T) :
    Q + 2*E ≤ T := by
  by_contra! h
  let A := 2*(E/μ)
  obtain ⟨ε,he,hε,slack⟩ := small_fee (half_pos hμ) (sub_pos.mpr h)
    (show 0 ≤ 2*|A|-12*L by linarith only [hl,abs_nonneg A])
  let b := Q+2*E-T-ε*(2*|A|-12*L)
  have hb : 0 < b := sub_pos.mpr slack
  let cost := D + |A| + 2*μ*M*V/ε^2 - 4*(C+V/ε+1)*L
  obtain ⟨m,k,large,hm,gap,lo⟩ := cut_window he hε C (cost/b)
  have p : 0 < (m:ℝ) := by exact_mod_cast hm
  have q : (k:ℝ) ≤ m*μ := by
    push_cast at gap
    linarith only [gap,mul_pos he p,Nat.cast_nonneg (α := ℝ) C]
  have a : (m:ℝ)*(2*E) - (2*ε*m+1)*|A| ≤ k*(2*(E/μ)) := by
    have eq : μ*A = 2*E := by unfold A; field_simp
    change _ ≤ k*A
    linarith only [congrArg ((m:ℝ) * ·) eq,
      mul_le_mul_of_nonneg_left (le_abs_self A) (sub_nonneg.mpr q), mul_le_mul_of_nonneg_right lo (abs_nonneg A)]
  have t : (k:ℝ)*(2*(M*(m*V/(ε*m)^2))) ≤ 2*μ*M*V/ε^2 := by
    refine (mul_le_mul_of_nonneg_right q (by positivity)).trans_eq ?_
    field_simp
  have f := (div_lt_iff₀ hb).mp large
  unfold cost b at f
  linarith only [bound m k ε hm he gap,a,t,f,mul_le_mul_of_nonpos_right lo hl]

end
end Domino.Transport.Batch
