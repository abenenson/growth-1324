module

public import Growth1324.Lower.Analytic.Slope.Packed.Arithmetic.ConstantTerms

/-! # One place down

The lowest limb is dropped and the top one is filled with zero. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Finset Filter Topology

/-- Dropping the lowest limb leaves a zero limb on top. -/
theorem dig_drop {w l : ℕ} {f : ℕ → ℕ} (h : f 0 < 2^w) :
    dig w (l+1) f >>> w = dig w (l+1) fun k ↦ if k < l then f (k+1) else 0 := by
  rw [dig_high h,← dig_top,mul_zero,add_zero]

theorem Rep.shift {l : ℕ} {a : Pk} {c : ℕ → ℤ} {ρ γ : ℕ → ℕ} (R : Rep (l+1) a c ρ γ) :
    Rep (l+1) (a.shift (par (l+1))) (fun k ↦ if k < l then c (k+1) else 0)
      (fun k ↦ if k < l then ρ (k+1) else 0) (fun k ↦ if k < l then γ (k+1) else 0) := by
  have r := R.room 0 l.succ_pos
  have D := R.wrap
  have cb : ∀ k < l+1, |c k| < 2^383 := fun k hk ↦ R.small hk
  refine ⟨?_,?_,?_,?_,fun k hk ↦ ?_,fun k hk ↦ ?_⟩
  · have low : (c 0+2^383).toNat < 2^384 := limb_lt (w := 384) (v := 383) rfl (cb 0 l.succ_pos)
    rw [shift_x,par_half,par_top,par_N,D,dig_high low,← Nat.add_assoc,dig_top]
    refine offset rfl (fun k hk ↦ ?_) (const_le (power_lt (by norm_num)))
    by_cases h : k < l
    · simp only [h,ite_true]
      exact Int.toNat_of_nonneg (limb_pos (cb (k+1) (by omega)))
    simp only [h,ite_false,zero_add]
    rw [Nat.cast_pow,Nat.cast_ofNat]
  · rw [shift_x,par_N]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · rw [shift_r,R.r,dig_drop (room_up r.1)]
  · rw [shift_g,R.g,dig_drop (room_up r.2)]
  · by_cases h : k < l
    · simpa only [h,ite_true] using R.le (k+1) (by omega)
    simp [h]
  by_cases h : k < l
  · simpa only [h,ite_true] using R.room (k+1) (by omega)
  simp only [h,ite_false]
  exact ⟨Nat.two_pow_pos _,Nat.two_pow_pos _⟩

/-- Shift down one place, assuming `tay h s k = tay f s (k+1)` for `k < m`. -/
theorem Rel.shift {n m : ℕ} {s : ℝ} {a : Pk} {f h : ℝ → ℝ} (le : m+1 ≤ n) (ha : Rel n (m+1) s a f)
    (an : AnalyticAt ℝ h s) (e : ∀ k < m, tay h s k = tay f s (k+1)) :
    Rel n m s (a.shift (par n)) h := by
  refine ⟨an,fun z ↦ ?_⟩
  obtain ⟨c,ρ,γ,R,q⟩ := ha.2 ((shift_b (par n) a).symm.trans z)
  obtain ⟨l,rfl⟩ : ∃ l, n = l+1 := ⟨n-1,by omega⟩
  refine ⟨_,_,_,R.shift,fun k hk ↦ ?_⟩
  have t : k < l := by omega
  rw [e k hk]
  simpa only [t,ite_true] using q (k+1) (by omega)

end Domino.Motif.Eight.Arith.Pack
