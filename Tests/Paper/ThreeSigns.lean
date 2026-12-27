import Tests.Paper.FlatConstants
import Growth1324.Lower.Analytic.Labels.Values.StoredValues

/-! # Appendix E.2, the test with three signs for 𝓕(s,τ)

The functions `θ` and `Y` and the numbers `y₀` and `τ` are those of `lemma22_curve`. -/
namespace PaperLower
open Domino Domino.Motif
open Set
noncomputable section

/-- ā, the value of A(1) at t = τ. -/
def abar : ℝ := A τ (fun _ ↦ 1) (fun _ ↦ 1)

/-- 𝗓(v) = 𝒦(s,τ,v) + 𝗄_s (v - ā). -/
def zₛ (s v : ℝ) : ℝ := 𝒦 s τ v + kₛ s τ * (v - abar)

theorem abar_eq : abar = Eight.baseValue τ := by
  rw [abar,A_eq,storedTerm_one]
  simp only [mul_one]
  rfl

theorem abar_summable : Summable (pairTerm τ (fun _ ↦ 1) (fun _ ↦ 1)) :=
  (lemma23 .one).1

theorem abar_one : 1 ≤ abar := by
  rw [abar_eq]
  exact Eight.Arith.Det.base_value.2

/-- The series 𝓕(s,τ) converges for 0 ≤ s ≤ y₀. -/
theorem value_summable {s : ℝ} (hs : s ∈ Icc 0 y₀) :
    Summable (pairTerm τ (fun _ ↦ 1) (mₛ s)) := by
  have h := (curve_series (right_mem_Ioc.mpr y₀_pos)).summable
  rw [summable_pairs,storedTerm_marker] at h ⊢
  have r (p : Pair) := Eight.term_range p hs.1 hs.2 τ_pos.le (le_refl τ)
  exact Summable.of_nonneg_of_le (fun p ↦ (r p).1) (fun p ↦ (r p).2) h

/-- ā ≤ 𝓕(s,τ) ≤ Y(y₀) for 0 ≤ s ≤ y₀. -/
theorem value_between {s : ℝ} (hs : s ∈ Icc 0 y₀) : abar ≤ 𝓕 s τ ∧ 𝓕 s τ ≤ Y y₀ := by
  rw [abar_eq,𝓕_eq]
  exact turn.value_strip hs

/-- The test. For 0 < s < y₀ both series converge, and 𝗓(v₀) < 0 and 𝗓(v₋) < 0 < 𝗓(v₊) imply
v₋ < 𝓕(s,τ) < v₊. The numbers may be real. -/
theorem three_signs {s : ℝ} (hs : s ∈ Ioo 0 y₀) :
    Summable (pairTerm τ (fun _ ↦ 1) (fun _ ↦ 1)) ∧
    Summable (pairTerm τ (fun _ ↦ 1) (mₛ s)) ∧
    ∀ {v₀ lo hi : ℝ}, 1 ≤ v₀ → v₀ ≤ abar → 1 ≤ lo → lo ≤ 13/5 → v₀ ≤ hi →
      zₛ s v₀ < 0 → zₛ s lo < 0 → 0 < zₛ s hi → lo < 𝓕 s τ ∧ 𝓕 s τ < hi := by
  have hs' := Ioo_subset_Icc_self hs
  refine ⟨abar_summable,value_summable hs',?_⟩
  intro v₀ lo hi one le l₁ l₂ order start low high
  have r := curve_region (right_mem_Icc.mpr y₀_pos.le)
  have e (v : ℝ) : zₛ s v = Eight.vertical s (θ y₀) (Eight.baseValue (θ y₀)) v := by
    rw [zₛ,abar_eq,kₛ_eq s τ hs.1.ne']
    rfl
  rw [e] at start low high
  rw [𝓕_eq]
  refine turn.bracket_from hs (hs.2.le.trans r.2.1) r.2.2.1 ?_ r.2.2.2 ?_ one ⟨l₁,l₂⟩ order
    start low high
  · exact abar_one.trans_eq abar_eq
  · exact le.trans ((value_between hs').1.trans_eq (𝓕_eq s τ))

/-- info: 'PaperLower.three_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms three_signs

end
end PaperLower
