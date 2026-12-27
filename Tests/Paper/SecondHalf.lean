import Tests.Paper.FirstHalf
import Growth1324.Lower.AnalyticHalf

/-! # Section 5.4, Proposition 24, a pair of sizes with M⁺ > 4 -/
namespace PaperLower
open Domino Domino.Motif Domino.Motif.Bind Domino.Motif.Eight
open Domino.Checker Domino.Checker.Direct Domino.Checker.Direct.Cuts
open Finset
noncomputable section

theorem finalMass_nonneg {ζ : ℝ} (hz : 0 ≤ ζ) (p : Pair) : 0 ≤ law.finalMass ζ p :=
  mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hz _) (Nat.cast_nonneg _))
    (Real.exp_pos _).le) (Real.exp_pos _).le

/-- A finite family of pairs with fixed sizes and mass above 4 is part of the full sum
over these sizes, and all terms are nonnegative. -/
theorem full_level {ζ : ℝ} (hz : 0 ≤ ζ) (heavy : ¬ law.Small ζ) :
    ∃ a b : ℕ, (a,b) ≠ (0,0) ∧
      4 < ∑ p ∈ (level a ×ˢ level b).map reflect, law.finalMass ζ p := by
  by_contra! bad
  refine heavy fun a b pos u sizes ↦ ?_
  have ne : (a,b) ≠ (0,0) := by
    intro h
    have h₁ : a = 0 := congrArg Prod.fst h
    have h₂ : b = 0 := congrArg Prod.snd h
    omega
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦ finalMass_nonneg hz p)
    (bad a b ne)
  intro p hp
  obtain ⟨ha,hb⟩ := sizes p hp
  have hb' : nodes p.2.mirror = b := (nodes_mirror _).trans hb
  refine mem_map.mpr ⟨(p.1,p.2.mirror), mem_product.mpr ⟨?_,?_⟩, ?_⟩
  · exact mem_filter.mpr ⟨mem_layer.mpr (ha.trans_lt (Nat.lt_succ_self a)), ha⟩
  · exact mem_filter.mpr ⟨mem_layer.mpr (hb'.trans_lt (Nat.lt_succ_self b)), hb'⟩
  · change (p.1,p.2.mirror.mirror) = p
    rw [Forest.mirror_mirror]

/-- Proposition 24. For the law of our data and z = 1/g there is a pair (a,b) ≠ (0,0)
with M⁺_{a,b} > 4. -/
theorem proposition24 : ∃ a b : ℕ, (a,b) ≠ (0,0) ∧ 4 < Mplus a b := by
  have heavy : ¬ law.Small (Cuts.rate Join.grid) := by
    rw [Join.rate_eq]
    exact crossing LowerTop.packet (slope_rising (P := LowerTop.packet) rfl)
  have hz : 0 ≤ Cuts.rate Join.grid := by
    rw [rate_z]
    norm_num [z, g]
  obtain ⟨a,b,ne,big⟩ := full_level hz heavy
  exact ⟨a,b,ne,by rwa [at_levels]⟩

/-- info: 'PaperLower.proposition24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms proposition24

end
end PaperLower
