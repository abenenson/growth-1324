import Tests.Paper.SecondHalf
import Tests.Paper.SecondHalfDefinitions

/-! # Section 5.1, Proposition 21, a positive slope is enough -/
namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct.Cuts
open Finset Filter Topology
noncomputable section

/-- M⁺_{a,b} is the sum of the masses of the stored pairs with these sizes. -/
theorem at_levels_any (ζ : ℝ) (a b : ℕ) :
    MplusAt ζ a b = ∑ p ∈ (level a ×ˢ level b).map reflect, law.finalMass ζ p := by
  rw [MplusAt,sum_map,sum_product,mul_sum]
  refine sum_congr rfl fun T hT ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun U hU ↦ ?_
  have ta := (mem_filter.mp hT).2
  have ub := (mem_filter.mp hU).2
  change _ = law.finalMass ζ (T,U.mirror)
  simp only [B₂,Frozen.finalMass,Motif.size,nodes_mirror,Forest.mirror_mirror,ta,ub,rate_product]
  ring

/-- Proposition 21. The law is that of our data. The number ζ is the number z of the page, which
is arbitrary here. A series of real numbers that has a sum in the sense of `HasSum` converges
absolutely. -/
theorem proposition21 {ζ : ℝ} (hζ : 0 < ζ) (θ Ω : ℝ → ℝ) (y₀ : ℝ) (y : ℕ → ℝ)
    (below : ∀ r, y r < y₀) (lim : Tendsto y atTop (𝓝 y₀)) (c : ℝ)
    (S1 : 0 < θ y₀ ∧ (∀ r, 0 ≤ θ (y r) ∧ θ (y r) < θ y₀) ∧ HasDerivWithinAt θ 0 (Set.Iio y₀) y₀)
    (S2 : c < Real.log (ζ * β / θ y₀))
    (S3 : (∀ r, HasSum (pairTerm (θ (y r)) (fun T ↦ μ c T.mirror) (fun _ ↦ 1)) (Ω (y r))) ∧
      ∃ D, 0 < D ∧ HasDerivWithinAt Ω D (Set.Iio y₀) y₀) :
    ∃ a b : ℕ, (a,b) ≠ (0,0) ∧ 4 < MplusAt ζ a b := by
  obtain ⟨pos,range,flat⟩ := S1
  obtain ⟨sum,D,hD,der⟩ := S3
  let C : Curve := ⟨θ,y₀,y,below,
    tendsto_nhdsWithin_iff.mpr ⟨lim,Eventually.of_forall below⟩,pos,
    fun r ↦ (range r).1,fun r ↦ (range r).2.le,flat⟩
  have eval (r : ℕ) : HasSum (fun p : Pair ↦ C.T (C.y r)^Motif.size p * Eight.reference p *
      Eight.mark law c p.1) (Ω (C.y r)) := by
    have h := hasSum_pairs.mp (sum r)
    have e : storedTerm (θ (y r)) (fun T ↦ μ c T.mirror) (fun _ ↦ 1) =
        fun p : Pair ↦ θ (y r)^Motif.size p * Eight.reference p * Eight.mark law c p.1 := by
      funext p
      simp only [storedTerm,μ_mirror,mul_one]
    rwa [e] at h
  have heavy : ¬ law.Small ζ :=
    Eight.heavy law hζ C S2 (fun r ↦ (range r).2) Ω der eval hD
  obtain ⟨a,b,ne,big⟩ := full_level hζ.le heavy
  exact ⟨a,b,ne,by rwa [at_levels_any]⟩

/-- info: 'PaperLower.proposition21' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms proposition21

end
end PaperLower
