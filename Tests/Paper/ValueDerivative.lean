import Tests.Paper.ThreeSigns

/-! # Appendix E.2, the derivative of 𝗓 at 𝓕(s,τ)

The functions `θ` and `Y` and the numbers `y₀` and `τ` are those of `lemma22_curve`. -/
namespace PaperLower
open Domino Domino.Motif
open Set
noncomputable section

/-- Let 0 < s < y₀ and let v₀ be a number with 1 ≤ v₀ ≤ ā and 𝗓(v₀) < 0. Then 𝗓(𝓕(s,τ)) = 0, and 𝗓
has a derivative at 𝓕(s,τ), which is positive. The two series converge. -/
theorem value_derivative {s v₀ : ℝ} (hs : s ∈ Ioo 0 y₀) (low : 1 ≤ v₀) (le : v₀ ≤ abar)
    (start : zₛ s v₀ < 0) :
    Summable (pairTerm τ (fun _ ↦ 1) (fun _ ↦ 1)) ∧
    Summable (pairTerm τ (fun _ ↦ 1) (mₛ s)) ∧
    zₛ s (𝓕 s τ) = 0 ∧ ∃ D : ℝ, 0 < D ∧ HasDerivAt (zₛ s) D (𝓕 s τ) := by
  have hs' := Ioo_subset_Icc_self hs
  have r := curve_region (right_mem_Icc.mpr y₀_pos.le)
  obtain ⟨lo,hi⟩ := value_between hs'
  have small : s ≤ 1/2 := hs.2.le.trans r.2.1
  have value : 𝓕 s τ ∈ Icc (1:ℝ) (13/5) := ⟨low.trans (le.trans lo),hi.trans r.2.2.2⟩
  have point : ((s,τ,𝓕 s τ) : Eight.Point) ∈ Eight.Station.rect :=
    ⟨⟨hs.1.le,τ_pos.le,value.1⟩,⟨small,r.2.2.1,value.2⟩⟩
  have e : zₛ s = Eight.vertical s τ (Eight.baseValue τ) := by
    funext v
    rw [zₛ,abar_eq,kₛ_eq s τ hs.1.ne']
    rfl
  have zero : zₛ s (𝓕 s τ) = 0 := by
    have safe := Eight.Station.safe_rect.safe point
    rw [𝓕_eq] at safe ⊢
    rw [e]
    exact turn.vertical_zero hs safe
  have convex : ConvexOn ℝ (Icc 1 (13/5)) (zₛ s) := by
    rw [e]
    exact Eight.vertical_convex ⟨hs.1.le,small⟩ ⟨τ_pos.le,r.2.2.1⟩ _
  have line : HasDerivAt (fun v : ℝ ↦ ((s,τ,v) : Eight.Point)) (0,0,1) (𝓕 s τ) :=
    (hasDerivAt_const _ s).prodMk ((hasDerivAt_const _ τ).prodMk (hasDerivAt_id' _))
  have kernel : HasDerivAt (fun v ↦ 𝒦 s τ v) (Eight.partialA Eight.kernel8 (s,τ,𝓕 s τ)) (𝓕 s τ) :=
    (kernel_smooth point).hasFDerivAt.comp_hasDerivAt (𝓕 s τ) line
  have derivative : HasDerivAt (zₛ s)
      (Eight.partialA Eight.kernel8 (s,τ,𝓕 s τ) + kₛ s τ * 1) (𝓕 s τ) :=
    kernel.add (((hasDerivAt_id' (𝓕 s τ)).sub_const abar).const_mul (kₛ s τ))
  have lt : v₀ < 𝓕 s τ :=
    (le.trans lo).lt_of_ne fun h ↦ start.ne ((congrArg (zₛ s) h).trans zero)
  have slope := convex.slope_le_of_hasDerivAt ⟨low,(le.trans lo).trans value.2⟩ value lt derivative
  refine ⟨abar_summable,value_summable hs',zero,_,lt_of_lt_of_le ?_ slope,derivative⟩
  rw [slope_def_field,zero]
  exact div_pos (sub_pos.mpr start) (sub_pos.mpr lt)

/-- info: 'PaperLower.value_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms value_derivative

end
end PaperLower
