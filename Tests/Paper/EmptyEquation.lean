import Tests.Paper.EmptyForest
import Tests.Paper.VectorEquations

/-! # The equation (50) for the empty forest

Appendix D.1, "Small forests", uses (50), (eq:red), for the function 𝐗 that is 1 at T = ∅ and 0 elsewhere. Here it is
proved for all points with 0 < s < 1 and 0 < t ≤ 1/5. -/

namespace PaperLower
open PaperLower.EmptyForest Domino Domino.Motif
open Domino.Motif.Eight (unitSix)
open Domino.Checker.Direct.Cuts (nodes)
open Set
noncomputable section

/-- The two notations for the function 𝐗 agree. -/
theorem one_nil : one .nil = indicator .nil := rfl

/-- For this 𝐗 only the pair (∅,∅) contributes to W_𝐗(M), and its term is M(∅). -/
private theorem last_empty (t : ℝ) (M : Forest → ℝ) : HasSum (lastTerm t (one .nil) M) (M .nil) := by
  have v : lastTerm t (one .nil) M (.nil,.nil) = M .nil := by
    change t^(0+0) * (Bₜ .nil .nil * σ .nil * σ .nil) * one .nil .nil * M .nil = M .nil
    rw [Bₜ,Eight.blue_empty,Nat.cast_one,σ_nil,one_self]
    ring
  have z : ∀ p ≠ ((.nil,.nil) : Forest × Forest), lastTerm t (one .nil) M p = 0 := by
    rintro ⟨T,U⟩ ne
    by_cases hT : T = .nil
    · subst hT
      cases U with
      | nil => exact absurd rfl ne
      | node H G =>
        change t^(0 + nodes (.node H G)) * (Bₜ .nil (.node H G) * σ .nil * σ (.node H G)) * one .nil .nil *
          M (.node H G) = 0
        rw [Bₜ,Eight.no_blue,Nat.cast_zero,zero_mul,zero_mul,mul_zero,zero_mul,zero_mul]
    · change t^(nodes T + nodes U) * (Bₜ T U * σ T.mirror * σ U) * one .nil T * M U = 0
      rw [one_ne hT,mul_zero,zero_mul]
  have h := hasSum_single (f := lastTerm t (one .nil) M) (.nil,.nil) z
  rwa [v] at h

/-- W_𝐗 = 𝐝 for this 𝐗. -/
private theorem vecW_empty (s t : ℝ) : vecW s t (one .nil) = unitSix := by
  have w : W t (one .nil) = fun M ↦ M .nil := funext fun M ↦ (last_empty t M).tsum_eq
  rw [vecW,w,vector_eq]
  rfl

/-- (50), (eq:red), for the function 𝐗 that is 1 at the empty forest and 0 elsewhere, for 0 < s < 1 and 0 < t ≤ 1/5.
All sums in the equation converge. -/
theorem eq_red_empty {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : 0 < t) (ht' : t ≤ 1/5) :
    Converges s t (one .nil) ∧ Summable (fun p ↦ |pairTerm t (one .nil) (fun _ ↦ 1) p|) ∧
      (hₛ s t - kₛ s t) * A t (one .nil) (mₛ s) =
        jₛ s t (vecW s t (one .nil)) - kₛ s t * A t (one .nil) (fun _ ↦ 1) := by
  have sum : HasSum (pairTerm t (one .nil) (mₛ s)) (Eight.u t / (1 - Eight.k t*s)) :=
    hasSum_beside.mpr (closed_sum ⟨hs.1.le,hs.2.le⟩ ht ht')
  have start : HasSum (pairTerm t (one .nil) fun _ ↦ 1) (Eight.u t) := by
    have h := closed_sum (s := 0) ⟨le_rfl,zero_le_one⟩ ht ht'
    rw [mₛ_zero,mul_zero,sub_zero,div_one] at h
    exact hasSum_beside.mpr h
  have conv : Converges s t (one .nil) := by
    refine fun M hM ↦ ⟨Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun p ↦ ?_) sum.summable,
      (last_empty t M).summable.abs⟩
    have nn : 0 ≤ one .nil p.1 := by
      unfold one
      split_ifs
      · exact zero_le_one
      · exact le_rfl
    have le : |M p.2| ≤ mₛ s p.2 := (observable_le hs.1.le le_rfl hM p.2).trans_eq (mₛ_eq s p.2).symm
    rw [pairTerm_abs,abs_of_pos ht,abs_of_nonneg nn]
    exact mul_le_mul_of_nonneg_left le (mul_nonneg (mul_nonneg (pow_nonneg ht.le _) (ω_nonneg _ _)) nn)
  refine ⟨conv,converges_one hs.1.le conv,?_⟩
  have one_j : jₛ s t unitSix = 1 := by simp [jₛ,unitSix]
  have hp : 1 + Eight.p t ≠ 0 := (add_pos zero_lt_one (Eight.p_bounds ht ht').1).ne'
  have hk := (Eight.k_bound ht.le ht' hs.2.le).ne'
  have f := Eight.factor ht.le ht' hs.1.ne'
  have k : kₛ s t * s * Eight.v t = (1+s) * Eight.p t := by
    rw [kₛ,priceX_eq,div_mul_cancel₀ _ hs.1.ne',Eight.p]
    ring
  rw [← hₛ_eq,← kₛ_eq s t hs.1.ne'] at f
  rw [vecW_empty,one_j,show A t (one .nil) (mₛ s) = _ from sum.tsum_eq,
    show A t (one .nil) (fun _ ↦ 1) = _ from start.tsum_eq,show Eight.u t = Eight.v t / (1 + Eight.p t) from rfl]
  have left : (hₛ s t - kₛ s t) * (Eight.v t / (1 + Eight.p t) / (1 - Eight.k t*s)) =
      (s - Eight.p t) / (s * (1 + Eight.p t)) := by
    rw [div_div,← mul_div_assoc,div_eq_div_iff (mul_ne_zero hp hk) (mul_ne_zero hs.1.ne' hp)]
    linear_combination (1 + Eight.p t) * f
  have right : 1 - kₛ s t * (Eight.v t / (1 + Eight.p t)) = (s - Eight.p t) / (s * (1 + Eight.p t)) := by
    rw [← mul_div_assoc,one_sub_div hp,div_eq_div_iff hp (mul_ne_zero hs.1.ne' hp)]
    linear_combination -(1 + Eight.p t) * k
  exact left.trans right.symm

/-- info: 'PaperLower.eq_red_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_red_empty

end
end PaperLower
