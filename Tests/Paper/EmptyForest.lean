import Growth1324.Lower.Markers.Divisors.BlockDenominators
import Tests.Paper.ForestSums
import Tests.Paper.KernelDefinitions

/-! # The sums A_∅(M) over a single forest

Appendix D.1 writes A_F for the sum A_𝐗 where 𝐗(T) is 1 for T = F and 0 otherwise. For F = ∅ it is a sum over U alone,
and A_∅(m_s) has a closed form with the root s_* of s(𝗁_s - 𝗄_s). -/

namespace PaperLower.EmptyForest
open Domino Domino.Motif Domino.Checker.Direct.Cuts Finset
noncomputable section

/-- The function 𝐗 of A_F, which is 1 at T = F and 0 elsewhere. -/
def indicator (F T : Forest) : ℝ := if T = F then 1 else 0

/-- 𝗁_s is linear in s. -/
theorem hₛ_linear (s t : ℝ) :
    hₛ s t = Eight.chosen.U t + Eight.chosen.x*t - t*Eight.chosen.L t*s := by
  simp only [hₛ,c₁,c₂,c₃,priceX,Eight.Weights.U,Eight.Weights.L,Eight.Weights.ell,Eight.Weights.m,
    Eight.Weights.y,Eight.Weights.c,Eight.Weights.d,Eight.chosen]
  ring

/-! ### The sum over U alone -/

theorem σ_nil : σ .nil = 1 := (σ_eq _).trans rfl

theorem σ_pos (F : Forest) : 0 < σ F := (Eight.mass_pos F).trans_eq (σ_eq F).symm

/-- The pairs (∅,U). -/
def beside (U : Forest) : Forest × Forest := (.nil,U)

theorem beside_inj : Function.Injective beside := fun _ _ h ↦ congrArg Prod.snd h

/-- There is one interleaving of ∅ and U. -/
theorem beside_term (t : ℝ) (M : Forest → ℝ) (U : Forest) :
    pairTerm t (indicator .nil) M (beside U) = t^nodes U * σ U * M U := by
  have one : shuffles (Forest.nil,U.mirror) = 1 := by
    have e := Eight.allCount_eq .nil U
    rw [Eight.blank_count,Nat.cast_one] at e
    exact e.symm
  change t^(0 + nodes U) * (shuffles (Forest.nil,U.mirror) * σ .nil * σ U) * indicator .nil .nil * M U = _
  rw [one,σ_nil,indicator,ite_eq_left rfl,Nat.zero_add]
  ring

theorem beside_zero (t : ℝ) (M : Forest → ℝ) {p : Forest × Forest} (h : p ∉ Set.range beside) :
    pairTerm t (indicator .nil) M p = 0 := by
  have ne : p.1 ≠ .nil := fun e ↦ h ⟨p.2,Prod.ext e.symm rfl⟩
  rw [pairTerm,indicator,ite_eq_right ne,mul_zero,zero_mul]

theorem hasSum_beside {t a : ℝ} {M : Forest → ℝ} :
    HasSum (pairTerm t (indicator .nil) M) a ↔ HasSum (fun U ↦ t^nodes U * σ U * M U) a := by
  have e : pairTerm t (indicator .nil) M ∘ beside = fun U ↦ t^nodes U * σ U * M U :=
    funext (beside_term t M)
  rw [← beside_inj.hasSum_iff (fun _ h ↦ beside_zero t M h),e]

theorem A_beside (t : ℝ) (M : Forest → ℝ) :
    A t (indicator .nil) M = ∑' U, t^nodes U * σ U * M U := by
  have sub : Function.support (pairTerm t (indicator .nil) M) ⊆ Set.range beside :=
    fun _ hp ↦ Classical.byContradiction fun h ↦ hp (beside_zero t M h)
  exact (beside_inj.tsum_eq sub).symm.trans (tsum_congr (beside_term t M))

/-! ### The closed form -/

theorem closed_sum {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : 0 < t) (ht' : t ≤ 1/5) :
    HasSum (fun U ↦ t^nodes U * σ U * mₛ s U) (Eight.u t / (1 - Eight.k t*s)) := by
  have z := (Eight.pure_forest hs.1 hs.2 ht.le ht').hasSum
  have f : HasSum (fun n ↦ t^n * Eight.coeff s n) (∑' U, Eight.oneSide s t U) := by
    apply (z.tsum_fiberwise nodes).congr_fun
    intro n
    have u : nodes ⁻¹' {n} = (Eight.degree n : Set Forest) := by
      ext R
      exact (Eight.degree_iff R n).symm
    rw [u]
    refine Eq.trans ?_ (Finset.tsum_subtype (Eight.degree n) _).symm
    rw [Eight.coeff,mul_sum]
    refine sum_congr rfl fun R hR ↦ ?_
    rw [Eight.oneSide,(Eight.degree_iff _ _).mp hR,mul_assoc]
  rw [f.unique (Eight.physical ht ht' hs.1 hs.2)] at z
  refine z.congr_fun fun U ↦ ?_
  rw [σ_eq,mₛ_eq,Eight.oneSide]

theorem mₛ_zero : mₛ 0 = fun _ ↦ 1 :=
  funext fun U ↦ (mₛ_eq 0 U).trans (Eight.chosen.marker_zero U)

private theorem cancel_root {D v q K : ℝ} (hv : v ≠ 0) (hq : q ≠ 0) (hK : K ≠ 0) (d : D*v = K) :
    1/(q*D) = v/q/K := by
  have nz : D ≠ 0 := left_ne_zero_of_mul (d.trans_ne hK)
  rw [← d,div_div,div_eq_div_iff (mul_ne_zero hq nz) (mul_ne_zero hq (mul_ne_zero nz hv))]
  ring

/-- The printed fraction. -/
theorem closed_value {s t : ℝ} (hs : s ≤ 1) (ht : 0 < t) (ht' : t ≤ 1/5) :
    1/((1 + Eight.p t) * (hₛ 0 t - t*priceX + (hₛ 1 t - hₛ 0 t)*(s + Eight.p t))) =
      Eight.u t / (1 - Eight.k t*s) := by
  have hv := (Eight.v_bounds ht.le ht').1
  have hp := (Eight.p_bounds ht ht').1
  have d : (hₛ 0 t - t*priceX + (hₛ 1 t - hₛ 0 t)*(s + Eight.p t)) * Eight.v t = 1 - Eight.k t*s := by
    rw [hₛ_linear,hₛ_linear,priceX_eq]
    have kd : Eight.k t = t*Eight.chosen.L t*Eight.v t := rfl
    linear_combination (s + Eight.p t)*kd - Eight.pk_eq ht ht'
  exact cancel_root hv.ne' (by linarith) (Eight.k_bound ht.le ht' hs).ne' d

/-- 1/𝗄_s at the root. -/
theorem root_value {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/5) : 1/kₛ (Eight.p t) t = Eight.u t := by
  have hv := (Eight.v_bounds ht.le ht').1
  have hp := (Eight.p_bounds ht ht').1
  have e : kₛ (Eight.p t) t = (1 + Eight.p t)/Eight.v t := by
    rw [kₛ,priceX_eq,div_eq_div_iff hp.ne' hv.ne']
    unfold Eight.p
    ring
  rw [e,one_div_div]
  rfl

/-- As a function of t, A_∅(m_s) is differentiable on the whole range 0 < t ≤ 1/5. -/
theorem differentiable {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : 0 < t) (ht' : t ≤ 1/5) :
    DifferentiableAt ℝ (fun t ↦ A t (indicator .nil) (mₛ s)) t := by
  have e : (fun t ↦ A t (indicator .nil) (mₛ s)) =
      fun t ↦ ∑' F : Forest, Eight.mass F * Eight.chosen.marker s F * t^nodes F := by
    funext t
    rw [A_beside]
    refine tsum_congr fun U ↦ ?_
    rw [σ_eq,mₛ_eq]
    ring
  have small : |t| < 6/25 := by
    rw [abs_of_pos ht]
    linarith
  rw [e]
  exact (Tests.Paper.ForestSums.analytic_sum hs.1 hs.2 small).differentiableAt

end
end PaperLower.EmptyForest

namespace PaperLower
open PaperLower.EmptyForest Domino

/-- The closed form of A_∅(m_s), Appendix D.1. For 0 < t ≤ 1/5 the equation s(𝗁_s - 𝗄_s) = 0 has exactly one root
s_* in (0,1). The series A_∅(1) converges to 1/𝗄_{s_*}. For 0 ≤ s ≤ 1, also for s = s_*, the series A_∅(m_s) converges
to the printed fraction, and it is differentiable with respect to t. -/
theorem empty_closed {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/5) :
    ∃ r ∈ Set.Ioo (0:ℝ) 1,
      (∀ s ∈ Set.Ioo (0:ℝ) 1, s*(hₛ s t - kₛ s t) = 0 ↔ s = r) ∧
      HasSum (pairTerm t (indicator .nil) fun _ ↦ 1) (1/kₛ r t) ∧
      ∀ s ∈ Set.Icc (0:ℝ) 1,
        HasSum (pairTerm t (indicator .nil) (mₛ s))
          (1/((1+r) * (hₛ 0 t - t*priceX + (hₛ 1 t - hₛ 0 t)*(s+r)))) ∧
        DifferentiableAt ℝ (fun t ↦ A t (indicator .nil) (mₛ s)) t := by
  have hv := (Motif.Eight.v_bounds ht.le ht').1
  refine ⟨Motif.Eight.p t,Motif.Eight.p_bounds ht ht',?_,?_,?_⟩
  · intro s hs
    have hk := Motif.Eight.k_bound ht.le ht' hs.2.le
    have f := Motif.Eight.factor ht.le ht' hs.1.ne'
    rw [hₛ_eq,kₛ_eq s t hs.1.ne']
    constructor
    · intro e
      rw [e,zero_mul] at f
      exact sub_eq_zero.mp ((mul_eq_zero.mp f.symm).resolve_right hk.ne')
    · intro e
      rw [sub_eq_zero.mpr e,zero_mul] at f
      exact (mul_eq_zero.mp f).resolve_right hv.ne'
  · have h := closed_sum (s := 0) ⟨le_rfl,zero_le_one⟩ ht ht'
    rw [mₛ_zero,mul_zero,sub_zero,div_one] at h
    rw [root_value ht ht']
    exact hasSum_beside.mpr h
  · intro s hs
    refine ⟨?_,differentiable hs ht ht'⟩
    rw [closed_value hs.2 ht ht']
    exact hasSum_beside.mpr (closed_sum hs ht ht')

/-- info: 'PaperLower.empty_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms empty_closed

end PaperLower
