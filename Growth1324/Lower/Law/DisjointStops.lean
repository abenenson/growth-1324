module

public import Growth1324.Lower.Law.SiblingLabels

/-! # Disjoint stops and residual cylinders

The signed logarithmic differences of successive ceilings can be summed
with nonnegative coefficients by subtracting all listed direct extensions.
For a nonnegative residual, its lower bound may be clamped at zero, including at a
label whose every extension is listed.
-/
@[expose] public section
namespace Domino.Motif.Rates
open Checker.Direct.Cuts Forest Finset Real
noncomputable section

variable (a : Rates)

/-- Listed nonempty labels at one depth. -/
def support := a.labels.erase Forest.nil

/-- Sum over the immediate extensions, with no multiplicity from longer chains. -/
def children (u : Forest) (s : Forest → ℝ) :=
  ∑ v ∈ a.support, if promote v = u then s v else 0

/-- Residual left after removing exact stops and every listed extension. -/
def residual (ρ σ : Forest → ℝ) (u : Forest) :=
  σ u - ρ u - a.children u σ

/-- Logarithmic gain over the common empty rate. -/
def gain (r : ℝ) := log (r / a.T .nil)

/-- Signed test at a fixed depth. -/
def signed (ρ σ : Forest → ℝ) :=
  ∑ u ∈ a.support, (σ u * a.toll u + ρ u * a.adjust u)

/-- Disjoint test at the same depth. -/
def disjoint (ρ σ : Forest → ℝ) :=
  ∑ u ∈ a.support, (ρ u * a.gain (a.r u) + a.residual ρ σ u * a.gain (a.T u))

private theorem regroup (σ : Forest → ℝ) :
    (∑ u ∈ a.support, a.children u σ * a.gain (a.T u)) =
      ∑ v ∈ a.support, σ v * a.gain (a.T (promote v)) := by
  simp only [children,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v hv ↦ ?_
  rw [sum_ite_eq]
  split
  · rfl
  rename_i h
  have mem := a.closed v (mem_erase.mp hv).2
  have eq : promote v = .nil := by
    by_contra he
    exact h (mem_erase.mpr ⟨he,mem⟩)
  simp [eq,gain,(a.pos .nil).ne']

/-- The two forms agree exactly, independently of the choice of rates or densities. -/
theorem signed_eq (ρ σ : Forest → ℝ) : a.signed ρ σ = a.disjoint ρ σ := by
  unfold signed disjoint residual
  simp only [sub_mul,← add_sub_assoc,sum_sub_distrib,a.regroup]
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun u _ ↦ ?_
  simp only [toll,adjust,gain,log_div (a.pos _).ne' (a.pos _).ne',
    log_div (a.rp _).ne' (a.pos _).ne']
  ring

private theorem split_children (u f : Forest) (hf : f ≠ .nil) :
    a.children u (fun v ↦ censored v f) =
      (if f ∈ a.support then exactMark u (promote f) else 0) +
        a.children u (fun v ↦ censored v (promote f)) := by
  have e (v : Forest) :
      (if promote v = u then censored v f else 0) =
        (if f = v then exactMark u (promote f) else 0) +
        (if promote v = u then censored v (promote f) else 0) := by
    rw [censored,dite_eq_right hf]
    by_cases he : f = v
    · subst v
      by_cases he : u = promote f <;> simp [exactMark,he,eq_comm]
    simp [he,Ne.symm he]
  unfold children
  simp only [e,sum_add_distrib,sum_ite_eq]

/-- Pointwise nonnegativity of the remainder on the actual promotion chain. -/
theorem residual_nonneg (u : Forest) (hu : u ≠ .nil) (f : Forest) :
    0 ≤ a.residual (fun v ↦ exactMark v f) (fun v ↦ censored v f) u := by
  by_cases hf : f = .nil
  · subst f
    simp [residual,exactMark,hu,censored,children]
  have ih := residual_nonneg u hu (promote f)
  dsimp only [residual] at ih ⊢
  rw [a.split_children u f hf,censored,dite_eq_right hf]
  have hn : 0 ≤ exactMark u (promote f) := by unfold exactMark; split <;> simp
  change 0 ≤ exactMark u f + _ - exactMark u f - _
  split <;> linarith only [ih,hn]
termination_by nodes f
decreasing_by exact promote_lt hf

/-- Finite sums of events with nonnegative weights have nonnegative residuals at nonempty labels. -/
theorem weighted_nonneg {ι : Type} (s : Finset ι) (p : ι → ℝ) (f : ι → Forest)
    (hp : ∀ i ∈ s, 0 ≤ p i) (u : Forest) (hu : u ≠ .nil) :
    0 ≤ a.residual (fun v ↦ ∑ i ∈ s, p i * exactMark v (f i))
      (fun v ↦ ∑ i ∈ s, p i * censored v (f i)) u := by
  have h := sum_nonneg (s := s) fun i hi ↦ mul_nonneg (hp i hi)
    (a.residual_nonneg u hu (f i))
  simp only [residual,children,mul_sub,sum_sub_distrib,mul_sum,mul_ite,mul_zero] at h ⊢
  rw [sum_comm (s := s) (t := a.support)] at h
  simp only [sum_ite_irrel,sum_const_zero] at h
  exact h

private theorem children_le {s t : Forest → ℝ} (h : ∀ u ∈ a.support, s u ≤ t u)
    (u : Forest) : a.children u s ≤ a.children u t := by
  refine sum_le_sum fun v hv ↦ ?_
  split
  · exact h v hv
  exact le_rfl

/-- Directed lower bound for a row's residual mass. The child subtractions
need upper endpoints even though only a lower bound is requested. -/
theorem residual_floor {ρ σ ρhi σlo σhi : Forest → ℝ} {u : Forest}
    (nn : 0 ≤ a.residual ρ σ u) (hr : ρ u ≤ ρhi u) (hl : σlo u ≤ σ u)
    (hu : ∀ v ∈ a.support, σ v ≤ σhi v) :
    max 0 (σlo u - ρhi u - a.children u σhi) ≤ a.residual ρ σ u :=
  max_le nn (sub_le_sub (sub_le_sub hl hr) (a.children_le hu _))

/-- Directed lower bound on the signed test with no sign decisions about
ratios between successive nonempty ceilings. -/
theorem directed {ρ σ ρlo ρhi σlo σhi R T : Forest → ℝ}
    (he : ∀ u ∈ a.support, a.T .nil ≤ a.r u ∧ a.T .nil ≤ a.T u)
    (nn : ∀ u ∈ a.support, 0 ≤ a.residual ρ σ u)
    (hr : ∀ u ∈ a.support, 0 ≤ ρlo u ∧ ρlo u ≤ ρ u ∧ ρ u ≤ ρhi u)
    (hs : ∀ u ∈ a.support, σlo u ≤ σ u ∧ σ u ≤ σhi u)
    (prices : ∀ u ∈ a.support, R u ≤ a.gain (a.r u) ∧ T u ≤ a.gain (a.T u)) :
    (∑ u ∈ a.support, (ρlo u * R u +
      max 0 (σlo u - ρhi u - a.children u σhi) * T u)) ≤ a.signed ρ σ := by
  rw [a.signed_eq]
  refine sum_le_sum fun u hu ↦ ?_
  have pos (r : ℝ) (h : a.T .nil ≤ r) : 0 ≤ a.gain r :=
    log_nonneg ((one_le_div (a.pos _)).mpr h)
  obtain ⟨h0,h1,h2⟩ := hr u hu
  obtain ⟨hp,hq⟩ := prices u hu
  obtain ⟨he1,he2⟩ := he u hu
  have rest := a.residual_floor (nn u hu) h2 (hs u hu).1 (fun v hv ↦ (hs v hv).2)
  exact add_le_add ((mul_le_mul_of_nonneg_left hp h0).trans
    (mul_le_mul_of_nonneg_right h1 (pos _ he1)))
    ((mul_le_mul_of_nonneg_left hq (le_max_left _ _)).trans
      (mul_le_mul_of_nonneg_right rest (pos _ he2)))

/-- The disjoint form recovers the actual price of an individual forest,
including unlisted forests, provided the exact and ceiling rates agree at the empty forest. -/
theorem disjoint_rate (he : a.r .nil = a.T .nil) (f : Forest) :
    log (a.T .nil) +
      a.disjoint (fun v ↦ exactMark v f) (fun v ↦ censored v f) = log (a.rate f) := by
  let w := fun u ↦ censored u f * a.toll u + exactMark u f * a.adjust u
  have zero : w .nil = 0 := by
    simp [w,toll,adjust,promote,he,(a.pos _).ne']
  have eq := sum_erase_add a.labels w a.empty
  rw [zero,add_zero] at eq
  rw [← a.signed_eq,← a.total]
  change log (a.T .nil) + ∑ u ∈ a.labels.erase .nil, w u = _
  rw [eq,← sum_coe_sort]
  simp only [w,sum_add_distrib,← add_assoc,mul_comm (censored _ _),mul_comm (exactMark _ _)]

end
end Domino.Motif.Rates
