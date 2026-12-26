module

public import Growth1324.Lower.Markers.Divisors.UnitResponse

/-! # The fourth safety denominator and the full block -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

variable {T Y : ℝ → ℝ} {w D s t a : ℝ}

/-- Use the entire reconstructed red vector in the feedback slot. -/
def fullBlock (z : Point) : Block :=
  ⟨z.2.1, (fullQ z).scale z.2.1, (fullA z).scale z.2.1,
    (lastSix z.1 z.2.1).scale z.2.1⟩

def safe4 (s t a : ℝ) :=
  coupledDen t a (q0 t (u t) (lastSix s t) (wholeSix s t)) (lastSix s t).empty

theorem coupled_expand (t a q z : ℝ) :
    coupledDen t a q z = (1 - t*q) - t*a*(chosen.x + t*z) := by
  unfold coupledDen simpleDen
  ring

theorem branch_u_pos (ht : 0 < t) (hu : t ≤ 1/5) : 0 < u t :=
  div_pos (v_bounds ht.le hu).1 (by have := (p_bounds ht hu).1; positivity)

theorem simple_u_pos (ht : 0 < t) (hu : t ≤ 1/5) : 0 < simpleDen t (u t) := by
  have hp := (p_bounds ht hu).1
  have e : simpleDen t (u t) = 1/(1+p t) := by
    rw [simpleDen,u]
    field_simp
    unfold p
    ring
  rw [e]
  positivity

theorem fullQ_unit (s a : ℝ) (ht : 0 < t) (hu : t ≤ 1/5) :
    u t * (1 - t * (fullQ (s,t,a)).empty) = 1 := by
  have hv := (v_bounds ht.le hu).1
  have hp := (p_bounds ht hu).1
  rw [one_sub_tE s a ht hu,u]
  field_simp

theorem safeQ_eq_fullQ (s a : ℝ) (ht : 0 < t) (hu : t ≤ 1/5) :
    simpleQ t (u t) (lastSix s t).empty (wholeSix s t).empty =
      (fullQ (s,t,a)).empty := by
  symm
  apply solve_simple (simple_u_pos ht hu).ne'
  rw [last_empty,whole_empty]
  linear_combination fullQ_empty s t a + chosen.x * fullQ_unit s a ht hu

theorem safe4_block (s a : ℝ) (ht : 0 < t) (hu : t ≤ 1/5) :
    safe4 s t a = (fullBlock (s,t,a)).den (t*a) := by
  rw [safe4,q0,coupled_expand,safeQ_eq_fullQ s a ht hu]
  rfl

theorem safe4_eq (s a : ℝ) (ht : 0 < t) (hu : t ≤ 1/5) :
    safe4 s t a = (1 - chosen.x*t*(1+k t)*a)/u t := by
  have hv := (v_bounds ht.le hu).1
  have hp := (p_bounds ht hu).1
  have e : u t * (t*(chosen.x+t*lastEmpty t)) = chosen.x*t*(1+k t) := by
    rw [u,div_mul_eq_mul_div,div_eq_iff (by positivity : 1+p t ≠ 0)]
    apply mul_right_cancel₀ hv.ne'
    have m := last_scaled ht hu
    unfold p at m ⊢
    linear_combination m
  rw [safe4,q0,coupled_expand,safeQ_eq_fullQ s a ht hu,last_empty,
    eq_div_iff (branch_u_pos ht hu).ne']
  linear_combination fullQ_unit s a ht hu - a * e

theorem safe13 (s : ℝ) (ht : 0 < t) (hu : t ≤ 1/5) :
    simpleDen t (u t) ≠ 0 ∧ safe4 s t (u t) ≠ 0 := by
  refine ⟨(simple_u_pos ht hu).ne',?_⟩
  have hp := (p_bounds ht hu).1
  have hk := k_pos_small ht hu
  have hpk : p t * k t < 1 := by nlinarith [k_two_p ht hu]
  rw [safe4_eq s _ ht hu]
  apply div_ne_zero _ (branch_u_pos ht hu).ne'
  apply ne_of_gt
  rw [sub_pos,u,← mul_div_assoc,div_lt_iff₀ (by positivity : 0 < 1+p t)]
  unfold p at hpk ⊢
  linarith only [hpk]

theorem safeAt_iff_pair (s a : ℝ) (ht : 0 < t) (hu : t ≤ 1/5) :
    safeAt s t a ↔ simpleDen t a ≠ 0 ∧ safe4 s t a ≠ 0 := by
  obtain ⟨e,j⟩ := safe13 s ht hu
  exact ⟨fun h ↦ ⟨h.2.1,h.2.2.2⟩,fun h ↦ ⟨e,h.1,j,h.2⟩⟩

/-- Even a nonnegative fourth pivot precludes a zero value denominator. -/
theorem simple_pos_of_safe4 (ht : 0 < t) (hu : t ≤ 1/5) (hn : 0 ≤ safe4 s t a) :
    0 < simpleDen t a := by
  rw [safe4_eq s a ht hu] at hn
  rw [le_div_iff₀ (branch_u_pos ht hu),zero_mul] at hn
  have hk := k_pos_small ht hu
  apply pos_of_mul_pos_right _ (show 0 ≤ 1+k t by positivity)
  unfold simpleDen
  linarith only [hn,hk]

theorem fullBlock_den_val (s a : ℝ) (ht : 0 < t) (hu : t ≤ 1/5) :
    (fullBlock (s,t,a)).den (fullBlock (s,t,a)).R.val =
      (1 - chosen.x*t*(1+k t)*a)/u t :=
  (safe4_block s a ht hu).symm.trans (safe4_eq s a ht hu)

end
end Domino.Motif.Eight
