module

public import Growth1324.Lower.Markers.Divisors.BlockDenominators

/-! # Closed forms on the whole marker interval -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

variable {t s : ℝ}

def Block.Positive (m : Block) : Prop :=
  0 < m.den m.R.empty ∧ 0 < m.valDen ∧ 0 < m.den m.R.val

theorem Block.Positive.pivots {m : Block} (h : m.Positive) : m.Pivots :=
  ⟨h.1.ne',h.2.1.ne',h.2.2.ne'⟩

def Block.Forms (m : Block) (i : Option ℕ) (t s : ℝ) : Prop :=
  match i with
  | some _ => m.den m.R.empty = (1+p t)/v t ∧ m.valDen = 1 ∧
      m.den m.R.val = (1+p t)/v t
  | none => m.den m.R.empty = (1+p t)*(v t-p t*(1+k t))/v t^2 ∧
      m.valDen = (1-k t*s*(1+p t))/((1+p t)*(1-k t*s)) ∧
      m.den m.R.val = (1-p t*k t-k t*s*(1+p t))/(v t*(1-k t*s))

theorem pivot_forms (ht : 0 < t) (hu : t ≤ 1/5) (hs : s ≤ 1)
    (Q : Six) (he : 1-Q.empty = (1+p t)/v t) (i : Option ℕ) :
    let m : Block := ⟨t,Q,feedbackBlock i s t,(lastSix s t).scale t⟩
    m.Forms i t s ∧ m.Positive := by
  have hv := (v_bounds ht.le hu).1
  have hp := (p_bounds ht hu).1
  have hk := k_pos_small ht hu
  have hks := k_bound ht.le hu hs
  cases i with
  | some d =>
    simp only [Block.Forms,Block.Positive,Block.den,Block.valDen,feedbackBlock,zeroSix,
      zero_mul,sub_zero,he]
    exact ⟨by simp,by positivity,one_pos,by positivity⟩
  | none =>
    have a : (1+p t)/v t - t*(chosen.x+t*lastEmpty t) =
        (1+p t)*(v t-p t*(1+k t))/v t^2 := by
      field_simp
      linear_combination - last_scaled ht hu
    have b : 1 - t*pureValue s t*chosen.x =
        (1-k t*s*(1+p t))/((1+p t)*(1-k t*s)) := by
      rw [pureValue,u]
      field_simp
      unfold p
      ring
    have c : (1+p t)/v t - t*pureValue s t*(chosen.x+t*lastEmpty t) =
        (1-p t*k t-k t*s*(1+p t))/(v t*(1-k t*s)) := by
      rw [pureValue,u]
      field_simp
      linear_combination - last_scaled ht hu
    have ka : k t < 1 := by linarith [k_bound ht.le hu (le_refl (1:ℝ))]
    have tx : t * chosen.x ≤ 1/5 :=
      (mul_le_of_le_one_right ht.le (by norm_num [chosen] : chosen.x ≤ 1)).trans hu
    have pa : 0 < v t-p t*(1+k t) := by
      rw [p,mul_right_comm _ (v t)]
      exact sub_pos.mpr (mul_lt_of_lt_one_left hv (by nlinarith))
    have pc : 0 < 1-p t*k t-k t*s*(1+p t) := by
      linarith only [k_two_p ht hu, mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hk.le hs) (show 0 ≤ 1+p t by positivity)]
    have pb : 0 < 1-k t*s*(1+p t) := by linarith [mul_pos hp hk]
    simp only [Block.Forms,Block.Positive,Block.den,Block.valDen,feedbackBlock,
      Six.scale,pureSix,restore,unitSix,mul_one,he,last_empty,a,b,c]
    exact ⟨by simp,by positivity,by positivity,by positivity⟩

theorem frozen_forms (ht : 0 < t) (hu : t ≤ 1/5) (hs : s ≤ 1) (b : ℝ) (i : Option ℕ) :
    (frozenBlock i (s,t,b)).Forms i t s ∧ (frozenBlock i (s,t,b)).Positive :=
  pivot_forms ht hu hs ((fullQ (s,t,b)).scale t) (one_sub_tE s b ht hu) i

theorem offSite_pivots (ht : 0 < t) (hu : t ≤ 1/5) (hs : s ≤ 1) (b : ℝ) (i : Option ℕ) :
    (frozenBlock i (s,t,b)).Pivots := (frozen_forms ht hu hs b i).2.pivots

theorem offSite_of_divisors (ht : 0 < t) (hu : t ≤ 1/5) (hs : s ≤ 1) {b : ℝ}
    (small : p t < s) (nz : ∀ i, (frozenBlock i (s,t,b)).divisor s ≠ 0) : OffSite s t b :=
  ⟨small,offSite_pivots ht hu hs b,nz⟩

variable {T Y : ℝ → ℝ} {w D : ℝ}

theorem blue_abs_cut (a : Forest) : |chosen.blue a| ≤ cutCount a := by
  rw [blue,abs_of_pos (positive _)]
  exact (price_range _).2.trans (cutCount_one _)

/-- The empty coordinate is independent of the marker. Use the diagonal limit
at the turn to identify it, without an interior safety premise. -/
theorem Turn.blue_empty (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (s : ℝ) :
    1-T w*(six blueCount chosen.blue s (T w)).empty = (1+p (T w))/v (T w) := by
  have e := (h.fixed_total o blue_sub blue_abs_cut (small_iso h.pos.le nil)).tendsto
  have f := h.full_pair.2.empty.limit
  have eq : (six blueCount chosen.blue s (T w)).empty =
      (fullQ (tangent w (T w) (Y w) D w)).empty := tendsto_nhds_unique e f
  rw [eq,tangent_center]
  exact one_sub_tE _ _ h.size_pos h.upper

theorem Turn.site_forms (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (hs : s ≤ 1)
    (i : Option ℕ) :
    (siteBlock i (T w) s).Forms i (T w) s ∧ (siteBlock i (T w) s).Positive :=
  pivot_forms h.size_pos h.upper hs ((six blueCount chosen.blue s (T w)).scale (T w)) (h.blue_empty o s) i

theorem Turn.site_pivots (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (hs : s ≤ 1)
    (i : Option ℕ) : (siteBlock i (T w) s).Pivots := (h.site_forms o hs i).2.pivots

end
end Domino.Motif.Eight
