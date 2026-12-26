module

public import Growth1324.Lower.Markers.Branch.FourthDenominator

/-! # The jump at a zero of the coupled denominator -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

variable {T Y : ℝ → ℝ} {w D s t a : ℝ}

theorem total_nonneg {N : Forest → Forest → ℕ} {G M : Obs}
    (ht : 0 ≤ t) (hg : ∀ f, 0 ≤ G f) (hm : ∀ R, 0 ≤ M R) :
    0 ≤ total N G t M := by
  apply tsum_nonneg
  intro n
  rw [raw_slice]
  refine Finset.sum_nonneg fun z _ ↦ mul_nonneg (mul_nonneg ?_ (hg _)) (hm _)
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg ht _) (mass_pos _).le)
    (mass_pos _).le) (Nat.cast_nonneg _)

theorem strip_nonneg (hs : 0 ≤ s) (f R : Forest) : 0 ≤ chosen.strip s f R := by
  induction R with
  | nil => exact le_rfl
  | node c r _ ih =>
    rw [strip]
    have hi : 0 ≤ iso f (node c r) := by unfold iso; split <;> norm_num
    exact add_nonneg hi (mul_nonneg
      (add_nonneg zero_le_one (mul_nonneg (slope c).le hs)) ih)

theorem Regular.kernel_at (h : Regular T Y w) (hs : s ∈ Ioo 0 w) (sm : s ≤ 1)
    (hi : T s < 1/5) (safe : safeAt s (T s) (Y s)) :
    kernel8 (s,T s,Y s) = physicalK T Y s := by
  rw [← h.local_eq hs] at safe
  have e := h.kernel8_value hs hs.1 le_rfl sm hi safe
  rw [rawK,h.local_eq hs] at e
  exact e

theorem Turn.kernel_at (h : Turn T Y w D) (hs : s ∈ Ioo 0 w)
    (safe : safeAt s (T s) (Y s)) : kernel8 (s,T s,Y s) = physicalK T Y s :=
  h.regular.kernel_at hs (hs.2.le.trans h.small)
    ((h.regular.upper h.flat.continuousWithinAt hs).trans_le h.upper) safe

theorem differentiable_of_stationary (hs : 0 < s) (ht : 0 < t)
    (stat : critical kernel8 (s,t,a) = (s,0,0)) :
    DifferentiableAt ℝ kernel8 (s,t,a) := by
  by_contra bad
  have e := (Prod.mk.inj (Prod.mk.inj stat).2).1
  change chosen.x*t*(1+s) + s * (fderiv ℝ kernel8 (s,t,a)) (0,0,1) = 0 at e
  rw [fderiv_zero_of_not_differentiableAt bad] at e
  change chosen.x*t*(1+s) + s * 0 = 0 at e
  rw [mul_zero,add_zero] at e
  exact (mul_pos (mul_pos x_pos ht) (by positivity : 0 < 1+s)).ne' e

theorem Turn.branch_differentiable (h : Turn T Y w D) :
    ∀ s ∈ Ioo 0 w, DifferentiableAt ℝ kernel8 (s,T s,Y s) :=
  fun s hs ↦ differentiable_of_stationary hs.1 (h.interior s hs).2.2.1 (h.stat s hs)

/-- The tree and two-leaf corrections see the raw last coordinate, which is zero. -/
theorem recovered_of_zero {e b : ℝ} {Z C : Six}
    (hz : coupledDen t b (simpleQ t e Z.empty C.empty) Z.empty = 0) :
    recovered t e b Z C = ⟨0,0,1+t*(b*simpleQ t b Z.val C.val),-(t*b),0,0⟩ := by
  simp [recovered,solveA,hz]

def gapTerms (s t : ℝ) (A W : Six) :=
  chosen.dl s t * A.l + chosen.dt s t * W.tree + chosen.dll s t * W.ll

/-- Separate the loss in the value slot from the other three slots. -/
theorem Regular.junk_gap (h : Regular T Y w) (hs : s ∈ Ioo 0 w)
    (sm : s ≤ 1) (hi : T s < 1/5) (hz : safe4 s (T s) (Y s) = 0) :
    physicalK T Y s - kernel8 (s,T s,Y s) =
      (if simpleDen (T s) (Y s) = 0 then
        T s * Y s * (six blueCount chosen.blue s (T s)).val else 0) +
      gapTerms s (T s) (six allCount (fun _ ↦ 1) s (T s))
        (six blueCount (fun _ ↦ 1) s (T s)) := by
  have wl := (h.red weight_one hs hs.1 le_rfl).last
  have wv := congrArg Six.val (h.blue hs hs.1.le le_rfl)
  have qv := congrArg Six.val (h.weighted_list hs hs.1 le_rfl sm hi)
  simp only [childStep,Six.withStart,Six.cat,Six.plus,Six.scale,h.value hs] at wv qv
  rw [h.value hs] at wl
  change coupledDen (T s) (Y s)
    (simpleQ (T s) (u (T s)) (lastSix s (T s)).empty (wholeSix s (T s)).empty)
    (lastSix s (T s)).empty = 0 at hz
  dsimp only [physicalK,kernel8]
  rw [recovered_of_zero hz]
  dsimp only [J,gapTerms]
  rw [wv,wl]
  split
  next e => rw [simpleQ,e,div_zero]; ring
  next ne => rw [← solve_simple ne qv]; ring

theorem Regular.junk_strict (h : Regular T Y w) (hs : s ∈ Ioo 0 w)
    (sm : s ≤ 1) (hi : T s < 1/5) (hz : safe4 s (T s) (Y s) = 0) :
    kernel8 (s,T s,Y s) < physicalK T Y s := by
  have ht := (h.interior s hs).2.2.1
  have hy : 0 < Y s := by
    have nn : 0 ≤ Y s := by
      rw [← (h.physical hs).tsum_eq]
      exact tsum_nonneg fun p ↦ (term_range p hs.1.le le_rfl ht.le le_rfl).1
    refine lt_of_le_of_ne nn fun e ↦ ?_
    rw [safe4_eq s _ ht hi.le,← e,mul_zero,sub_zero] at hz
    exact (one_div_ne_zero (branch_u_pos ht hi.le).ne') hz
  have strips (r : Forest) :
      0 ≤ total blueCount (fun _ ↦ 1) (T s) (chosen.strip s r) :=
    total_nonneg ht.le (fun _ ↦ zero_le_one) (strip_nonneg hs.1.le r)
  have al : 0 < (six allCount (fun _ ↦ 1) s (T s)).l := by
    rw [(h.red weight_one hs hs.1 le_rfl).last,h.value hs]
    exact add_pos_of_nonneg_of_pos (strips leaf) (mul_pos ht hy)
  have qv : 0 ≤ (six blueCount chosen.blue s (T s)).val :=
    total_nonneg (N := blueCount) (G := chosen.blue) (M := chosen.marker s)
      ht.le (fun _ ↦ (positive _).le) (fun r ↦ zero_le_one.trans (marker_mono hs.1.le le_rfl r).1)
  obtain ⟨dl,dt,dll⟩ := J_coeffs_pos ht hs.1.le
  rw [← sub_pos,h.junk_gap hs sm hi hz]
  apply add_pos_of_nonneg_of_pos
  · split
    · exact mul_nonneg (mul_pos ht hy).le qv
    · exact le_rfl
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (mul_pos dl al) (mul_nonneg dt.le (strips twig))) (mul_nonneg dll.le (strips two))

end
end Domino.Motif.Eight
