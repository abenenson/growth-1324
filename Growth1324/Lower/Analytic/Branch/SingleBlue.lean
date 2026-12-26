module

public import Growth1324.Lower.Analytic.Equations.BlueEquations
public import Growth1324.Lower.Analytic.Branch.StartingRegion
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Pure red forests and a single blue vertex

The single blue vertex chooses a gap among all red vertices, including
both ends. `single_value` evaluates this size bias by differentiating
the pure series at fixed marker.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Checker.Direct.Cuts Forest Weights Finset Filter Topology
noncomputable section

variable {T Y : ℝ → ℝ} {x w s t : ℝ}

theorem weight_iso (a : Forest) : LinearWeight (iso a) := by
  refine ⟨1, zero_le_one, fun p ↦ ?_⟩
  rw [one_mul]
  refine le_trans ?_ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  unfold iso
  split <;> simp

theorem blank_count (R : Forest) : allCount nil R = 1 := by
  have a : (allCount nil R : ℝ) = 1 := by
    have e : shuffles (nil,R.mirror) = shuffles (R.mirror,nil) := by
      simp only [shuffles]
      rw [Domino.mirror_count (cell nil rfl), Domino.mirror_twice]
    rw [allCount_eq, e]
    simpa [Forest.mirror, all_empty] using (allCount_eq R.mirror nil).symm
  exact_mod_cast a

theorem blue_leaf (R : Forest) : blueCount leaf R = 1 := by
  change blueCount (grow nil nil) R = 1
  rw [blue_count]
  rw [sum_eq_single_of_mem (R,nil) (List.mem_toFinset.mpr
    ((split_iff _ _ _).mpr (join_nil R)))]
  · simp [blank_count, blue_empty]
  rintro ⟨a,b⟩ h ne
  cases b with
  | nil =>
    have e := (split_iff _ _ _).mp (List.mem_toFinset.mp h)
    rw [join_nil] at e
    exact (ne (by rw [e])).elim
  | node c f => simp [no_blue]

theorem single_count (R : Forest) : allCount leaf R = nodes R + 1 := by
  by_cases e : R = nil
  · simp [e, all_empty, nodes]
  obtain ⟨a,b,rfl⟩ := as_grow R e
  rw [red_count, blue_leaf, single_count (a.join b), grow_nodes]
  omega
termination_by nodes R
decreasing_by
  rename_i z
  rw [z, grow_nodes]
  omega

/-- Evaluate a fixed blue forest by grouping the actual red slice. -/
theorem Regular.fixed (h : Regular T Y w) (hx : x ∈ Set.Ioo 0 w)
    (hs : 0 ≤ s) (le : s ≤ x) (a : Forest) :
    HasSum (fun n ↦ ∑ R ∈ degree n, raw allCount (T x) (a,R) * chosen.marker s R)
      (six allCount (iso a) s (T x)).val := by
  have z := h.raw_sum hx le_rfl (weight_iso a) (small_marker hs le)
  have p := z.summable.prod_factor a
  have e : HasSum (fun R ↦ raw allCount (T x) (a,R) * chosen.marker s R)
      (six allCount (iso a) s (T x)).val := by
    have v := z.tsum_eq
    rw [z.summable.tsum_prod, tsum_eq_single a] at v
    · rw [six, initial]
      simp only [← v]
      apply p.hasSum.congr_fun
      intro R
      simp [weighed, iso]
    intro b hb
    simp [weighed, iso, hb]
  apply (e.tsum_fiberwise nodes).congr_fun
  intro n
  have u : nodes ⁻¹' {n} = (degree n : Set Forest) := by
    ext R
    exact (degree_iff R n).symm
  rw [u]
  exact (Finset.tsum_subtype (degree n) _).symm

def pureValue (s t : ℝ) := u t / (1-k t*s)

def cutValue (s t : ℝ) := deriv (fun z ↦ z * pureValue s z) t

theorem Regular.pure_value (h : Regular T Y w) (hx : x ∈ Set.Ioo 0 w)
    (hs : 0 ≤ s) (le : s ≤ x) (sm : s ≤ 1) (hu : T x ≤ 1/5) :
    (six allCount (iso nil) s (T x)).val = pureValue s (T x) := by
  apply (h.fixed hx hs le nil).unique
  apply (Eight.physical (h.interior x hx).2.2.1 hu hs sm).congr_fun
  intro n
  rw [coeff, mul_sum]
  refine sum_congr rfl fun R hR ↦ ?_
  simp only [raw, blank_count, size, nodes, Forest.mirror, mass, (degree_iff R n).mp hR,
    zero_add, Nat.cast_one, mul_one, mul_assoc]

theorem Regular.single_series (h : Regular T Y w) (hx : x ∈ Set.Ioo 0 w)
    (hs : 0 ≤ s) (le : s ≤ x) :
    HasSum (fun n : ℕ ↦ T x ^ (n+1) * (n+1 : ℝ) * coeff s n)
      (six allCount (iso leaf) s (T x)).val := by
  apply (h.fixed hx hs le leaf).congr_fun
  intro n
  rw [coeff, mul_sum]
  refine sum_congr rfl fun R hR ↦ ?_
  simp only [raw, single_count, size, (degree_iff R n).mp hR, show nodes leaf = 1 by rfl,
    show mass leaf.mirror = 1 by simp [leaf, Forest.mirror, Forest.join, mass, Weights.price],
    Nat.cast_add, Nat.cast_one, Nat.add_comm 1 n]
  ring

private theorem single_converges (h : Regular T Y w) (hx : x ∈ Set.Ioo 0 w)
    (hs : 0 ≤ s) (le : s ≤ x) :
    Summable (fun n : ℕ ↦ (n+1 : ℝ) * (T x)^n * coeff s n) := by
  have a := (h.single_series hx hs le).summable
  apply (a.div_const (T x)).congr
  intro n
  rw [pow_succ]
  have := (h.interior x hx).2.2.1
  field_simp

/-- Evaluate the one-blue series by a size derivative of the ordinary series.
The derivative majorant comes from a larger interior weight. -/
theorem Regular.single_value (h : Regular T Y w) (hx : x ∈ Set.Ioo 0 w)
    (hs : 0 ≤ s) (le : s ≤ x) (sm : s ≤ 1) (hu : T x < 1/5) :
    (six allCount (iso leaf) s (T x)).val = T x * cutValue s (T x) := by
  obtain ⟨y,a,b⟩ := exists_between hx.2
  have hy : y ∈ Set.Ioo 0 w := ⟨hx.1.trans a,b⟩
  let U := Set.Ioo 0 (min (T y) (1/5))
  let g (n : ℕ) (t : ℝ) := t ^ (n+1) * coeff s n
  let d (n : ℕ) (t : ℝ) := (n+1 : ℝ) * t^n * coeff s n
  have ht : T x ∈ U := ⟨(h.interior _ hx).2.2.1,lt_min (h.strict hx hy a) hu⟩
  have v (z : ℝ) (hz : z ∈ U) : HasSum (fun n ↦ g n z) (z * pureValue s z) := by
    apply ((Eight.physical hz.1 (lt_min_iff.mp hz.2).2.le hs sm).mul_left z).congr_fun
    intro n
    unfold g
    rw [pow_succ', mul_assoc]
  have r : HasDerivAt (fun z ↦ ∑' n, g n z) (∑' n, d n (T x)) (T x) := by
    refine hasDerivAt_tsum_of_isPreconnected (g := g) (g' := d)
      (single_converges h hy hs (le.trans a.le)) isOpen_Ioo
      (Set.OrdConnected.isPreconnected (s := U) inferInstance) ?_ ?_ ht (v _ ht).summable ht
    · intro n z _
      simpa [d,g] using (hasDerivAt_pow (n+1) z).mul_const (coeff s n)
    intro n z hz
    have k := coeff_nn hs sm n
    have l := hz.1
    unfold d
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ l.le (lt_min_iff.mp hz.2).1.le _) (by positivity)) k
  have eq : (fun z ↦ z * pureValue s z) =ᶠ[𝓝 (T x)] (fun z ↦ ∑' n, g n z) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz
    exact (v z hz).tsum_eq.symm
  rw [cutValue, (r.congr_of_eventuallyEq eq).deriv]
  apply (h.single_series hx hs le).unique
  apply ((single_converges h hx hs le).hasSum.mul_left (T x)).congr_fun
  intro n
  rw [pow_succ]
  ring

/-- Reflection reduces the empty red coordinate to a pure series. -/
theorem Regular.empty_value (h : Regular T Y w) (hx : x ∈ Set.Ioo 0 w)
    (hu : T x ≤ 1/5) (s : ℝ) :
    (six allCount (fun _ ↦ 1) s (T x)).empty = u (T x) := by
  have a := h.total_pair weight_one hx (small_iso hx.1.le nil)
  have b := h.total_pair (weight_iso nil) hx (small_marker le_rfl hx.1.le)
  have l : total allCount (fun _ ↦ 1) (T x) (iso nil) =
      total allCount (iso nil) (T x) (chosen.marker 0) := by
    apply a.unique
    apply ((Equiv.prodComm Forest Forest).hasSum_iff.mpr b).congr_fun
    intro p
    change _ = T x ^ size p.swap * reference p.swap * iso nil p.2 *
      chosen.marker 0 p.1.mirror
    have e : p.2.mirror = nil ↔ p.2 = nil := by
      constructor
      · intro eq
        simpa [Forest.mirror] using congrArg Forest.mirror eq
      intro eq
      rw [eq]
      rfl
    simp only [marker_zero, mul_one, size_swap, reference_swap, iso, e]
  have v := h.pure_value hx le_rfl hx.1.le zero_le_one hu
  simpa only [six, initial, pureValue, mul_zero, sub_zero, div_one] using l.trans v

end
end Domino.Motif.Eight
