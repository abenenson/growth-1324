module

public import Growth1324.Forest.ReflectedEdge.Information
public import Growth1324.Forest.RowLaw.Base

@[expose] public section

/-! # Independent blocks as a fixed point on prefix laws -/

noncomputable section
open MeasureTheory Finset
open scoped ENNReal
namespace Growth1324.Forest.StationaryLower
open RowLaw
open ReflectedEdge (avg)

variable {k l m n : ℕ} {Ω : Type} [Fintype Ω]

def mix (p : ReflectedEdge.Dist Ω) (f : Ω → Law k) : Law k :=
  ⟨Measure.sum fun a ↦ ENNReal.ofReal (p.mass a) • (f a : Measure (W k)), by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ (p.pos a).le), p.total, ENNReal.ofReal_one]⟩

theorem mass_mix (p : ReflectedEdge.Dist Ω) (f : Ω → Law k) (A : Set (W k)) :
    mass (mix p f) A = avg p (fun a ↦ mass (f a) A) := by
  unfold mass Measure.real mix avg
  simp only [ProbabilityMeasure.coe_mk, Measure.sum_apply_of_countable, tsum_fintype,
    smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _))]
  exact sum_congr rfl fun a _ ↦ by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (p.pos a).le]

theorem mass_map (P : Law k) {f : W k → W l} (hf : Measurable f)
    {A : Set (W l)} (hA : MeasurableSet A) :
    mass (P.map f) A = mass P (f ⁻¹' A) := by
  unfold mass Measure.real
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hf hA]

def prepend (w : Word k m) (x : W k) : W k :=
  fun j ↦ if h : j < m then w ⟨j,h⟩ else x (j - m)

theorem continuous_prepend (w : Word k m) : Continuous (prepend w) := by
  apply continuous_pi
  intro j
  by_cases h : j < m
  · simpa only [prepend, dite_eq_left h] using
      (continuous_const : Continuous (fun _ : W k ↦ w ⟨j,h⟩))
  · simpa only [prepend, dite_eq_right h] using
      (continuous_apply (j-m) : Continuous (fun x : W k ↦ x (j-m)))

theorem pref_prepend (w : Word k m) (x : W k) : pref m (prepend w x) = w := by
  funext j
  simp [pref, prepend, j.isLt]

theorem shift_prepend (w : Word k m) (x : W k) : shift m (prepend w x) = x := by
  funext j
  simp [shift, prepend]

variable (p : ReflectedEdge.Dist Ω) (b : Ω → Word k m)

def step (P : Law k) : Law k := mix p fun a ↦ P.map (prepend (b a))

theorem mass_step (P : Law k) {A : Set (W k)} (hA : MeasurableSet A) :
    mass (step p b P) A = avg p (fun a ↦ mass P (prepend (b a) ⁻¹' A)) := by
  unfold step
  rw [mass_mix]
  simp_rw [mass_map P (continuous_prepend _).measurable hA]

theorem prob_step_continuous (w : Word k n) :
    Continuous fun P : Law k ↦ prob (step p b P) w := by
  simp only [prob, mass_step p b _ (clopen_cyl w).2.measurableSet, avg]
  exact continuous_finsetSum _ fun a _ ↦ continuous_const.mul
    (continuous_mass ((clopen_cyl w).preimage (continuous_prepend (b a))))

theorem step_agree (hm : 0 < m) {P R : Law k}
    (h : ∀ w : Word k n, prob P w = prob R w) {j : ℕ} (hj : j ≤ n + 1)
    (v : Word k j) : prob (step p b P) v = prob (step p b R) v := by
  unfold prob
  rw [mass_step _ _ _ (clopen_cyl v).2.measurableSet,
    mass_step _ _ _ (clopen_cyl v).2.measurableSet]
  apply congrArg (avg p)
  funext a
  let g : Word k n → Word k j := fun u i ↦
    if hi : i.val < m then b a ⟨i.val,hi⟩ else u ⟨i.val-m, by omega⟩
  have e : prepend (b a) ⁻¹' cyl v = pref n ⁻¹' (g ⁻¹' {v}) := by
    ext x
    have h' : pref j (prepend (b a) x) = g (pref n x) := by
      funext i
      simp only [g, pref, prepend]
    change pref j (prepend (b a) x) = v ↔ g (pref n x) = v
    rw [h']
  have hg := (measurable_of_finite g) (measurableSet_singleton v)
  unfold mass Measure.real
  rw [e, ← Measure.map_apply (continuous_pref n).measurable hg, map_pref_eq h,
    Measure.map_apply (continuous_pref n).measurable hg]

/-- A block is independent of the entire remaining sequence. -/
theorem exists_fixed [NeZero k] (hm : 0 < m) : ∃ P : Law k, P = step p b P := by
  let S (n : ℕ) : Set (Law k) :=
    {P | ∀ j ≤ n, ∀ w : Word k j, prob P w = prob (step p b P) w}
  have closed (n) : IsClosed (S n) := by
    simp only [S, Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun w ↦
      isClosed_eq (continuous_prob w) (prob_step_continuous p b w)
  have ne (n) : (S n).Nonempty := by
    induction n with
    | zero =>
      refine ⟨default, ?_⟩
      intro j hj w
      obtain rfl : j = 0 := by omega
      have e : cyl w = Set.univ := Set.eq_univ_of_forall fun x ↦
        (show pref 0 x = w from Subsingleton.elim _ _)
      simp [prob, mass, e]
    | succ n ih =>
      obtain ⟨P,hP⟩ := ih
      exact ⟨step p b P, fun _ hj w ↦ step_agree p b hm (hP n le_rfl) hj w⟩
  obtain ⟨P,hP⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun _ _ h j hj ↦ h j (Nat.le_succ_of_le hj)) ne (closed 0).isCompact closed
  exact ⟨P, law_ext fun n w ↦ Set.mem_iInter.mp hP n n le_rfl w⟩

end Growth1324.Forest.StationaryLower
