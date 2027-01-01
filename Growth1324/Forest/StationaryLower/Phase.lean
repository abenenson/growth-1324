module

public import Growth1324.Forest.StationaryLower.Blocks

@[expose] public section

/-! # Uniform starting positions -/

noncomputable section
open MeasureTheory Finset
namespace Growth1324.Forest.StationaryLower
open RowLaw
open ReflectedEdge (avg avg_const uniform)

variable {k l m n : ℕ} {Ω : Type} [Fintype Ω] {p : ReflectedEdge.Dist Ω}
  {b : Ω → Word k m} {P R : Law k}

theorem fixed_mass (h : P = step p b P) {A : Set (W k)} (ha : MeasurableSet A) :
    mass P A = avg p (fun a ↦ mass P (prepend (b a) ⁻¹' A)) :=
  (congrArg (fun L ↦ mass L A) h).trans (mass_step p b P ha)

theorem fixed_unique (hm : 0 < m) (h : P = step p b P) (g : R = step p b R) :
    P = R := by
  apply law_ext
  intro n
  induction n with
  | zero =>
    intro w
    have e : cyl w = Set.univ := Set.eq_univ_of_forall fun x ↦
      (show pref 0 x = w from Subsingleton.elim _ _)
    simp [prob, mass, e]
  | succ n ih =>
    intro w
    rw [h, g]
    exact step_agree p b hm ih le_rfl w

theorem fixed_map (h : P = step p b P) {f : W k → W l} (hf : Measurable f)
    {c : Ω → Word l n} (e : ∀ a x, f (prepend (b a) x) = prepend (c a) (f x)) :
    P.map f = step p c (P.map f) := by
  apply law_ext
  intro j w
  have hw := (clopen_cyl w).2.measurableSet
  unfold prob
  rw [mass_map P hf hw, fixed_mass h (hf hw), mass_step p c _ hw]
  apply congrArg (avg p)
  funext a
  rw [mass_map P hf ((continuous_prepend _).measurable hw)]
  apply congrArg (mass P)
  ext x
  simp only [Set.mem_preimage, e]

theorem shift_add (u v : ℕ) (x : W k) : shift v (shift u x) = shift (u + v) x := by
  funext j
  simp only [shift, Nat.add_assoc]

theorem fixed_shift (h : P = step p b P) {A : Set (W k)} (ha : MeasurableSet A) :
    mass P (shift m ⁻¹' A) = mass P A := by
  rw [fixed_mass h ((continuous_shift m).measurable ha)]
  have e (a : Ω) : prepend (b a) ⁻¹' (shift m ⁻¹' A) = A := by
    ext x
    simp only [Set.mem_preimage, shift_prepend]
  simp_rw [e, avg_const]

def phase (m : ℕ) [NeZero m] (P : Law k) : Law k :=
  mix (uniform (Fin m)) fun j ↦ P.map (shift j.val)

theorem phase_mass (m : ℕ) [NeZero m] (P : Law k) {A : Set (W k)} (ha : MeasurableSet A) :
    mass (phase m P) A = (m : ℝ)⁻¹ * ∑ j ∈ range m, mass P (shift j ⁻¹' A) := by
  unfold phase
  rw [mass_mix]
  simp only [avg, uniform, Fintype.card_fin, mass_map P (continuous_shift _).measurable ha,
    ← mul_sum]
  rw [← Fin.sum_univ_eq_sum_range]

theorem phase_stationary [NeZero m] (h : P = step p b P) : Stationary (phase m P) := by
  apply (stationary_iff _).mpr
  intro j w
  have hw := (clopen_cyl w).2.measurableSet
  unfold prob
  rw [phase_mass m P ((continuous_shift 1).measurable hw), phase_mass m P hw]
  have e (u : ℕ) : shift u ⁻¹' (shift 1 ⁻¹' cyl w) = shift (u+1) ⁻¹' cyl w := by
    ext x
    simp only [Set.mem_preimage, shift_add]
  simp_rw [e]
  congr 1
  let F := fun u ↦ mass P (shift u ⁻¹' cyl w)
  have h0 : F m = F 0 := by
    have e0 : shift (k := k) 0 = id := by ext; simp [shift]
    simp only [F, fixed_shift h hw, e0, Set.preimage_id]
  have eq := sum_range_succ' F m
  rw [sum_range_succ, h0] at eq
  exact (add_right_cancel eq).symm

end Growth1324.Forest.StationaryLower
