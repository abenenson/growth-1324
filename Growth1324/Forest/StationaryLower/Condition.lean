module

public import Growth1324.Forest.StationaryLower.Support

@[expose] public section

/-! # Conditioning on a retained origin

The count of retained starts is constant on the support. Counting them
before taking expectations keeps the entire continuation at each start.
-/

noncomputable section
open MeasureTheory Finset
namespace Growth1324.Forest.StationaryLower
open RowLaw

variable {Ω : Type} [Fintype Ω] {p : ReflectedEdge.Dist Ω} {t : ℕ}
  {u : Ω → Tile t} {P : Law 4}

theorem start_sum (P : Law 4) (n : ℕ) (A : ℕ → Set (W 4)) (ha : ∀ j, MeasurableSet (A j)) :
    ∑ j ∈ range n, mass P (A j) =
      ∫ x, ∑ j ∈ range n, mark (A j) x ∂(P : Measure (W 4)) := by
  rw [integral_finsetSum (f := fun j ↦ mark (A j)) _
    (fun j _ ↦ (integrable_const (1 : ℝ)).indicator (ha j))]
  apply sum_congr rfl
  intro j _
  rw [mark, integral_indicator_const _ (ha j), smul_eq_mul, mul_one]
  rfl

theorem letter_mass [NeZero t] (h : P = step p (fun a ↦ (u a).block) P) (c : Fin 4) :
    mass (phase (4*t) P) (initialLetter c) = 1/4 := by
  let A := fun j ↦ shift j ⁻¹' initialLetter c
  have hm (j) : MeasurableSet (A j) :=
    (continuous_shift j).measurable (clopen_letter c).2.measurableSet
  have e : (fun x ↦ ∑ j ∈ range (4*t), mark (A j) x) =ᵐ[(P : Measure (W 4))]
      (fun _ ↦ (t : ℝ)) := by
    filter_upwards [first_tile h] with x hx
    obtain ⟨a,ha⟩ := hx
    have eq (j) : mark (A j) x = if x j = c then 1 else 0 := by
      by_cases he : x j = c <;> simp [mark, A, Set.indicator, initialLetter, shift, he]
    simp_rw [eq]
    rw [read_count, ha, Tile.counts]
  rw [phase_mass _ _ (clopen_letter c).2.measurableSet, start_sum P _ A hm, integral_congr_ae e]
  have ht : (t : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne t
  simp only [integral_const, probReal_univ, one_smul, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

def joined [NeZero t] (h : P = step p (fun a ↦ (u a).block) P) : domain :=
  ⟨phase (4*t) P, phase_stationary h, letter_mass h, forbidden h⟩

theorem retained_sum (h : P = step p (fun a ↦ (u a).block) P) (i : Fin 2)
    {B : Set (W 2)} (hb : MeasurableSet B) :
    ∑ j ∈ range (4*t), mass P (shift j ⁻¹' anchor i B) =
      ∑ j ∈ range (2*t), mass (P.map (stream i)) (shift j ⁻¹' B) := by
  let A := fun j ↦ shift j ⁻¹' anchor i B
  let C := fun j ↦ stream i ⁻¹' (shift j ⁻¹' B)
  have ha (j) : MeasurableSet (A j) := (continuous_shift j).measurable (measurable_anchor i hb)
  have hc (j) : MeasurableSet (C j) := measurable_stream i ((continuous_shift j).measurable hb)
  simp_rw [mass_map P (measurable_stream i) ((continuous_shift _).measurable hb)]
  rw [start_sum P _ A ha, start_sum P _ C hc]
  apply integral_congr_ae
  filter_upwards [first_tile h] with x hx
  obtain ⟨a,he⟩ := hx
  have r : rank i x (4*t) = 2*t := by
    rw [read_rank, he]
    exact (u a).track_length i
  have e := congrFun (continued_eq i (4*t) B) x
  unfold continued at e
  rw [r] at e
  refine e.symm.trans ?_
  unfold tally
  refine sum_congr rfl fun j _ ↦ ?_
  classical
  unfold mark Set.indicator
  exact if_congr Iff.rfl rfl rfl

theorem conditioned_phase [NeZero t] (h : P = step p (fun a ↦ (u a).block) P) (i : Fin 2) :
    Q (joined h) i = phase (2*t) (P.map (stream i)) := by
  apply law_ext
  intro n w
  have hw := (clopen_cyl w).2.measurableSet
  unfold prob
  rw [Q_mass (toUniform (joined h)) i hw]
  change 2 * mass (phase (4*t) P) _ = _
  rw [phase_mass _ _ (measurable_anchor i hw), retained_sum h i hw, phase_mass _ _ hw]
  have ht : (t : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne t
  push_cast
  field_simp
  norm_num

def rowBlock (u : Ω → Tile t) (i : Fin 2) (a : Ω) : Word 2 (2*t) :=
  signs (2*t) ((u a).track i)

theorem row_fixed (h : P = step p (fun a ↦ (u a).block) P) (i : Fin 2) :
    P.map (stream i) = step p (rowBlock u i) (P.map (stream i)) :=
  fixed_map h (measurable_stream i) (fun a x ↦ (u a).stream_block i x)

end Growth1324.Forest.StationaryLower
