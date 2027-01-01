module

public import Growth1324.Forest.RowLaw.Stream

@[expose] public section

/-! # Closed constraints and origin-conditioned row laws -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Growth1324.Forest.RowLaw

def initialLetter (a : Fin 4) : Set (W 4) := {x | x 0 = a}

theorem clopen_letter (a : Fin 4) : IsClopen (initialLetter a) :=
  (isClopen_discrete {a}).preimage (continuous_apply 0)

/-- Change in the earlier balance, +1 for `a`, −1 for `b` and zero in the later row. -/
def earlierStep (a : Fin 4) : ℤ := if a = 0 then 1 else if a = 1 then -1 else 0

/-- Change in the later balance, +1 for `c`, −1 for `d` and zero in the earlier row. -/
def laterStep (a : Fin 4) : ℤ := if a = 2 then 1 else if a = 3 then -1 else 0

variable {n : ℕ}

/-- A finite failure of closing. Starting at `a`, the earlier balance stays positive
on every nonempty prefix while the later balance ends negative. -/
def witness (w : Word 4 n) : Prop :=
  (∃ h : 0 < n, w ⟨0,h⟩ = 0) ∧
  (∀ j : Fin n, 0 < ∑ u ∈ Finset.Iic j, earlierStep (w u)) ∧
  (∑ u, laterStep (w u)) < 0

/-- A pair violating grouping. A `b` follows a later-row letter or a `c` precedes
an earlier-row letter. -/
def badPair (w : Word 4 n) : Prop :=
  n = 2 ∧ ∃ h : 1 < n,
    let a := w ⟨0, by omega⟩
    let b := w ⟨1, h⟩
    (b = 1 ∧ row a ≠ 0) ∨ (a = 2 ∧ row b ≠ 1)

/-- Stationary word laws with initial letter masses 1/4 that pass grouping and
closing almost surely. Admissibility also requires the row laws to agree. -/
def domain : Set (Law 4) :=
  {P | Stationary P} ∩
  ({P | ∀ a, mass P (initialLetter a) = 1/4} ∩
   {P | ∀ n, ∀ w : Word 4 n, badPair w ∨ witness w → prob P w = 0})

theorem closed_domain : IsClosed domain := by
  refine (closed_stationary 4).inter (IsClosed.inter ?_ ?_)
  · simp only [ofPred_forall]
    exact isClosed_iInter fun a ↦ isClosed_eq (continuous_mass (clopen_letter a)) continuous_const
  · simp only [ofPred_forall]
    exact isClosed_iInter fun n ↦ isClosed_iInter fun w ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_prob w) continuous_const

theorem compact_domain : IsCompact domain := closed_domain.isCompact

theorem forbidden_translate (P : domain) (w : Word 4 n) (hw : badPair w ∨ witness w)
    (t : ℕ) :
    mass P.val (shift t ⁻¹' cyl w) = 0 := by
  unfold mass Measure.real
  rw [← Measure.map_apply (continuous_shift t).measurable (clopen_cyl w).2.measurableSet,
    P.property.1.map_shift]
  exact P.property.2.2 n w hw

/-- Stationary laws with uniform one-letter marginals, before either word test. -/
def uniformLaws : Set (Law 4) :=
  {P | Stationary P ∧ ∀ a, mass P (initialLetter a) = 1/4}

/-- Forget the grouping and closing conditions. -/
abbrev toUniform (P : domain) : uniformLaws :=
  ⟨P.val, P.property.1, P.property.2.1⟩

theorem continuous_toUniform : Continuous toUniform :=
  continuous_subtype_val.subtype_mk _

variable (P : uniformLaws) (i : Fin 2)

theorem origin_mass : mass P.val (origin i) = 1/2 := by
  have pair (a b : Fin 4) (ne : a ≠ b) (e : origin i = initialLetter a ∪ initialLetter b) :
      mass P.val (origin i) = 1/2 := by
    have hd : Disjoint (initialLetter a) (initialLetter b) :=
      Set.disjoint_left.mpr fun _ ha hb ↦ ne (Eq.trans (Eq.symm ha) hb)
    rw [e, mass, measureReal_union hd (clopen_letter b).2.measurableSet]
    change mass P.val (initialLetter a) + mass P.val (initialLetter b) = _
    rw [P.property.2 a, P.property.2 b]
    norm_num
  fin_cases i
  · apply pair 0 1 (by decide)
    ext x
    change row (x 0) = 0 ↔ x 0 = 0 ∨ x 0 = 1
    generalize x 0 = a
    fin_cases a <;> decide
  · apply pair 2 3 (by decide)
    ext x
    change row (x 0) = 1 ↔ x 0 = 2 ∨ x 0 = 3
    generalize x 0 = a
    fin_cases a <;> decide

/-- Normalize the restriction to an initial letter in row `i`. On `uniformLaws`
this event has mass one half. For a null event we use Mathlib's default for
normalization of the zero measure. -/
def conditioned (P : Law 4) (i : Fin 2) : Law 4 :=
  FiniteMeasure.normalize ⟨(P : Measure (W 4)).restrict (origin i), by infer_instance⟩

theorem conditioned_eq :
    (conditioned P i : Measure (W 4)) =
      ENNReal.ofReal 2 • (P.val : Measure (W 4)).restrict (origin i) := by
  let μ : FiniteMeasure (W 4) := ⟨(P.val : Measure (W 4)).restrict (origin i), by infer_instance⟩
  have hm : (μ.mass : ℝ) = 1/2 := by
    change ((P.val : Measure (W 4)).restrict (origin i) Set.univ).toReal = _
    rw [Measure.restrict_apply_univ]
    exact origin_mass P i
  have hn : μ.mass ≠ 0 := by
    intro h
    rw [h] at hm
    norm_num at hm
  change (μ.normalize : Measure (W 4)) = ENNReal.ofReal 2 • (μ : Measure (W 4))
  rw [μ.toMeasure_normalize_eq_of_ne_zero (μ.mass_ne_zero_iff.mp hn), ← Measure.coe_nnreal_smul]
  have e : (μ.mass⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2 := by
    rw [← ENNReal.coe_inv hn, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv, hm]
    norm_num
  rw [ENNReal.coe_inv hn, e]

/-- The row law `Qᵢ`. Condition on the initial letter belonging to row `i`,
keep that letter, delete the other row and read the signs. -/
def Q (P : Law 4) (i : Fin 2) : Law 2 := (conditioned P i).map (stream i)

def anchor (i : Fin 2) (B : Set (W 2)) : Set (W 4) := stream i ⁻¹' B ∩ origin i

theorem measurable_anchor {B : Set (W 2)} (hB : MeasurableSet B) :
    MeasurableSet (anchor i B) :=
  (hB.preimage (measurable_stream i)).inter (clopen_origin i).2.measurableSet

theorem Q_mass {B : Set (W 2)} (hB : MeasurableSet B) :
    mass (Q P i) B = 2 * mass P.val (anchor i B) := by
  unfold Q mass Measure.real
  rw [ProbabilityMeasure.map_apply' _ (measurable_stream i).aemeasurable hB]
  rw [conditioned_eq P i, smul_apply, smul_eq_mul,
    Measure.restrict_apply (hB.preimage (measurable_stream i)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
  rfl

end Growth1324.Forest.RowLaw
