module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! # One-sided laws and prefix tests -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace Growth1324.Forest.RowLaw

abbrev W (k : ℕ) := ℕ → Fin k
abbrev Word (k n : ℕ) := Fin n → Fin k
abbrev Law (k : ℕ) := ProbabilityMeasure (W k)

variable {k n : ℕ}

def pref (n : ℕ) (x : W k) : Word k n := fun j ↦ x j.val

def shift (t : ℕ) (x : W k) : W k := fun j ↦ x (t + j)

def cyl (w : Word k n) : Set (W k) := pref n ⁻¹' {w}

/-- The probability of an event `A` under the one-sided word law `P`, as a real number. -/
def mass (P : Law k) (A : Set (W k)) : ℝ := (P : Measure (W k)).real A

/-- The probability that the initial `n` letters form the word `w`. -/
def prob (P : Law k) (w : Word k n) : ℝ := mass P (cyl w)

theorem continuous_pref (n : ℕ) : Continuous (pref (k := k) n) :=
  continuous_pi fun j ↦ continuous_apply j.val

theorem continuous_shift (t : ℕ) : Continuous (shift (k := k) t) :=
  continuous_pi fun j ↦ continuous_apply (t + j)

theorem clopen_cyl (w : Word k n) : IsClopen (cyl w) :=
  (isClopen_discrete {w}).preimage (continuous_pref n)

theorem continuous_mass {A : Set (W k)} (h : IsClopen A) :
    Continuous fun P : Law k ↦ mass P A := by
  have hc : Continuous fun P : Law k ↦ P A :=
    continuous_iff_continuousAt.mpr fun _ ↦
      ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto tendsto_id h
  exact NNReal.continuous_coe.comp hc

theorem continuous_prob (w : Word k n) : Continuous fun P : Law k ↦ prob P w :=
  continuous_mass (clopen_cyl w)

theorem compact_law (k : ℕ) : CompactSpace (Law k) := inferInstance

theorem map_pref_eq {P R : Law k} (h : ∀ w : Word k n, prob P w = prob R w) :
    (P : Measure (W k)).map (pref n) = (R : Measure (W k)).map (pref n) := by
  apply ext_iff_measureReal_singleton.mpr
  intro w
  unfold Measure.real
  rw [Measure.map_apply (continuous_pref n).measurable (measurableSet_singleton w),
      Measure.map_apply (continuous_pref n).measurable (measurableSet_singleton w)]
  exact h w

/-- Any finite set of coordinates factors through a single initial segment. -/
theorem law_ext {P R : Law k} (h : ∀ n, ∀ w : Word k n, prob P w = prob R w) : P = R := by
  apply ProbabilityMeasure.toMeasure_injective
  let D (I : Finset ℕ) : Measure (I → Fin k) := (P : Measure (W k)).map I.restrict
  have hp : IsProjectiveLimit (α := fun _ : ℕ ↦ Fin k) (P : Measure (W k)) D := fun _ ↦ rfl
  apply hp.unique
  intro I
  let m := I.sup id + 1
  let f (w : Word k m) : I → Fin k := fun j ↦
    w ⟨j.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) j.property)⟩
  have hf : Measurable f := measurable_of_finite _
  have e := congrArg (Measure.map f) (map_pref_eq (h m))
  rw [Measure.map_map hf (continuous_pref m).measurable,
    Measure.map_map hf (continuous_pref m).measurable] at e
  exact e.symm

/-- Deleting the initial letter preserves the law of the infinite word. -/
def Stationary (P : Law k) : Prop :=
  (P : Measure (W k)).map (shift 1) = (P : Measure (W k))

theorem stationary_iff (P : Law k) : Stationary P ↔
    ∀ n, ∀ w : Word k n, mass P (shift 1 ⁻¹' cyl w) = prob P w := by
  let R := P.map (shift 1)
  have hr (n) (w : Word k n) : mass P (shift 1 ⁻¹' cyl w) = prob R w := by
    unfold prob mass Measure.real
    change _ = ((P : Measure (W k)).map (shift 1) (cyl w)).toReal
    rw [Measure.map_apply (continuous_shift 1).measurable (clopen_cyl w).2.measurableSet]
  constructor
  · intro h n w
    have e : R = P := ProbabilityMeasure.toMeasure_injective h
    rw [hr, e]
  · intro h
    have e : R = P := law_ext fun n w ↦ (hr n w).symm.trans (h n w)
    exact congrArg (fun p : Law k ↦ (p : Measure (W k))) e

theorem Stationary.map_shift {P : Law k} (h : Stationary P) (t : ℕ) :
    (P : Measure (W k)).map (shift t) = (P : Measure (W k)) := by
  induction t with
  | zero =>
    have e : shift (k := k) 0 = id := by ext; simp [shift]
    rw [e, Measure.map_id]
  | succ t ih =>
    have e : shift (k := k) (t + 1) = shift 1 ∘ shift t := by
      ext x j
      simp [shift, Nat.add_assoc]
    rw [e, ← Measure.map_map (continuous_shift 1).measurable
      (continuous_shift t).measurable, ih]
    exact h

theorem closed_stationary (k : ℕ) : IsClosed {P : Law k | Stationary P} := by
  simp only [stationary_iff, ofPred_forall]
  exact isClosed_iInter fun n ↦ isClosed_iInter fun w ↦
    isClosed_eq (continuous_mass ((clopen_cyl w).preimage (continuous_shift 1)))
      (continuous_prob w)

end Growth1324.Forest.RowLaw
