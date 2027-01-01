module

public import Growth1324.Forest.RowLaw.Base

@[expose] public section

/-! # Deleting the other row

Rank counts strictly earlier visits. A missing sign is read as zero, so even
streams from a component omitting the entire row have a total definition.
-/

noncomputable section
open MeasureTheory Set Filter
namespace Growth1324.Forest.RowLaw

def row (a : Fin 4) : Fin 2 := if a.val < 2 then 0 else 1
def sign (a : Fin 4) : Fin 2 := if a = 1 ∨ a = 3 then 1 else 0

def origin (i : Fin 2) : Set (W 4) := {x | row (x 0) = i}

def rank (i : Fin 2) (x : W 4) (t : ℕ) : ℕ :=
  ∑ u ∈ Finset.range t, if row (x u) = i then 1 else 0

/-- Delete the other row and read the signs of row `i` in order, coding opens
by 0 and closes by 1. Missing signs are padded with 0. -/
def stream (i : Fin 2) (x : W 4) : W 2 := by
  classical
  exact fun j ↦ if ∃ t, row (x t) = i ∧ rank i x t = j ∧ sign (x t) = 1 then 1 else 0

variable (i : Fin 2) (x : W 4)

theorem clopen_origin : IsClopen (origin i) :=
  (isClopen_discrete {a | row a = i}).preimage (continuous_apply 0)

theorem continuous_rank (t : ℕ) : Continuous fun y ↦ rank i y t :=
  continuous_finsetSum (Finset.range t) fun u _ ↦
    (continuous_of_discreteTopology (f := fun a ↦ if row a = i then (1 : ℕ) else 0)).comp
      (continuous_apply u)

theorem measurable_stream : Measurable (stream i) := by
  classical
  apply Measurable.of_eval
  intro j
  have hm : MeasurableSet {y : W 4 | ∃ t, row (y t) = i ∧ rank i y t = j ∧ sign (y t) = 1} := by
    rw [ofPred_exists]
    refine MeasurableSet.iUnion fun t ↦ ?_
    exact ((isClopen_discrete {a | row a = i}).preimage (continuous_apply t)).2.measurableSet.inter
      (((isClopen_discrete {j}).preimage (continuous_rank i t)).2.measurableSet.inter
        ((isClopen_discrete {a | sign a = 1}).preimage (continuous_apply t)).2.measurableSet)
  exact Measurable.ite hm measurable_const measurable_const

theorem rank_succ (t : ℕ) :
    rank i x (t + 1) = rank i x t + if row (x t) = i then 1 else 0 :=
  Finset.sum_range_succ _ t

theorem rank_le (t : ℕ) : rank i x t ≤ t := by
  induction t with
  | zero => simp [rank]
  | succ t ih => rw [rank_succ]; split <;> omega

theorem rank_add (t u : ℕ) :
    rank i x (t + u) = rank i x t + rank i (shift t x) u :=
  Finset.sum_range_add _ t u

theorem rank_mono : Monotone (rank i x) :=
  monotone_nat_of_le_succ fun t ↦ by rw [rank_succ]; omega

theorem rank_strict {t u : ℕ} (h : row (x t) = i) (lt : t < u) :
    rank i x t < rank i x u := by
  have e := rank_mono i x (show t + 1 ≤ u from lt)
  rw [rank_succ, ite_eq_left h] at e
  exact e

theorem stream_at {t : ℕ} (h : row (x t) = i) : stream i x (rank i x t) = sign (x t) := by
  classical
  unfold stream
  split
  · next e =>
      obtain ⟨u, hu, eq, one⟩ := e
      have he : u = t := by
        rcases lt_trichotomy u t with l | l | l
        · exact False.elim ((rank_strict i x hu l).ne eq)
        · exact l
        · exact False.elim ((rank_strict i x h l).ne eq.symm)
      exact he ▸ one.symm
  · next e =>
      have ne : sign (x t) ≠ 1 := fun bad ↦ e ⟨t, h, rfl, bad⟩
      omega

theorem stream_first (h : x ∈ origin i) : stream i x 0 = sign (x 0) := by
  simpa [rank] using stream_at i x (t := 0) h

theorem stream_shift (t : ℕ) : stream i (shift t x) = shift (rank i x t) (stream i x) := by
  classical
  funext j
  change stream i (shift t x) j = stream i x (rank i x t + j)
  unfold stream
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨u, hu, e, hs⟩
    exact ⟨t + u, hu, by rw [rank_add, e], hs⟩
  · rintro ⟨u, hu, e, hs⟩
    have le : t ≤ u := by
      by_contra! l
      have := rank_strict i x hu l
      omega
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [rank_add] at e
    exact ⟨v, hu, Nat.add_left_cancel e, hs⟩

theorem visit_of_lt {j t : ℕ} (h : j < rank i x t) :
    ∃ u < t, row (x u) = i ∧ rank i x u = j := by
  induction t with
  | zero => simp [rank] at h
  | succ t ih =>
    by_cases l : j < rank i x t
    · obtain ⟨u, hu, hy⟩ := ih l
      exact ⟨u, by omega, hy⟩
    rw [rank_succ] at h
    split at h
    · next ht => exact ⟨t, by omega, ht, by omega⟩
    · omega

abbrev Projected (T : ℕ) := Σ m : Fin (T+1), Word 2 m.val

def pad {k T : ℕ} [NeZero k] (w : Word k T) : W k :=
  fun j ↦ if h : j < T then w ⟨j,h⟩ else 0

def project (T : ℕ) : Projected T :=
  ⟨⟨rank i x T, Nat.lt_succ_of_le (rank_le i x T)⟩, pref (rank i x T) (stream i x)⟩

def delete {T : ℕ} (i : Fin 2) (z : Word 4 T) : Projected T := project i (pad z) T

theorem rank_agree {y : W 4} {T : ℕ} (h : ∀ j < T, y j = x j) :
    rank i y T = rank i x T :=
  Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_range.mp hj)]

theorem delete_pref (T : ℕ) : delete i (pref T x) = project i x T := by
  let y := pad (pref T x)
  have hy : ∀ j < T, y j = x j := by intro j hj; simp [y, pad, hj, pref]
  have he : rank i y T = rank i x T := rank_agree i x hy
  have hs (j) (l : j < rank i x T) : stream i y j = stream i x j := by
    obtain ⟨u, hu, h, e⟩ := visit_of_lt i x l
    have hyu : row (y u) = i := by rw [hy u hu, h]
    have eq : rank i y u = rank i x u := rank_agree i x fun v hv ↦ hy v (by omega)
    rw [← e, stream_at i x h, ← eq, stream_at i y hyu, hy u hu]
  change project i y T = _
  unfold project
  apply Sigma.ext
  · exact Fin.ext he
  · exact (show HEq (pref (rank i y T) (stream i y)) (pref (rank i x T) (stream i x)) by
      rw [he]
      exact heq_of_eq (funext fun j ↦ hs j.val j.isLt))

/-- A last visit at the origin. -/
def lastVisit (i : Fin 2) : Set (W 4) :=
  {y | row (y 0) = i ∧ ∀ t : ℕ, row (y (t+1)) ≠ i}

theorem measurable_lastVisit : MeasurableSet (lastVisit i) := by
  have hm : MeasurableSet {y : W 4 | ∀ t : ℕ, row (y (t+1)) ≠ i} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun t ↦
      ((isClopen_discrete {a | row a ≠ i}).preimage (continuous_apply (t+1))).2.measurableSet
  exact (clopen_origin i).2.measurableSet.inter hm

theorem lastVisit_null {P : Law 4} (h : Stationary P) :
    (P : Measure (W 4)) (⋃ t, shift t ⁻¹' lastVisit i) = 0 := by
  let E (t : ℕ) := shift t ⁻¹' lastVisit i
  have dis {s t : ℕ} (lt : s < t) : Disjoint (E s) (E t) := by
    refine Set.disjoint_left.mpr fun y hs ht ↦ ?_
    have hn := hs.2 (t-s-1)
    have hy := ht.1
    simp only [shift, Nat.add_zero, show s + (t-s-1+1) = t by omega] at hn hy
    exact hn hy
  have hd : Pairwise (fun s t ↦ Disjoint (E s) (E t)) := fun _ _ ne ↦
    ne.lt_or_gt.elim dis fun l ↦ (dis l).symm
  have eq (t : ℕ) : (P : Measure (W 4)) (E t) = (P : Measure (W 4)) (lastVisit i) := by
    unfold E
    rw [← Measure.map_apply (continuous_shift t).measurable (measurable_lastVisit i), h.map_shift]
  have he := measure_iUnion (μ := (P : Measure (W 4))) hd
    (fun t ↦ (measurable_lastVisit i).preimage (continuous_shift t).measurable)
  simp only [eq] at he
  rw [he]
  by_cases hz : (P : Measure (W 4)) (lastVisit i) = 0
  · simp [hz]
  · rw [ENNReal.tsum_const_eq_top_of_ne_zero hz] at he
    exact False.elim (measure_ne_top _ _ he)

theorem recurs {P : Law 4} (h : Stationary P) :
    ∀ᵐ y ∂(P : Measure (W 4)), (∃ t, row (y t) = i) → ∀ N : ℕ, ∃ t ≥ N, row (y t) = i := by
  have ae : ∀ᵐ y ∂(P : Measure (W 4)), y ∉ ⋃ t, shift t ⁻¹' lastVisit i :=
    ae_iff.mpr (by simp only [not_not]; exact lastVisit_null i h)
  filter_upwards [ae] with y hy
  intro present N
  induction N with
  | zero =>
    obtain ⟨t, ht⟩ := present
    exact ⟨t, Nat.zero_le _, ht⟩
  | succ N ih =>
    obtain ⟨t, l, ht⟩ := ih
    by_contra! bad
    apply hy
    refine mem_iUnion.mpr ⟨t, ?_⟩
    exact ⟨by simpa [shift] using ht, fun u ↦ bad (t + (u + 1)) (by omega)⟩

end Growth1324.Forest.RowLaw
