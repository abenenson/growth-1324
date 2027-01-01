module

public import Tests.Paper.Upper.LegalWords

@[expose] public section

/-! # The entropy formula

The theorem with the entropy formula for L.

The library states these facts for the letters of a word and the row that is left when the other row is deleted. Here
the rows are lists of signs, and the entropy of a word given its first row is written out. -/

noncomputable section
open Growth1324.Upper Finset Filter Topology
open Growth1324.Forest.RowLaw (W Word Law pref shift cyl mass prob origin stream row Stationary)
open Growth1324.Forest.ProjectedEntropy (table)
open scoped Classical

namespace PaperUpper

open Growth1324.Forest (RowLaw.domain RowLaw.matching RowLaw.toUniform)

/-! ## Rows, entropy and occurrences -/

/-- The first row for i = 0 and the second row for i = 1. -/
def rowOf (i : Fin 2) (z : List (Fin 4)) : List (Fin 2) := if i = 0 then rowOne z else rowTwo z

/-- The expected value of g(𝐰_N), where 𝐰_N are the first N letters of a word with the law P. -/
def mean (P : Law 4) (N : ℕ) (g : List (Fin 4) → ℝ) : ℝ := ∑ z : Word 4 N, prob P z * g (List.ofFn z)

/-- The probability that 𝐰_N has the first row x. -/
def rowMass (P : Law 4) (N : ℕ) (x : List (Fin 2)) : ℝ := mean P N fun z => if rowOne z = x then 1 else 0

/-- The entropy ℋ(𝐰_N | 𝐱_N): the expected value of minus the logarithm of the probability of 𝐰_N given its first row.
-/
def rowEntropy (P : Law 4) (N : ℕ) : ℝ :=
  ∑ z : Word 4 N, prob P z * -Real.log (prob P z / rowMass P N (rowOne (List.ofFn z)))

/-- The entropy of the first N letters of a word with the law P. -/
def blockEntropy {k : ℕ} (P : Law k) (N : ℕ) : ℝ := ∑ z : Word k N, prob P z * -Real.log (prob P z)

/-- The number of places at which the word v occurs in the row x. -/
def places (v x : List (Fin 2)) : ℕ := ((range x.length).filter fun j => v <+: x.drop j).card

theorem rowOf_letters (i : Fin 2) {N : ℕ} (z : Word 4 N) :
    rowOf i (List.ofFn z) = List.ofFn (Growth1324.Forest.RowLaw.delete i z).2 := by
  rcases Survival.fin2_cases i with rfl | rfl
  · exact Entropy.rowOne_letters z
  · exact Entropy.rowTwo_letters z

theorem projected_ext {T : ℕ} {a b : Growth1324.Forest.RowLaw.Projected T} (h : List.ofFn a.2 = List.ofFn b.2) :
    a = b := by
  obtain ⟨m, v⟩ := a
  obtain ⟨n, w⟩ := b
  have hl := congrArg List.length h
  simp only [List.length_ofFn] at hl
  obtain rfl : m = n := Fin.ext hl
  exact congrArg (Sigma.mk m) (List.ofFn_injective (show List.ofFn v = List.ofFn w from h))

theorem prob_nonneg {k N : ℕ} (P : Law k) (z : Word k N) : 0 ≤ prob P z := MeasureTheory.measureReal_nonneg

theorem push_eq_rowMass (P : Law 4) {N : ℕ} (z : Word 4 N) :
    Growth1324.Forest.Entropy.push (Growth1324.Forest.RowLaw.delete 0) (table P N)
      (Growth1324.Forest.RowLaw.delete 0 z) = rowMass P N (rowOne (List.ofFn z)) := by
  unfold Growth1324.Forest.Entropy.push rowMass mean
  refine sum_congr rfl fun u _ => ?_
  beta_reduce
  by_cases h : Growth1324.Forest.RowLaw.delete 0 u = Growth1324.Forest.RowLaw.delete 0 z
  · have h' : rowOne (List.ofFn u) = rowOne (List.ofFn z) := by
      rw [Entropy.rowOne_letters, Entropy.rowOne_letters, h]
    rw [ite_eq_left h, ite_eq_left h', mul_one]
    rfl
  · have h' : rowOne (List.ofFn u) ≠ rowOne (List.ofFn z) := by
      rw [Entropy.rowOne_letters, Entropy.rowOne_letters]
      exact fun e => h (projected_ext e)
    rw [ite_eq_right h, ite_eq_right h', mul_zero]

theorem rowMass_pos (P : Law 4) {N : ℕ} (z : Word 4 N) (h : 0 < prob P z) :
    0 < rowMass P N (rowOne (List.ofFn z)) := by
  rw [← push_eq_rowMass]
  exact h.trans_le (Growth1324.Forest.Entropy.le_push _ (prob_nonneg P) z)

theorem blockEntropy_eq {k : ℕ} (P : Law k) (N : ℕ) : blockEntropy P N = Growth1324.Forest.Entropy.H (table P N) := by
  rw [Growth1324.Forest.Entropy.H_eq, blockEntropy, ← sum_neg_distrib]
  exact sum_congr rfl fun z _ => mul_neg _ _

/-- ℋ(𝐰_N | 𝐱_N) = ℋ(𝐰_N) - ℋ(𝐱_N), in the form of the library. -/
theorem rowEntropy_eq (P : Law 4) (N : ℕ) : rowEntropy P N = Growth1324.Forest.Entropy.H (table P N) -
    Growth1324.Forest.Entropy.H (Growth1324.Forest.Entropy.push (Growth1324.Forest.RowLaw.delete 0) (table P N)) := by
  have image := Growth1324.Forest.Entropy.sum_push (Growth1324.Forest.RowLaw.delete 0) (table P N)
    fun b => Real.log (Growth1324.Forest.Entropy.push (Growth1324.Forest.RowLaw.delete 0) (table P N) b)
  rw [Growth1324.Forest.Entropy.H_eq, Growth1324.Forest.Entropy.H_eq, image, rowEntropy, neg_sub_neg, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [push_eq_rowMass]
  change prob P z * _ = prob P z * _ - prob P z * Real.log (prob P z)
  rcases (prob_nonneg P z).eq_or_lt with e | e
  · simp [← e]
  · rw [Real.log_div e.ne' (rowMass_pos P z e).ne']
    ring

/-- The count of the library is the number of places. -/
theorem occ_eq {T m : ℕ} (hm : 1 ≤ m) (a : Growth1324.Forest.RowLaw.Projected T) (v : Word 2 m) :
    Growth1324.Forest.RowLaw.occ a v = places (List.ofFn v) (List.ofFn a.2) := by
  obtain ⟨n, y⟩ := a
  have key : ∀ j, List.ofFn v <+: (List.ofFn y).drop j ↔
      j < n.val - (m - 1) ∧ pref m (shift j (Growth1324.Forest.RowLaw.pad y)) = v := by
    intro j
    rw [List.prefix_iff_eq_take]
    constructor
    · intro h
      have hl := congrArg List.length h
      simp only [List.length_ofFn, List.length_take, List.length_drop] at hl
      refine ⟨by omega, funext fun u => ?_⟩
      have hu : j + u.val < n.val := by have := u.isLt; omega
      have hv := congrArg (fun l => l[u.val]?) h
      simp only [List.length_ofFn, List.getElem?_take, u.isLt, ite_true, List.getElem?_drop, List.getElem?_ofFn, hu,
        dite_true, Option.some.injEq] at hv
      simp only [pref, shift, Growth1324.Forest.RowLaw.pad, hu, dite_true]
      exact hv.symm
    · rintro ⟨hj, rfl⟩
      refine List.ext_getElem? fun u => ?_
      by_cases hu : u < m
      · have hu' : j + u < n.val := by omega
        simp only [List.length_ofFn, List.getElem?_take, hu, ite_true, List.getElem?_drop, List.getElem?_ofFn, hu',
          dite_true, pref, shift, Growth1324.Forest.RowLaw.pad]
      · simp [hu]
  unfold Growth1324.Forest.RowLaw.occ Growth1324.Forest.RowLaw.tally places
  have same : (range (List.ofFn y).length).filter (fun j => List.ofFn v <+: (List.ofFn y).drop j) =
      (range (n.val - (m - 1))).filter fun j => pref m (shift j (Growth1324.Forest.RowLaw.pad y)) = v := by
    ext j
    simp only [mem_filter, mem_range, key, List.length_ofFn]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, h2⟩
  rw [same, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : pref m (shift j (Growth1324.Forest.RowLaw.pad y)) = v
  · rw [ite_eq_left h]
    simp [Growth1324.Forest.RowLaw.mark, cyl, h]
  · rw [ite_eq_right h]
    simp [Growth1324.Forest.RowLaw.mark, cyl, h]

/-! ## The theorem -/

/-- The claims of the entropy formula on the law P of an infinite word 𝐰 over a, b, c, d and a law Q on infinite words
of signs. The numbers hP and hQ are the entropies h(P) and h(Q). -/
structure EntropyLaw (P : Law 4) (Q : Law 2) (hP hQ : ℝ) : Prop where
  stationary : Stationary P
  stationary_row : Stationary Q
  /-- (i): each letter has the probability 1/4 at each place. -/
  letters : ∀ (j : ℕ) (e : Fin 4), mass P {w | w j = e} = 1 / 4
  /-- (i): the word is legal with probability one. An infinite word is legal if all its beginnings are. -/
  legal : ∀ᵐ w ∂(P : MeasureTheory.Measure (W 4)), ∀ N, LegalWord (List.ofFn (pref N w))
  /-- (ii): if the first letter belongs to a row, then under this condition the row has the law Q. -/
  rows : ∀ (i : Fin 2) (B : Set (W 2)), MeasurableSet B →
    mass P (origin i) = 1 / 2 ∧ mass P (stream i ⁻¹' B ∩ origin i) = mass P (origin i) * mass Q B
  entropy : Tendsto (fun N : ℕ => blockEntropy P N / N) atTop (𝓝 hP)
  entropy_row : Tendsto (fun N : ℕ => blockEntropy Q N / N) atTop (𝓝 hQ)
  /-- (iii) -/
  growth : Real.log Growth1324.Forest.Strip.L ≤ 4 * hP - 2 * hQ
  /-- (iii) -/
  given_row : Tendsto (fun N : ℕ => 1 / N * rowEntropy P N) atTop (𝓝 (hP - 1 / 2 * hQ))
  /-- (iv): the expected number of places at which v occurs in a row of 𝐰_N. -/
  occurrences : ∀ (i : Fin 2) (N m : ℕ), 1 ≤ m →
    (∀ v : Word 2 m, mean P N (fun z => places (List.ofFn v) (rowOf i z)) ≤ N / 2 * prob Q v) ∧
      ∑ v : Word 2 m, (N / 2 * prob Q v - mean P N fun z => places (List.ofFn v) (rowOf i z)) ≤ m - 1

/-- **Theorem (Entropy formula).** There are a random infinite word with a stationary law P and a stationary law Q on
infinite words of signs with the properties (i) to (iv). -/
theorem theorem_entropy : ∃ P Q hP hQ, EntropyLaw P Q hP hQ := by
  obtain ⟨P, matching, large⟩ := Growth1324.Forest.StationaryLower.exists_score_ge_log
  have same : ∀ i, Growth1324.Forest.RowLaw.Q P.val i = Growth1324.Forest.RowLaw.Q P.val 0 := by
    intro i
    rcases Survival.fin2_cases i with rfl | rfl
    · rfl
    · exact ((Growth1324.Forest.RowLaw.matching_iff P).1 matching).symm
  have stat := Growth1324.Forest.RowLaw.stationary_Q (RowLaw.toUniform P) 0
  refine ⟨P.val, Growth1324.Forest.RowLaw.Q P.val 0, _, _,
    { stationary := P.property.1
      stationary_row := stat
      letters := fun j e => ?_
      legal := ?_
      rows := fun i B hB => ?_
      entropy := ?_
      entropy_row := ?_
      growth := large
      given_row := ?_
      occurrences := fun i N m hm => ?_ }⟩
  · have h : (P.val : MeasureTheory.Measure (W 4)) (shift j ⁻¹' Growth1324.Forest.RowLaw.initialLetter e) =
        (P.val : MeasureTheory.Measure (W 4)) (Growth1324.Forest.RowLaw.initialLetter e) := by
      rw [← MeasureTheory.Measure.map_apply (Growth1324.Forest.RowLaw.continuous_shift j).measurable
        (Growth1324.Forest.RowLaw.clopen_letter e).2.measurableSet, P.property.1.map_shift]
    refine Eq.trans ?_ (P.property.2.1 e)
    exact congrArg ENNReal.toReal h
  · rw [MeasureTheory.ae_all_iff]
    intro N
    have each : ∀ z : Word 4 N, ¬LegalWord (List.ofFn z) →
        ∀ᵐ w ∂(P.val : MeasureTheory.Measure (W 4)), pref N w ≠ z := by
      intro z hz
      have zero : prob P.val z = 0 := by
        by_contra ne
        exact hz ((legal_iff _).1 (Entropy.legal_of_pos P z ((prob_nonneg P.val z).lt_of_ne' ne)))
      have null := (MeasureTheory.measureReal_eq_zero_iff).1 zero
      rw [MeasureTheory.ae_iff]
      simpa [cyl, Set.preimage] using null
    have all : ∀ᵐ w ∂(P.val : MeasureTheory.Measure (W 4)), ∀ z : Word 4 N, ¬LegalWord (List.ofFn z) →
        pref N w ≠ z := by
      rw [MeasureTheory.ae_all_iff]
      intro z
      by_cases hz : LegalWord (List.ofFn z)
      · exact Eventually.of_forall fun w h => absurd hz h
      · filter_upwards [each z hz] with w hw _ using hw
    filter_upwards [all] with w hw
    by_contra bad
    exact hw _ bad rfl
  · have half : mass P.val (origin i) = 1 / 2 := Growth1324.Forest.RowLaw.origin_mass (RowLaw.toUniform P) i
    refine ⟨half, ?_⟩
    have h : mass (Growth1324.Forest.RowLaw.Q P.val i) B = 2 * mass P.val (stream i ⁻¹' B ∩ origin i) :=
      Growth1324.Forest.RowLaw.Q_mass (RowLaw.toUniform P) i hB
    rw [← same i, h, half]
    ring
  · simp only [blockEntropy_eq]
    exact Growth1324.Forest.ProjectedEntropy.block_rate P.property.1
  · simp only [blockEntropy_eq]
    exact Growth1324.Forest.ProjectedEntropy.block_rate stat
  · have h := Growth1324.Forest.ProjectedEntropy.residual_rate (RowLaw.toUniform P) 0
    have e : ∀ N, Growth1324.Forest.ProjectedEntropy.residual P.val 0 N = rowEntropy P.val N := fun N =>
      (Growth1324.Forest.ProjectedEntropy.residual_eq 0 (RowLaw.toUniform P) N).trans (rowEntropy_eq P.val N).symm
    refine (h.congr fun N => ?_).trans_eq ?_
    · change Growth1324.Forest.ProjectedEntropy.residual P.val 0 N / N = _
      rw [e]
      ring
    · congr 1
      unfold Growth1324.Forest.ProjectedEntropy.difference
      ring
  · obtain ⟨d, d0, small, h⟩ := Growth1324.Forest.RowLaw.occurrence_bound i N (RowLaw.toUniform P) m
    have h' : ∀ v : Word 2 m, mean P.val N (fun z => places (List.ofFn v) (rowOf i z)) =
        N / 2 * prob (Growth1324.Forest.RowLaw.Q P.val 0) v - d v := by
      intro v
      rw [← same i]
      refine Eq.trans ?_ (h v)
      rw [Growth1324.Forest.RowLaw.expected_sum]
      refine sum_congr rfl fun z _ => ?_
      beta_reduce
      rw [occ_eq hm, rowOf_letters]
    refine ⟨fun v => by rw [h' v]; linarith [d0 v], ?_⟩
    simp only [h', sub_sub_cancel]
    refine small.trans (le_of_eq ?_)
    rw [Nat.cast_sub hm, Nat.cast_one]

end PaperUpper

/-- info: 'PaperUpper.theorem_entropy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.theorem_entropy
