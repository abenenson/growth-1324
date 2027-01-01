module

public import Growth1324.Forest.RowLaw.Starts

@[expose] public section

/-! # Occurrences in the finite row

Each start contributes to a single word. The only starts lost on removing
the continuation are in the last (at most) s − 1 retained positions.
-/

noncomputable section
open MeasureTheory Set
namespace Growth1324.Forest.RowLaw

variable {k n s : ℕ}

theorem prefix_sum (f : Word k n → ℝ) (x : W k) :
    (∑ z : Word k n, (cyl z).indicator (fun _ ↦ f z) x) = f (pref n x) := by
  classical
  rw [Finset.sum_eq_single (pref n x)]
  · exact indicator_of_mem (show x ∈ cyl (pref n x) from rfl) _
  · intro z _ ne
    exact indicator_of_notMem (show x ∉ cyl z from fun h ↦ ne (Eq.symm h)) _
  · simp

theorem pref_integrable (P : Law k) (f : Word k n → ℝ) :
    Integrable (fun x ↦ f (pref n x)) (P : Measure (W k)) := by
  have e : (fun x ↦ f (pref n x)) =
      fun x ↦ ∑ z : Word k n, (cyl z).indicator (fun _ ↦ f z) x :=
    funext fun x ↦ (prefix_sum f x).symm
  rw [e]
  exact integrable_finsetSum _ fun z _ ↦
    (integrable_const (f z)).indicator (clopen_cyl z).2.measurableSet

theorem pref_mean (P : Law k) (f : Word k n → ℝ) :
    (∫ x, f (pref n x) ∂(P : Measure (W k))) = ∑ z, prob P z * f z := by
  simp_rw [← prefix_sum f]
  rw [integral_finsetSum _ (fun z _ ↦
    (integrable_const (f z)).indicator (clopen_cyl z).2.measurableSet)]
  apply Finset.sum_congr rfl
  intro z _
  rw [integral_indicator_const _ (clopen_cyl z).2.measurableSet, smul_eq_mul]
  rfl

theorem sum_tally (y : W 2) (m s : ℕ) :
    ∑ w : Word 2 s, tally (cyl w) y m = (m : ℝ) := by
  unfold tally
  rw [Finset.sum_comm]
  have he (j : ℕ) : ∑ w : Word 2 s, mark (cyl w) (shift j y) = 1 :=
    prefix_sum (fun _ : Word 2 s ↦ 1) (shift j y)
  simp only [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

theorem tally_mono (B : Set (W 2)) (y : W 2) : Monotone (tally B y) := by
  apply monotone_nat_of_le_succ
  intro m
  unfold tally
  rw [Finset.sum_range_succ]
  exact le_add_of_nonneg_right (mark_bounds B _).1

/-- Count starts at retained letters with room for the entire word.
For the empty word we also count precisely the retained letters. -/
def occ {T : ℕ} (a : Projected T) (w : Word 2 s) : ℝ :=
  tally (cyl w) (pad a.2) (a.1.val - (s - 1))

variable (i : Fin 2) (T : ℕ)

def finiteCount (w : Word 2 s) (x : W 4) : ℝ := occ (delete i (pref T x)) w

def expected (P : Law 4) (i : Fin 2) (T : ℕ) (w : Word 2 s) : ℝ :=
  ∫ x, finiteCount i T w x ∂(P : Measure (W 4))

theorem expected_sum (P : Law 4) (w : Word 2 s) :
    expected P i T w = ∑ z : Word 4 T, prob P z * occ (delete i z) w :=
  pref_mean P (fun z : Word 4 T ↦ occ (delete i z) w)

theorem continuous_expected (w : Word 2 s) : Continuous fun P ↦ expected P i T w := by
  simp_rw [expected_sum]
  exact continuous_finsetSum _ fun z _ ↦ (continuous_prob z).mul continuous_const

theorem finiteCount_eq (w : Word 2 s) (x : W 4) :
    finiteCount i T w x = tally (cyl w) (stream i x) (rank i x T - (s-1)) := by
  classical
  rw [finiteCount, delete_pref]
  unfold occ project tally
  apply Finset.sum_congr rfl
  intro j hj
  have lt : j < rank i x T - (s-1) := Finset.mem_range.mp hj
  have he : pref s (shift j (pad (pref (rank i x T) (stream i x)))) =
      pref s (shift j (stream i x)) := by
    funext u
    have hu : j + u.val < rank i x T := by omega
    simp [pref, shift, pad, hu]
  unfold mark indicator
  refine if_congr ?_ rfl rfl
  change pref s (shift j (pad (pref (rank i x T) (stream i x)))) = w ↔
    pref s (shift j (stream i x)) = w
  rw [he]

def lost (w : Word 2 s) (x : W 4) : ℝ :=
  continued i T (cyl w) x - finiteCount i T w x

theorem lost_nonneg (w : Word 2 s) (x : W 4) : 0 ≤ lost i T w x := by
  rw [lost, finiteCount_eq, continued]
  exact sub_nonneg.mpr (tally_mono _ _ (Nat.sub_le _ _))

theorem lost_sum (s : ℕ) (x : W 4) :
    ∑ w : Word 2 s, lost i T w x ≤ ((s - 1 : ℕ) : ℝ) := by
  unfold lost continued
  simp_rw [finiteCount_eq]
  rw [Finset.sum_sub_distrib, sum_tally, sum_tally, sub_le_iff_le_add]
  exact_mod_cast (show rank i x T ≤ s - 1 + (rank i x T - (s - 1)) by omega)

variable (P : uniformLaws)

theorem finiteCount_integrable (w : Word 2 s) :
    Integrable (finiteCount i T w) (P.val : Measure (W 4)) :=
  pref_integrable P.val (fun z : Word 4 T ↦ occ (delete i z) w)

theorem lost_integrable (w : Word 2 s) :
    Integrable (lost i T w) (P.val : Measure (W 4)) :=
  (continued_integrable P i T (clopen_cyl w).2.measurableSet).sub
    (finiteCount_integrable i T P w)

/-- The vector error is nonnegative, with a single bound for its total mass.
The formula includes T = 0, and natural subtraction handles s = 0. -/
theorem occurrence_bound (s : ℕ) :
    ∃ e : Word 2 s → ℝ, (∀ w, 0 ≤ e w) ∧ (∑ w, e w) ≤ ((s-1 : ℕ) : ℝ) ∧
      ∀ w, expected P.val i T w = (T : ℝ) / 2 * prob (Q P i) w - e w := by
  refine ⟨fun w ↦ ∫ x, lost i T w x ∂(P.val : Measure (W 4)), ?_, ?_, ?_⟩
  · intro w
    exact integral_nonneg (lost_nonneg i T w)
  · rw [← integral_finsetSum _ (fun w _ ↦ lost_integrable i T P w)]
    have hi := integrable_finsetSum (Finset.univ : Finset (Word 2 s))
      (fun w _ ↦ lost_integrable i T P w)
    simpa using integral_mono hi (integrable_const ((s-1 : ℕ) : ℝ)) (lost_sum i T s)
  · intro w
    dsimp only [lost]
    have hm := (clopen_cyl w).2.measurableSet
    rw [integral_sub (continued_integrable P i T hm) (finiteCount_integrable i T P w),
      continued_mean P i T hm]
    unfold prob expected
    ring

end Growth1324.Forest.RowLaw
