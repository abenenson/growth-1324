module

public import Growth1324.Upper.Survival.Read
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # First descents by their number of vertices

`DescentEqs R D H` are the recursions of the first descents, by the number `g` of vertices of the second row.
`first_descent` proves that the sum of `H g F i * Y (fall g i)` over all `g` is the value `descVal R F Y 0 i` of the
process. The proof has two parts. All partial sums are below the value of the process, so the sums converge. The
difference of the two sides, continued to all levels, is a solution of a linear equation that grows at most linearly,
and such a solution is zero.
-/

@[expose] public section
noncomputable section
open Domino Finset
open scoped Classical

namespace Growth1324.Upper.Survival

/-! ## Forest size -/

theorem size_join (F G : Forest) : size (F.join G) = size F + size G := by
  induction F with
  | nil => simp [Forest.join, size]
  | node c f _ ih => simp only [Forest.join, size, ih]; omega

theorem size_pos {F : Forest} (h : F ≠ .nil) : 0 < size F := by
  cases F with
  | nil => exact absurd rfl h
  | node c f => simp [size]

theorem size_rec {p : Forest → Prop} (h : ∀ F, (∀ G, size G < size F → p G) → p F) (F : Forest) : p F :=
  (measure size).wf.induction F h

/-! ## The mask after a descent -/

def double (i : Mask) : Mask := ⟨2 * i.val % 512, Nat.mod_lt _ (by decide)⟩

theorem down_up (i : Mask) : down (up i) = double i := by
  revert i
  unfold down up double
  decide +kernel

theorem down_double (i : Mask) : down (double i) = double (down i) := by
  revert i
  unfold down double
  decide +kernel

theorem fall_zero (i : Mask) : fall 0 i = down i := by
  apply Fin.ext
  simp [fall, Nat.mod_eq_of_lt]

theorem fall_succ (g : ℕ) (i : Mask) : fall (g + 1) i = double (fall g i) := by
  apply Fin.ext
  simp only [fall, double]
  rw [Nat.mul_mod_mod, pow_succ]
  congr 1
  ring

theorem down_fall_up (a : ℕ) (i : Mask) : down (fall a (up i)) = fall (a + 1) i := by
  induction a with
  | zero => rw [fall_zero, down_up, down_double, fall_succ, fall_zero]
  | succ a ih => rw [fall_succ, down_double, ih, ← fall_succ]

theorem fall_fall_up (a b : ℕ) (i : Mask) : fall b (fall a (up i)) = fall (a + b + 1) i := by
  induction b with
  | zero => rw [fall_zero, down_fall_up, add_zero]
  | succ b ih => rw [fall_succ, ih, ← fall_succ]; rfl

/-! ## Sums over cuts and over the number of vertices -/

theorem sum_cutSum {ι : Type*} (s : Finset ι) (T : ι → Forest → Forest → ℝ) (F : Forest) :
    ∑ g ∈ s, cutSum (T g) F = cutSum (fun I J => ∑ g ∈ s, T g I J) F := by
  induction F generalizing T with
  | nil => simp [cutSum_nil]
  | node c f _ ih => simp only [cutSum_node, sum_add_distrib, ih]

theorem hasSum_cutSum {T : ℕ → Forest → Forest → ℝ} {S : Forest → Forest → ℝ}
    (h : ∀ I J, HasSum (fun g => T g I J) (S I J)) (F : Forest) :
    HasSum (fun g => cutSum (T g) F) (cutSum S F) := by
  induction F generalizing T S with
  | nil => simpa [cutSum_nil] using h .nil .nil
  | node c f _ ih =>
    simp only [cutSum_node]
    exact (h _ _).add (ih fun I J => h (.node c I) J)

theorem hasSum_diag {X : ℕ → ℕ → ℝ} (h : Summable fun p : ℕ × ℕ => X p.1 p.2) :
    HasSum (fun n => ∑ a ∈ range (n + 1), X a (n - a)) (∑' a, ∑' b, X a b) := by
  have h1 : HasSum (fun p : ℕ × ℕ => X p.1 p.2) (∑' a, ∑' b, X a b) := by
    rw [← h.tsum_prod]
    exact h.hasSum
  have h2 := ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd :
    (Σ n : ℕ, antidiagonal n) ≃ ℕ × ℕ).hasSum_iff).2 h1
  have h3 := h2.sigma fun n => hasSum_fintype _
  convert h3 using 1
  funext n
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => X a b) n, ← Finset.sum_coe_sort]
  rfl

variable (R : Reader)

/-! ## The part of a first descent that starts with a letter of the second row -/

def midVal : Forest → (Mask → ℝ) → Val
  | .nil, Y => fallVal R Y
  | .node c f, Y => fun m i => R.s * tokenVal R (fun m j => read R c (fun n => descVal R f Y (m + n)) 0 j) m i

theorem descVal_node (c f : Forest) (Y : Mask → ℝ) (m : ℕ∞) (i : Mask) : descVal R (.node c f) Y m i
    = R.α * read R c (fun n => descVal R f Y (m + n)) 0 i + midVal R (.node c f) Y m i := rfl

theorem descVal_node_zero (c f : Forest) (Y : Mask → ℝ) (i : Mask) :
    descVal R (.node c f) Y 0 i = R.α * descVal R (c.join f) Y 0 i + midVal R (.node c f) Y 0 i := by
  rw [descVal_node]
  simp only [zero_add]
  rw [descVal, descVal, read_join]

theorem midVal_first (F : Forest) (Y : Mask → ℝ) (i : Mask) :
    midVal R F Y 0 i = (if F = .nil then R.s * (1 - R.q i) * Y (down i) else 0)
      + R.q i * midVal R F Y (0 + 1) (up i) := by
  cases F with
  | nil => rw [midVal, fallVal_zero, ite_eq_left rfl]; ring
  | node c f =>
    simp only [midVal]
    rw [tokenVal_zero R (show Bdd fun m j => read R c (fun n => descVal R f Y (m + n)) 0 j from
      (bdd_fallVal R Y).inner R c f)]
    simp
    ring

theorem midVal_split (F : Forest) (Y : Mask → ℝ) (b : ℕ∞) (i : Mask) :
    midVal R F Y (b + 1) i = cutSum (fun I J => midVal R I (descVal R J Y b) 0 i) F := by
  cases F with
  | nil =>
    rw [cutSum_nil]
    have := congrFun (fallVal_comp R Y 0 b) i
    rwa [zero_add] at this
  | node c f =>
    have h1 := descVal_split R (.node c f) Y 0 b i
    rw [zero_add, descVal_node, cutSum_node] at h1
    simp only [descVal_node, zero_add] at h1
    rw [cutSum_add, cutSum_mul] at h1
    have h2 : read R c (fun n => descVal R f Y (b + 1 + n)) 0 i
        = cutSum (fun I J => read R c (descVal R I (descVal R J Y b)) 0 i) f := by
      rw [← read_cutSum R f c fun I J => bdd_descVal R I _]
      congr 1
      funext n j
      rw [show b + 1 + n = n + b + 1 by rw [add_comm (b + 1) n, add_assoc]]
      exact descVal_split R f Y n b j
    rw [h2] at h1
    rw [cutSum_node]
    simp only [midVal] at h1 ⊢
    change _ = fallVal R _ 0 i + _
    change _ = fallVal R _ 0 i + _ at h1
    linarith

theorem midVal_eq (F : Forest) (Y : Mask → ℝ) (i : Mask) :
    midVal R F Y 0 i = (if F = .nil then R.s * (1 - R.q i) * Y (down i) else 0)
      + R.q i * cutSum (fun I J => midVal R I (descVal R J Y 0) 0 (up i)) F := by
  rw [midVal_first, midVal_split]

theorem midVal_nonneg (F : Forest) {Y : Mask → ℝ} (h : ∀ i, 0 ≤ Y i) (m : ℕ∞) (i : Mask) : 0 ≤ midVal R F Y m i := by
  cases F with
  | nil => exact fallVal_nonneg R h m i
  | node c f =>
    refine mul_nonneg R.s_pos.le (tokenVal_nonneg R ((bdd_fallVal R Y).inner R c f) (fun m i => ?_) m i)
    exact read_nonneg R c ((bdd_descVal R f Y).shift (m + ·)) (fun n i => descVal_nonneg R f h _ i) 0 i

theorem midVal_le (F : Forest) {Y : Mask → ℝ} (h : ∀ i, 0 ≤ Y i) (i : Mask) :
    midVal R F Y 0 i ≤ descVal R F Y 0 i := by
  cases F with
  | nil => exact le_rfl
  | node c f =>
    rw [descVal_node_zero]
    have := mul_nonneg (α_pos R).le (descVal_nonneg R (c.join f) h 0 i)
    linarith

theorem abs_midVal_le (F : Forest) {Y : Mask → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, |Y i| ≤ C) (i : Mask) :
    |midVal R F Y 0 i| ≤ 2 * C := by
  cases F with
  | nil => exact (abs_fallVal_le R hC h 0 i).trans (by linarith)
  | node c f =>
    have h1 := abs_le.1 (abs_descVal_le R (.node c f) hC h 0 i)
    have h2 := abs_le.1 (abs_descVal_le R (c.join f) hC h 0 i)
    have h3 := α_pos R
    have h4 := α_add R
    have h5 := R.s_pos
    rw [descVal_node_zero] at h1
    refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-! ## The recursions -/

structure DescentEqs (D H : ℕ → Forest → Mask → ℝ) : Prop where
  zero_nil : ∀ i, D 0 .nil i = R.s * (1 - R.q i)
  zero_ne : ∀ F i, F ≠ .nil → D 0 F i = 0
  succ : ∀ g F i, D (g + 1) F i
    = R.q i * cutSum (fun I J => ∑ a ∈ range (g + 1), D a I (up i) * H (g - a) J (fall a (up i))) F
  nil : ∀ g i, H g .nil i = D g .nil i
  node : ∀ g c f i, H g (.node c f) i = R.α * H g (c.join f) i + D g (.node c f) i

/-- The sum over all descents. -/
def total (X : ℕ → Forest → Mask → ℝ) (F : Forest) (Y : Mask → ℝ) (i : Mask) : ℝ := ∑' g, X g F i * Y (fall g i)

variable {R} {D H : ℕ → Forest → Mask → ℝ} (h : DescentEqs R D H)
include h

theorem DescentEqs.nonneg (g : ℕ) : ∀ F i, 0 ≤ D g F i ∧ 0 ≤ H g F i := by
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    have hD : ∀ F i, 0 ≤ D g F i := by
      intro F i
      cases g with
      | zero =>
        by_cases hF : F = .nil
        · rw [hF, h.zero_nil]
          exact (mul_pos R.s_pos (cl_pos R i)).le
        · rw [h.zero_ne F i hF]
      | succ g =>
        rw [h.succ]
        refine mul_nonneg (R.q_pos i).le (cutSum_nonneg (fun I J => sum_nonneg fun a ha => ?_) F)
        have ha' := mem_range.1 ha
        exact mul_nonneg (ih a ha' I (up i)).1 (ih (g - a) (by omega) J (fall a (up i))).2
    refine fun F => size_rec (p := fun F => ∀ i, 0 ≤ D g F i ∧ 0 ≤ H g F i) (fun F hF i => ⟨hD F i, ?_⟩) F
    cases F with
    | nil => rw [h.nil]; exact hD _ i
    | node c f =>
      rw [h.node]
      exact add_nonneg (mul_nonneg (α_pos R).le (hF (c.join f) (by rw [size_join]; simp [size]) i).2) (hD _ i)

theorem DescentEqs.succ_mul (g : ℕ) (F : Forest) (Y : Mask → ℝ) (i : Mask) : D (g + 1) F i * Y (fall (g + 1) i)
    = R.q i * cutSum (fun I J => ∑ a ∈ range (g + 1), D a I (up i)
        * (H (g - a) J (fall a (up i)) * Y (fall (g - a) (fall a (up i))))) F := by
  rw [h.succ, mul_assoc]
  congr 1
  rw [mul_comm, ← cutSum_mul]
  refine cutSum_congr fun I J _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have : a ≤ g := Nat.lt_succ_iff.1 (mem_range.1 ha)
  rw [fall_fall_up, show a + (g - a) + 1 = g + 1 by omega]
  ring

/-- Every partial sum is below the value of the process. -/
theorem DescentEqs.partial_le (N : ℕ) : ∀ F (Y : Mask → ℝ), (∀ i, 0 ≤ Y i) → ∀ i,
    ∑ g ∈ range N, D g F i * Y (fall g i) ≤ midVal R F Y 0 i ∧
    ∑ g ∈ range N, H g F i * Y (fall g i) ≤ descVal R F Y 0 i := by
  induction N with
  | zero => intro F Y hY i; simpa using ⟨midVal_nonneg R F hY 0 i, descVal_nonneg R F hY 0 i⟩
  | succ N ih =>
    have hD : ∀ F (Y : Mask → ℝ), (∀ i, 0 ≤ Y i) → ∀ i,
        ∑ g ∈ range (N + 1), D g F i * Y (fall g i) ≤ midVal R F Y 0 i := by
      intro F Y hY i
      rw [sum_range_succ', midVal_eq, add_comm]
      refine add_le_add (le_of_eq ?_) ?_
      · by_cases hF : F = .nil
        · rw [hF, h.zero_nil, ite_eq_left rfl, fall_zero]
        · rw [h.zero_ne F i hF, ite_eq_right hF, zero_mul]
      · simp only [h.succ_mul]
        rw [← mul_sum, sum_cutSum]
        refine mul_le_mul_of_nonneg_left (cutSum_mono fun I J => ?_) (R.q_pos i).le
        rw [Finset.sum_range_diag_flip N fun a b => D a I (up i) * (H b J (fall a (up i)) * Y (fall b (fall a (up i))))]
        refine le_trans (sum_le_sum fun a _ => ?_) (ih I (descVal R J Y 0) (descVal_nonneg R J hY 0) (up i)).1
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (ih J Y hY (fall a (up i))).2) (h.nonneg a I (up i)).1
        exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le N a))
          fun b _ _ => mul_nonneg (h.nonneg b J _).2 (hY _)
    refine fun F => size_rec (p := fun F => ∀ (Y : Mask → ℝ), (∀ i, 0 ≤ Y i) → ∀ i,
      ∑ g ∈ range (N + 1), D g F i * Y (fall g i) ≤ midVal R F Y 0 i ∧
      ∑ g ∈ range (N + 1), H g F i * Y (fall g i) ≤ descVal R F Y 0 i) (fun F hF Y hY i => ⟨hD F Y hY i, ?_⟩) F
    cases F with
    | nil => simp only [h.nil]; exact hD _ Y hY i
    | node c f =>
      simp only [h.node, add_mul, sum_add_distrib, mul_assoc]
      rw [← mul_sum, descVal_node_zero]
      have hs : size (c.join f) < size (.node c f) := by rw [size_join]; simp [size]
      exact add_le_add (mul_le_mul_of_nonneg_left (hF (c.join f) hs Y hY i).2 (α_pos R).le) (hD _ Y hY i)

theorem DescentEqs.summable (F : Forest) (i : Mask) : (Summable fun g => D g F i) ∧ (Summable fun g => H g F i) ∧
    ∑' g, D g F i ≤ 1 ∧ ∑' g, H g F i ≤ 1 := by
  have hp := fun N => h.partial_le N F (fun _ => 1) (fun _ => zero_le_one) i
  simp only [mul_one] at hp
  have h1 : descVal R F (fun _ => 1) 0 i ≤ 1 :=
    (abs_le.1 (abs_descVal_le R F zero_le_one (fun _ => by simp) 0 i)).2
  have h2 := (midVal_le R F (Y := fun _ => 1) (fun _ => zero_le_one) i).trans h1
  have hD := fun N => (hp N).1.trans h2
  have hH := fun N => (hp N).2.trans h1
  have sD := summable_of_sum_range_le (fun g => (h.nonneg g F i).1) hD
  have sH := summable_of_sum_range_le (fun g => (h.nonneg g F i).2) hH
  exact ⟨sD, sH, Real.tsum_le_of_sum_range_le (fun g => (h.nonneg g F i).1) hD,
    Real.tsum_le_of_sum_range_le (fun g => (h.nonneg g F i).2) hH⟩

omit h in
theorem summable_total {X : ℕ → ℝ} (h0 : ∀ g, 0 ≤ X g) (hs : Summable X) (Y : Mask → ℝ) (i : Mask) :
    Summable fun g => X g * Y (fall g i) := by
  obtain ⟨C, hC⟩ := bdd_mask Y
  refine Summable.of_norm_bounded (hs.mul_right C) fun g => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 g)]
  exact mul_le_mul_of_nonneg_left (hC 0 _) (h0 g)

theorem DescentEqs.sumD (F : Forest) (Y : Mask → ℝ) (i : Mask) : Summable fun g => D g F i * Y (fall g i) :=
  summable_total (fun g => (h.nonneg g F i).1) (h.summable F i).1 Y i

theorem DescentEqs.sumH (F : Forest) (Y : Mask → ℝ) (i : Mask) : Summable fun g => H g F i * Y (fall g i) :=
  summable_total (fun g => (h.nonneg g F i).2) (h.summable F i).2.1 Y i

theorem DescentEqs.totalD_add (F : Forest) (Y Z : Mask → ℝ) (i : Mask) :
    total D F (Y + Z) i = total D F Y i + total D F Z i := by
  simp only [total, Pi.add_apply, mul_add]
  exact (h.sumD F Y i).tsum_add (h.sumD F Z i)

theorem DescentEqs.abs_totalD_le (F : Forest) {Y : Mask → ℝ} {C : ℝ} (hC : 0 ≤ C) (hY : ∀ i, |Y i| ≤ C) (i : Mask) :
    |total D F Y i| ≤ C := by
  obtain ⟨sD, -, hD, -⟩ := h.summable F i
  have : |total D F Y i| ≤ ∑' g, D g F i * C := by
    rw [← Real.norm_eq_abs, total]
    refine tsum_of_norm_bounded (sD.mul_right C).hasSum fun g => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg g F i).1]
    exact mul_le_mul_of_nonneg_left (hY _) (h.nonneg g F i).1
  rw [tsum_mul_right] at this
  exact this.trans (mul_le_of_le_one_left hC hD)

theorem DescentEqs.totalH_nil : total H .nil = total D .nil := by
  funext Y i
  simp only [total, h.nil]

theorem DescentEqs.totalH_node (c f : Forest) (Y : Mask → ℝ) (i : Mask) :
    total H (.node c f) Y i = R.α * total H (c.join f) Y i + total D (.node c f) Y i := by
  simp only [total, h.node, add_mul, mul_assoc]
  rw [((h.sumH _ Y i).mul_left _).tsum_add (h.sumD _ Y i), tsum_mul_left]

theorem DescentEqs.summable_pair (I J : Forest) (Y : Mask → ℝ) (u : Mask) : Summable fun p : ℕ × ℕ =>
    D p.1 I u * (H p.2 J (fall p.1 u) * Y (fall p.2 (fall p.1 u))) := by
  obtain ⟨C, hC, hY⟩ := (bdd_mask Y).nonneg
  have hs0 : (0 : ℕ × ℕ → ℝ) ≤ fun p => D p.1 I u * H p.2 J (fall p.1 u) := fun p =>
    mul_nonneg (h.nonneg p.1 I u).1 (h.nonneg p.2 J (fall p.1 u)).2
  have hs : Summable fun p : ℕ × ℕ => D p.1 I u * H p.2 J (fall p.1 u) := by
    rw [summable_prod_of_nonneg hs0]
    refine ⟨fun a => (h.summable J (fall a u)).2.1.mul_left (D a I u), ?_⟩
    refine Summable.of_nonneg_of_le (fun a => tsum_nonneg fun b => hs0 (a, b))
      (fun a => ?_) (h.summable I u).1
    simp only [tsum_mul_left]
    exact mul_le_of_le_one_right (h.nonneg a I u).1 (h.summable J (fall a u)).2.2.2
  refine Summable.of_norm_bounded (hs.mul_right C) fun p => ?_
  have h1 := (h.nonneg p.1 I u).1
  have h2 := (h.nonneg p.2 J (fall p.1 u)).2
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2, mul_assoc]
  have := hY 0 (fall p.2 (fall p.1 u))
  gcongr

/-- The equation of the first descents after the summation. -/
theorem DescentEqs.totalD_eq (F : Forest) (Y : Mask → ℝ) (i : Mask) :
    total D F Y i = (if F = .nil then R.s * (1 - R.q i) * Y (down i) else 0)
      + R.q i * cutSum (fun I J => total D I (total H J Y) (up i)) F := by
  rw [total, (h.sumD F Y i).tsum_eq_zero_add]
  congr 1
  · by_cases hF : F = .nil
    · rw [hF, h.zero_nil, ite_eq_left rfl, fall_zero]
    · rw [h.zero_ne F i hF, ite_eq_right hF, zero_mul]
  · simp only [h.succ_mul, tsum_mul_left]
    congr 1
    refine (hasSum_cutSum (fun I J => ?_) F).tsum_eq
    have := hasSum_diag (X := fun a b => D a I (up i) * (H b J (fall a (up i)) * Y (fall b (fall a (up i)))))
      (h.summable_pair I J Y (up i))
    simp only [tsum_mul_left] at this
    exact this

/-! ## Uniqueness -/

omit h in
/-- A solution that grows at most linearly with the level is zero. -/
theorem zero_of_growth {X : ℕ → Mask → ℝ} {C : ℝ} (hC : 0 ≤ C) (hX : ∀ m i, |X m i| ≤ C * (m + 1))
    (h0 : ∀ i, X 0 i = R.q i * X 1 (up i))
    (h1 : ∀ m i, X (m + 1) i = R.q i * X (m + 2) (up i) + (1 - R.q i) * (R.s * X m (down i))) (m : ℕ) (i : Mask) :
    X m i = 0 := by
  obtain ⟨ρ, r0, r1, hρ⟩ := exists_rate R
  have key : ∀ n : ℕ, ∀ m i, |X m i| ≤ ρ ^ n * (C * (m + 1 + n)) := by
    intro n
    induction n with
    | zero => simpa using hX
    | succ n ih =>
      intro m i
      have a1 := R.q_pos i
      have a2 := cl_pos R i
      have a3 := R.s_pos
      have a4 : 0 ≤ ρ ^ n * C := by positivity
      cases m with
      | zero =>
        rw [h0, abs_mul, abs_of_pos a1]
        have b1 := mul_le_mul_of_nonneg_left (ih 1 (up i)) a1.le
        have b2 : R.q i ≤ ρ := by nlinarith [hρ i, mul_pos a2 a3]
        have b3 := mul_le_mul_of_nonneg_right b2 (mul_nonneg a4 (by positivity : (0 : ℝ) ≤ n + 2))
        push_cast at b1 ⊢
        rw [pow_succ]
        nlinarith
      | succ m =>
        rw [h1]
        have b1 := mul_le_mul_of_nonneg_left (ih (m + 2) (up i)) a1.le
        have b2 := mul_le_mul_of_nonneg_left (ih m (down i)) (mul_pos a2 a3).le
        have b3 := mul_le_mul_of_nonneg_right (hρ i) (mul_nonneg a4 (by positivity : (0 : ℝ) ≤ m + n + 3))
        have b4 : 0 ≤ (1 - R.q i) * R.s * (ρ ^ n * C) * 2 := by positivity
        have b5 := abs_add_le (R.q i * X (m + 2) (up i)) ((1 - R.q i) * (R.s * X m (down i)))
        rw [← mul_assoc, abs_mul, abs_mul, abs_of_pos a1, abs_of_pos (mul_pos a2 a3), mul_assoc (1 - R.q i)] at b5
        push_cast at b1 ⊢
        rw [pow_succ]
        nlinarith
  have lim : Filter.Tendsto (fun n : ℕ => ρ ^ n * (C * (m + 1 + n))) Filter.atTop (nhds 0) := by
    have l1 := (tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).mul_const (C * (m + 1))
    have l2 := (tendsto_self_mul_const_pow_of_lt_one r0 r1).mul_const C
    have := l1.add l2
    simp only [zero_mul, add_zero] at this
    refine this.congr fun n => ?_
    ring
  exact abs_nonpos_iff.1 (ge_of_tendsto' lim fun n => key n m i)

/-- The sum over the recursion is the value of the process. -/
theorem DescentEqs.first_descent (F : Forest) : ∀ (Y : Mask → ℝ) i,
    total H F Y i = descVal R F Y 0 i ∧ total D F Y i = midVal R F Y 0 i := by
  refine size_rec (p := fun F => ∀ (Y : Mask → ℝ) i,
    total H F Y i = descVal R F Y 0 i ∧ total D F Y i = midVal R F Y 0 i) (fun F ih => ?_) F
  set E : (Mask → ℝ) → Mask → ℝ := fun Y i => total D F Y i - midVal R F Y 0 i with hE
  have hHE : ∀ Y i, total H F Y i = descVal R F Y 0 i + E Y i := by
    intro Y i
    cases F with
    | nil => rw [h.totalH_nil]; simp [hE, midVal, descVal, read_nil]
    | node c f =>
      rw [h.totalH_node, (ih (c.join f) (by rw [size_join]; simp [size]) Y i).1, descVal_node_zero]
      simp only [hE]
      ring
  have hstep : ∀ Y i, E Y i = R.q i * (E (fallVal R Y 0) (up i) + total D .nil (E Y) (up i)) := by
    intro Y i
    have hHE' : total H F Y = descVal R F Y 0 + E Y := funext fun i => hHE Y i
    have e1 := h.totalD_eq F Y i
    have e2 := midVal_eq R F Y i
    have e3 : E Y i = total D F Y i - midVal R F Y 0 i := rfl
    have e4 : E (fallVal R Y 0) (up i) = total D F (fallVal R Y 0) (up i) - midVal R F (fallVal R Y 0) 0 (up i) := rfl
    rw [e3, e1, e2, e4]
    cases F with
    | nil =>
      rw [cutSum_nil, cutSum_nil, hHE', h.totalD_add]
      change _ = R.q i * (_ - midVal R .nil (descVal R .nil Y 0) 0 (up i) + _)
      change _ + R.q i * (total D .nil (fallVal R Y 0) (up i) + _) - _ = _
      ring
    | node c f =>
      have hn : size Forest.nil < size (Forest.node c f) := by simp [size]
      have n1 : total H .nil Y = fallVal R Y 0 := funext fun i => (ih .nil hn Y i).1
      have n2 : ∀ W, total D .nil W = midVal R .nil W 0 := fun W => funext fun i => (ih .nil hn W i).2
      rw [cutSum_node, cutSum_node, cutSum_eq_lt, cutSum_eq_lt (fun I J => midVal R (.node c I) _ 0 _), hHE',
        h.totalD_add, n1, n2]
      have : cutLt (fun I J => total D (.node c I) (total H J Y) (up i)) f
          = cutLt (fun I J => midVal R (.node c I) (descVal R J Y 0) 0 (up i)) f := by
        refine cutLt_congr fun I J e hJ => ?_
        have hs := congrArg size e
        rw [size_join] at hs
        have hp := size_pos hJ
        have hj : total H J Y = descVal R J Y 0 :=
          funext fun i => (ih J (by simp only [size]; omega) Y i).1
        rw [hj]
        exact (ih (.node c I) (by simp only [size]; omega) _ (up i)).2
      rw [this]
      change _ = R.q i * (_ - midVal R (.node c f) (descVal R .nil Y 0) 0 (up i) + _)
      ring
  have hnil : ∀ W i, total D .nil W i
      = R.q i * total D .nil (total D .nil W) (up i) + (1 - R.q i) * (R.s * W (down i)) := by
    intro W i
    rw [h.totalD_eq, ite_eq_left rfl, cutSum_nil, h.totalH_nil]
    ring
  have hEb : ∀ {W : Mask → ℝ} {C : ℝ}, 0 ≤ C → (∀ i, |W i| ≤ C) → ∀ i, |E W i| ≤ 3 * C := by
    intro W C hC hW i
    have h1 := abs_le.1 (h.abs_totalD_le F hC hW i)
    have h2 := abs_le.1 (abs_midVal_le R F hC hW i)
    exact abs_le.2 ⟨by simp only [hE]; linarith [h1.1, h2.2], by simp only [hE]; linarith [h1.2, h2.1]⟩
  have hzero : ∀ Y i, E Y i = 0 := by
    intro Y i
    obtain ⟨C, hC, hY⟩ := (bdd_mask Y).nonneg
    let X : ℕ → Mask → ℝ := fun m => Nat.rec (E Y) (fun m x => E (fallVal R Y m) + total D .nil x) m
    have X1 : ∀ m : ℕ, X (m + 1) = E (fallVal R Y m) + total D .nil (X m) := fun m => rfl
    refine zero_of_growth (R := R) (X := X) (C := 3 * C) (by positivity) ?_ ?_ ?_ 0 i
    · intro m
      induction m with
      | zero =>
        intro i
        change |E Y i| ≤ _
        simpa using hEb hC (hY 0) i
      | succ m ihm =>
        intro i
        rw [X1]
        have b1 := hEb hC (abs_fallVal_le R hC (hY 0) m) i
        have b2 := h.abs_totalD_le .nil (by positivity) ihm i
        refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
        push_cast
        ring
    · intro i
      exact hstep Y i
    · intro m i
      have e1 : fallVal R (fallVal R Y m) 0 = fallVal R Y ((m + 1 : ℕ) : ℕ∞) := by
        rw [← fallVal_comp]
        simp
      have e2 := hstep (fallVal R Y m) i
      have e3 := hnil (X m) i
      rw [e1] at e2
      rw [show m + 2 = m + 1 + 1 from rfl, X1 (m + 1), Pi.add_apply]
      nth_rewrite 2 [X1 m]
      rw [h.totalD_add, X1 m, Pi.add_apply, e2, e3]
      ring
  intro Y i
  have := hzero Y i
  exact ⟨by rw [hHE, this, add_zero], sub_eq_zero.1 this⟩

end Growth1324.Upper.Survival
