module

public import Growth1324.Lower.TreeCoefficients.Implication

@[expose] public section

/-!
# Lower values of the recursion

`LowerRecipe` has the rules of `Recipe` on real numbers, with "at most" in place of equality. Every number it
gives is at most the weighted total of the series of its task. With these numbers for the numerators, a partial
sum of products is at most the step map.
-/

namespace Growth1324.Lower.TreeCoefficients
open BlockRenewal MaskedJoins MaskedJoins.ReadingMap AlignedTransfer TreeGaps
open scoped ENNReal Classical
noncomputable section
variable {B : Library} (L : ReadingMap B)

/-- The real number x is a lower value for a task. The rules are those of `Recipe` with "at most": a sum may run over
any finite part of its domain, and every value may be lowered. -/
inductive LowerRecipe (h : ℝ) (v : Values B) : Task B → ℝ → Prop
  | zero (j) : LowerRecipe h v j 0
  | weaken {j x y} (a : LowerRecipe h v j x) (nn : 0 ≤ y) (le : y ≤ x) : LowerRecipe h v j y
  | start {i : Index B} {x y} (a : LowerRecipe h v (.opening [] (L.forest i.val) [] false) x)
      (b : LowerRecipe h v (.close [] (L.forest i.val) []) y) : LowerRecipe h v (.start i) (h ^ i.val.length * (x + y))
  | rest {A H S p x y} (a : LowerRecipe h v (.base A H S p) x) (b : LowerRecipe h v (.close A H S) y) :
      LowerRecipe h v (.rest A H S p) (x + permit A S * y)
  | terminal {p} : LowerRecipe h v (.base [] [] [] p) 1
  | proceed {A H S p x} (ne : ¬ (A = [] ∧ S = [])) (a : LowerRecipe h v (.opening A H S p) x) :
      LowerRecipe h v (.base A H S p) x
  | enter {a H S p x} (u : LowerRecipe h v (.rest (children a) H S false) x) :
      LowerRecipe h v (.opening [] (a::H) S p) (h⁻¹ * x)
  | promoteRoot {a A H S x} (u : LowerRecipe h v (.rest (promote (a::A)) H S false) x) :
      LowerRecipe h v (.opening (a::A) H S true) x
  | close {A H S x y} (a : LowerRecipe h v (.peel A H S) x) (b : LowerRecipe h v (.restart A H) y) :
      LowerRecipe h v (.close A H S) (x + loop h A S * y)
  | restart {A H} (K : Finset (Index B)) (x : Index B → ℝ)
      (u : ∀ i ∈ K, LowerRecipe h v (.peel A H (L.forest i.val)) (x i)) :
      LowerRecipe h v (.restart A H) ((if A = [] then 1 else (1 - discount h v)⁻¹) * ∑ i ∈ K, v i * x i)
  | cons {a A H S x y z} (b : LowerRecipe h v (.base A H S true) x) (u : LowerRecipe h v (.peel A H S) y)
      (w : LowerRecipe h v (.moves A H S (children a)) z) :
      LowerRecipe h v (.peel A H (a::S)) (offset h A * ((if [] = children a then x + permit A S * y else 0) + z))
  | moves {A H S D} (K : Finset (Shift A H)) (x : Shift A H → ℝ) (child : ∀ d ∈ K, d.val.child = D)
      (u : ∀ d ∈ K, LowerRecipe h v (.rest d.val.active d.val.tail S true) (x d)) :
      LowerRecipe h v (.moves A H S D) (∑ d ∈ K, x d)

/-- The number x is nonnegative and at most the weighted total of the series. -/
def Below (v : Values B) (x : ℝ) (s : Series B) := 0 ≤ x ∧ ENNReal.ofReal x ≤ total v s

namespace Below
variable {v : Values B} {x y z : ℝ} {s u : Series B}

theorem zero : Below v 0 s := ⟨le_rfl, by simp⟩

theorem add (a : Below v x s) (b : Below v y u) : Below v (x + y) (fun J => s J + u J) := by
  refine ⟨add_nonneg a.1 b.1, ?_⟩
  have e : total v (fun J => s J + u J) = total v s + total v u := by
    simp only [total, mul_add, tsum_add]
  rw [e, ENNReal.ofReal_add a.1 b.1]
  exact add_le_add a.2 b.2

theorem scale (a : Below v x s) (nz : 0 ≤ z) : Below v (z * x) (fun J => ENNReal.ofReal z * s J) := by
  refine ⟨mul_nonneg nz a.1, ?_⟩
  have e : total v (fun J => ENNReal.ofReal z * s J) = ENNReal.ofReal z * total v s := by
    simp only [total, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun _ => mul_left_comm _ _ _
  rw [e, ENNReal.ofReal_mul nz]
  exact mul_le_mul_right a.2 _

theorem guard (a : Below v x s) (P : Prop) [Decidable P] :
    Below v (if P then x else 0) (fun J => if P then s J else 0) := by
  by_cases e : P
  · simpa only [ite_eq_left e] using a
  · simp only [ite_eq_right e]
    exact zero

end Below

/-- A finite partial sum of numbers is at most the whole sum. -/
theorem partial_sum {α : Type*} (K : Finset α) {x : α → ℝ} {g : α → ℝ≥0∞}
    (u : ∀ i ∈ K, 0 ≤ x i ∧ ENNReal.ofReal (x i) ≤ g i) :
    0 ≤ ∑ i ∈ K, x i ∧ ENNReal.ofReal (∑ i ∈ K, x i) ≤ ∑' i, g i := by
  refine ⟨Finset.sum_nonneg fun i m => (u i m).1, ?_⟩
  rw [ENNReal.ofReal_sum_of_nonneg fun i m => (u i m).1]
  exact (Finset.sum_le_sum fun i m => (u i m).2).trans (sum_le_tsum K)

variable {L} {h : ℝ} {v : Values B}

theorem below_restart (hh : PriceOK h) (hv : Inside v) {A H : Forest} (K : Finset (Index B)) {x : Index B → ℝ}
    (u : ∀ i ∈ K, Below v (x i) (L.peel h A H (L.forest i.val))) :
    Below v ((if A = [] then 1 else (1 - discount h v)⁻¹) * ∑ i ∈ K, v i * x i) (L.close h A H []) := by
  have s := partial_sum K (x := fun i => v i * x i) (g := fun i => nn v i * total v (L.peel h A H (L.forest i.val)))
    fun i m => ⟨mul_nonneg (hv.1 i) (u i m).1, by
      rw [ENNReal.ofReal_mul (hv.1 i)]
      exact mul_le_mul_right (u i m).2 _⟩
  have pos : 0 ≤ (1 - discount h v)⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr ((discount_bounds hh.1.le hh.2 hv.1).2.trans hv.2.le))
  rw [Below, L.eliminate_zero hh.1, L.return_factor hh.1.le hh.2 hv.1 hv.2]
  by_cases a : A = []
  · simp only [ite_eq_left a, one_mul]
    exact s
  · simp only [ite_eq_right a]
    refine ⟨mul_nonneg pos s.1, ?_⟩
    rw [ENNReal.ofReal_mul pos]
    exact mul_le_mul_right s.2 _

/-- Every lower value is nonnegative and at most the weighted total of the series of its task. -/
theorem LowerRecipe.sound {j : Task B} {x : ℝ} (hh : PriceOK h) (hv : Inside v) (w : LowerRecipe L h v j x) :
    0 ≤ x ∧ ENNReal.ofReal x ≤ total v (j.series L h) := by
  change Below v x (j.series L h)
  induction w with
  | zero j => exact Below.zero
  | weaken _ nn le a => exact ⟨nn, (ENNReal.ofReal_le_ofReal le).trans a.2⟩
  | @start i x y _ _ a b =>
    rw [Task.series, initial_split L h i]
    exact (a.add b).scale (pow_nonneg hh.1.le i.val.length)
  | @rest A H S p _ _ _ _ a b =>
    rw [Task.series, funext (L.resume (h := h) (p := p) A H S)]
    exact a.add (b.scale (permit_nn A S))
  | terminal =>
    rw [Task.series, base, ite_eq_left (And.intro rfl rfl)]
    exact ⟨zero_le_one, by simp [total, pay]⟩
  | proceed ne _ a =>
    rw [Task.series, base, ite_eq_right ne]
    exact a
  | enter _ a =>
    rw [Task.series, L.enter hh.1]
    exact a.scale (inv_nonneg.mpr hh.1.le)
  | promoteRoot _ a => rw [Task.series, L.promote_entry hh.1]; exact a
  | @close A H S _ _ _ _ a b =>
    rw [Task.series, funext (L.eliminate hh.1 A H S)]
    exact a.add (b.scale (loop_nn hh.1.le A S))
  | restart K x _ u => exact below_restart hh hv K u
  | @cons a A H S _ _ _ _ _ _ b u w =>
    rw [Task.series, peel]
    exact (((b.add (u.scale (permit_nn A S))).guard ([] = children a)).add w).scale (factor_nn hh.1 A)
  | @moves A H S D K x child _ u =>
    have e : total v (L.moves h A H S D) = ∑' d : Shift A H, total v (fun J =>
        if d.val.child = D then L.remnant h d.val.active d.val.tail S true J else 0) := by
      unfold ReadingMap.moves
      simp only [total, ← ENNReal.tsum_mul_left]
      exact tsum_comm
    rw [Task.series, Below, e]
    refine partial_sum K fun d m => ?_
    simp only [child d m, ite_true]
    exact u d m

variable [Finite (Index B)]

/-- A lower value for a start is at most the numerator. -/
theorem LowerRecipe.numerator {p : ℝ} (hp : PriceOK (1 - p)) {i : Index B} {x : ℝ} (hv : Inside v)
    (w : LowerRecipe L (1 - p) v (.start i) x) : x ≤ L.num hp v i := by
  have a := (w.sound hp hv).2
  have b := L.both_directions hp hv i
  rw [Task.series, ← L.primitive_sum (sub_pos.mp hp.1), ← b.2] at a
  exact (ENNReal.ofReal_le_ofReal_iff b.1).mp a

theorem tensor_nn {S : Type} {K : S → S → ℝ} (nn : ∀ d a, 0 ≤ K d a) (J I : List S) : 0 ≤ tensor K J I := by
  induction J generalizing I with
  | nil => cases I <;> simp [tensor]
  | cons d J ih =>
    cases I with
    | nil => simp [tensor]
    | cons a I => exact mul_nonneg (nn d a) (ih I)

theorem alpha_nn {p : ℝ} (hp : PriceOK (1 - p)) (hv : Inside v) (I : Index B) : 0 ≤ L.alpha hp v I :=
  mul_nonneg (L.both_directions hp hv I).1 (inv_nonneg.mpr (sub_nonneg.mpr hv.2.le))

theorem step_nn {p : ℝ} (hp : PriceOK (1 - p)) (hv : Inside v) {t : Table B} (ht : 0 ≤ t) (J : Index B) :
    0 ≤ L.step hp t v J :=
  tsum_nonneg fun I => mul_nonneg (tensor_nn (entry_nn ht) J.val I.val) (alpha_nn hp hv I)

/-- A sum over a finite set, with lower values for the products and for the starts, is at most the step map. -/
theorem output_lower {p : ℝ} (hp : PriceOK (1 - p)) {t : Table B} (J : Index B) (K : Finset (Index B))
    (c a : Index B → ℝ) (hv : Inside v) (ht : 0 ≤ t) (hc : ∀ I ∈ K, 0 ≤ c I ∧ c I ≤ tensor (entry t) J.val I.val)
    (ha : ∀ I ∈ K, 0 ≤ a I ∧ a I ≤ L.alpha hp v I) : ∑ I ∈ K, c I * a I ≤ L.step hp t v J := by
  have nn := tensor_nn (entry_nn ht) J.val
  refine (Finset.sum_le_sum fun I m => mul_le_mul (hc I m).2 (ha I m).2 (ha I m).1 (nn I.val)).trans ?_
  exact Summable.of_finite.sum_le_tsum K fun I _ => mul_nonneg (nn I.val) (alpha_nn hp hv I)

end
end Growth1324.Lower.TreeCoefficients

open Growth1324.Lower.TreeCoefficients
