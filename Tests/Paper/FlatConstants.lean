import Tests.Paper.TurningCurve
import Tests.Paper.RootCounts

/-! # Section 5.4, Lemma 23, constants with left derivative 0 at the turn

The functions `θ`, `y₀` and `τ` are those of `lemma22_curve`. -/
namespace PaperLower
open Domino Domino.Motif
open Set
noncomputable section

theorem cutCount_eq (T : Forest) : Eight.cutCount T = 1 + (rootForests T).length := by
  induction T with
  | nil => simp [Eight.cutCount,Eight.splits,rootForests]
  | node H G _ ih =>
    rw [Eight.cutCount_node,ih,rootForests,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

theorem storedTerm_one (t : ℝ) (X : Forest → ℝ) :
    storedTerm t X (fun _ ↦ 1) = fun p ↦ t^Motif.size p * Eight.reference p * X p.1 := by
  funext p
  simp only [storedTerm,mul_one]

/-- On the curve the sum over all pairs without a further factor converges. -/
theorem curve_unmarked {y : ℝ} (hy : y ∈ Ioc 0 y₀) :
    Summable (fun p : Pair ↦ θ y^Motif.size p * Eight.reference p) := by
  have h := curve_series hy
  rw [hasSum_pairs,storedTerm_marker] at h
  exact Eight.Physical.unmarked (T := θ) (Y := Y) h hy.1.le (θ_pos hy).le

/-- The lemma for every function with 0 ≤ 𝐗(T) ≤ 1 + k(T), where k(T) is the number of roots. The
series A_𝐗(1) converges at t = θ(y) for 0 < y ≤ y₀, in particular at t = τ, and its value has the
left derivative 0 at y₀. -/
theorem flat_constant {X : Forest → ℝ}
    (h : ∀ T, 0 ≤ X T ∧ X T ≤ 1 + (rootForests T).length) :
    (∀ y ∈ Ioc 0 y₀, Summable (pairTerm (θ y) X (fun _ ↦ 1))) ∧
      HasDerivWithinAt (fun y ↦ A (θ y) X (fun _ ↦ 1)) 0 (Iio y₀) y₀ := by
  have range (T : Forest) : X T ∈ Icc 0 (Eight.cutCount T) := by
    rw [cutCount_eq]
    exact h T
  constructor
  · intro y hy
    rw [summable_pairs,storedTerm_one]
    exact (Eight.observed_sum range (θ_pos hy) (curve_unmarked hy).hasSum).summable
  · have e : (fun y ↦ A (θ y) X (fun _ ↦ 1)) =
        fun y ↦ ∑' p : Pair, θ y^Motif.size p * Eight.reference p * X p.1 := by
      funext y
      rw [A_eq,storedTerm_one]
    rw [e]
    exact turn.flat_roots range

/-- The functions 𝐗 of Lemma 23. They are the function 1, the functions N⁼_{G,i} and N^≥_{G,i}
for a nonempty label G and i ≤ 4, and the indicators of the events that T* is a given label or can
be promoted to it. -/
inductive Listed : (Forest → ℝ) → Prop
  | one : Listed fun _ ↦ 1
  | equal (G : Forest) (i : ℕ) : nonemptyLabel G → i ≤ 4 → Listed (Neq G i)
  | promoted (G : Forest) (i : ℕ) : nonemptyLabel G → i ≤ 4 → Listed (Nge G i)
  | isLabel (G : Forest) : G ∈ labels → Listed fun T ↦ ind (T.mirror = G)
  | reaches (G : Forest) : G ∈ labels → Listed fun T ↦ ind (Promotes T.mirror G)

theorem Listed.range {X : Forest → ℝ} (h : Listed X) (T : Forest) :
    0 ≤ X T ∧ X T ≤ 1 + (rootForests T).length := by
  have k : (0 : ℝ) ≤ (rootForests T).length := Nat.cast_nonneg _
  have count (P : Forest → Prop) (i : ℕ) :
      0 ≤ rootCount P i .nil T.mirror ∧
        rootCount P i .nil T.mirror ≤ 1 + (rootForests T).length := by
    have r := rootCount_range P i .nil T.mirror
    rw [rootForests_mirror] at r
    exact ⟨r.1,by linarith [r.2]⟩
  have event (P : Prop) : 0 ≤ ind P ∧ ind P ≤ 1 + (rootForests T).length :=
    ⟨(ind_range P).1,by linarith [(ind_range P).2]⟩
  cases h with
  | one => exact ⟨zero_le_one,by linarith⟩
  | equal G i => exact count _ i
  | promoted G i => exact count _ i
  | isLabel G => exact event _
  | reaches G => exact event _

/-- Lemma 23. For each listed function 𝐗 the series A_𝐗(1) converges at t = τ, and the function
y ↦ A_𝐗(1), taken at t = θ(y), has the left derivative 0 at y₀. -/
theorem lemma23 {X : Forest → ℝ} (h : Listed X) :
    Summable (pairTerm τ X (fun _ ↦ 1)) ∧
      (∀ y ∈ Ioo 0 y₀, Summable (pairTerm (θ y) X (fun _ ↦ 1))) ∧
      HasDerivWithinAt (fun y ↦ A (θ y) X (fun _ ↦ 1)) 0 (Iio y₀) y₀ :=
  have f := flat_constant h.range
  ⟨f.1 y₀ (right_mem_Ioc.mpr y₀_pos),fun y hy ↦ f.1 y (Ioo_subset_Ioc_self hy),f.2⟩

/-- info: 'PaperLower.flat_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms flat_constant
/-- info: 'PaperLower.lemma23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lemma23

end
end PaperLower
