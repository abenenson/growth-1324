module

public import Growth1324.Lower.TreeCoefficients.Column
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

namespace Growth1324.Lower.TreeCoefficients
open TreeGaps RoundedParents Finset Filter Topology
open scoped Classical
noncomputable section

def bounded (n : ℕ) := (forests n).filter (fun F => size F ≤ n)
def alphabet (n : ℕ) := (bounded n).image node

theorem bounded_iff {n : ℕ} {F : Forest} : F ∈ bounded n ↔ size F ≤ n :=
  mem_filter.trans ⟨And.right, fun h => ⟨mem_forests h,h⟩⟩

theorem growing : Monotone alphabet :=
  fun _ _ h => image_mono node fun _ hf => bounded_iff.mpr ((bounded_iff.mp hf).trans h)

theorem exhaust (a : Tree) : ∀ᶠ n in atTop, a ∈ alphabet n := by
  obtain ⟨F,rfl⟩ := children a
  exact (eventually_ge_atTop (size F)).mono fun _ h =>
    mem_image.mpr ⟨F,bounded_iff.mpr h,rfl⟩

def contribution (p : ℝ) (D A F : Forest) :=
  DecoratedStacks.B p [node F] * (count true F A : ℝ) * count false F D

theorem finite_entry {m : ℕ} (hm : 2 ≤ m) (n : ℕ) (r : ℝ) (D A : Forest) :
    AlignedTransfer.T (trees hm (alphabet n)) r (node D) (node A) =
      ∑ F ∈ bounded n, contribution r D A F := by
  let f := fun a : Tree => contribution r D A (MaskedJoins.children a)
  have h : (∑ a ∈ alphabet n, f a) = ∑ F ∈ bounded n, contribution r D A F := by
    rw [alphabet, sum_image node_inj.injOn]
    simp only [f, node_eq, MaskedJoins.children_node]
  rw [← h, sum_subtype (alphabet n) (p := fun a => a ∈ alphabet n) (fun _ => Iff.rfl) f]
  unfold AlignedTransfer.T
  change (∑' a : alphabet n, DecoratedStacks.B r [a.val] *
    (Nat.card (AlignedTransfer.Pick (trees hm (alphabet n)) true a (node A)) : ℝ) *
    Nat.card (AlignedTransfer.Pick (trees hm (alphabet n)) false a (node D))) = _
  rw [tsum_fintype]
  refine sum_congr rfl ?_
  rintro ⟨a,ha⟩ _
  obtain ⟨F,rfl⟩ := children a
  rw [pick_count hm ha true A, pick_count hm ha false D]
  unfold f contribution count
  simp only [node_eq, MaskedJoins.children_node]

theorem contribution_mono {p r : ℝ} (hr : 0 < r) (le : r ≤ p) (hq : p < 1)
    (D A F : Forest) : 0 ≤ contribution r D A F ∧ contribution r D A F ≤ contribution p D A F := by
  unfold contribution
  have hb := (DecoratedStacks.B_pos hr (le.trans_lt hq) [node F]).le
  refine ⟨by positivity, mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)⟩
  unfold DecoratedStacks.B
  have h : 0 < 1-p := by linarith
  exact div_le_div₀ (by have := hr.trans_le le; positivity)
    (pow_le_pow_left₀ hr.le le _) (by positivity)
    (pow_le_pow_left₀ h.le (sub_le_sub_left le _) _)

theorem tendsto_entry {p : ℝ} {r : ℕ → ℝ} (hp : 0 < p) (hq : p < 1/2)
    (pos : ∀ n, 0 < r n) (lt : ∀ n, r n < p) (rad : Tendsto r atTop (𝓝 p))
    (D A : Forest) :
    Tendsto (fun n => ∑ F ∈ bounded n, contribution (r n) D A F) atTop (𝓝 (T p D A)) := by
  have hs : HasSum (contribution p D A) (T p D A) := sum_tree hp hq D A
  let f := fun n F => if F ∈ bounded n then contribution (r n) D A F else 0
  have hq' : p < 1 := by linarith
  have lim (F : Forest) : Tendsto (fun n => f n F) atTop (𝓝 (contribution p D A F)) := by
    have h : Tendsto (fun n => contribution (r n) D A F) atTop (𝓝 (contribution p D A F)) := by
      unfold contribution DecoratedStacks.B
      exact (((rad.pow _).div ((tendsto_const_nhds.sub rad).pow _)
        (pow_ne_zero _ (sub_ne_zero.mpr hq'.ne'))).mul_const _).mul_const _
    exact h.congr' ((eventually_ge_atTop (size F)).mono fun n hn =>
      (ite_eq_left (bounded_iff.mpr hn)).symm)
  have bound (n : ℕ) (F : Forest) : ‖f n F‖ ≤ contribution p D A F := by
    obtain ⟨a,b⟩ := contribution_mono (pos n) (lt n).le hq' D A F
    rw [Real.norm_eq_abs]
    unfold f
    split
    · rwa [abs_of_nonneg a]
    · rw [abs_zero]; exact a.trans b
  rw [← hs.tsum_eq]
  refine (tendsto_tsum_of_dominated_convergence hs.summable lim
    (Eventually.of_forall bound)).congr ?_
  intro n
  rw [tsum_eq_sum (s := bounded n) (fun i hi => ite_eq_right hi)]
  exact sum_congr rfl fun i hi => ite_eq_left hi

end
end Growth1324.Lower.TreeCoefficients
