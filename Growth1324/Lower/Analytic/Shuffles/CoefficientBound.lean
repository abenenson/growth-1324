module

public import Growth1324.Lower.Analytic.Shuffles.LastBlueRoot
public import Growth1324.Lower.Analytic.Reference.ChildPriceSeries

/-! # Actual shuffle coefficients and a recoverable suffix bound

Each input acts on a single degree, hence on a finite support. The red
append equation `layer_succ` is exact. `suffix_bound` pays for *all* cuts
at once, including the empty suffix, by a single extra vertex.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Checker.Direct.Cuts Forest Finset Weights
noncomputable section

/-- Red coefficients at a fixed blue forest and red size. -/
def row (N : Forest → Forest → ℕ) (B : Forest) (n : ℕ) : Input :=
  ∑ R ∈ degree n, (mass R * N B R) • start R

theorem row_apply (N : Forest → Forest → ℕ) (B : Forest) (n : ℕ) (M : Obs) :
    row N B n M = ∑ R ∈ degree n, mass R * N B R * M R := by
  simp [row, LinearMap.sum_apply, start]

theorem row_pos (N : Forest → Forest → ℕ) (B : Forest) (n : ℕ) :
    Positive (row N B n) := by
  intro M h
  rw [row_apply]
  exact sum_nonneg fun R _ ↦ mul_nonneg
    (mul_nonneg (mass_pos _).le (Nat.cast_nonneg _)) (h _)

/-- Sum both sizes at a fixed total number of vertices. -/
def layerOf (N : Forest → Forest → ℕ) (n : ℕ) : Input :=
  ∑ i ∈ range (n + 1), ∑ B ∈ degree i, mass B.mirror • row N B (n - i)

theorem layer_apply (N : Forest → Forest → ℕ) (n : ℕ) (M : Obs) :
    layerOf N n M =
      ∑ i ∈ range (n + 1), ∑ B ∈ degree i, mass B.mirror * row N B (n - i) M := by
  simp [layerOf, LinearMap.sum_apply]

theorem layer_pos (N : Forest → Forest → ℕ) (n : ℕ) : Positive (layerOf N n) := by
  intro M h
  rw [layer_apply]
  exact sum_nonneg fun i _ ↦ sum_nonneg fun B _ ↦
    mul_nonneg (mass_pos _).le (row_pos N B (n - i) M h)

theorem row_succ (B : Forest) (n : ℕ) (M : Obs) :
    row allCount B (n+1) M = row blueCount B (n+1) M +
      row allCount B n (chosen.step 1 M) := by
  rw [row_apply, row_apply, row_apply, ← enumerate, ← enumerate]
  unfold choices
  rw [sum_sigma, sum_sigma, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  change _ = _ + mass p * allCount B p * (1 * chosen.insert p M)
  rw [one_mul, Weights.insert, cuts_sum, ← List.sum_toFinset _ (split_nodup p),
    mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨a,b⟩ hab
  have h := (split_iff p a b).mp (List.mem_toFinset.mp hab)
  subst p
  simp only [red_count, Nat.cast_add, mass_grow]
  unfold grow
  ring

theorem row_zero (B : Forest) (M : Obs) :
    row allCount B 0 M = row blueCount B 0 M := by
  simp [row_apply, zero_degree, all_empty, blue_empty]

/-- The old red suffix can be arbitrarily long, including every old root. -/
theorem layer_succ (n : ℕ) (M : Obs) :
    layerOf allCount (n+1) M = layerOf blueCount (n+1) M +
      layerOf allCount n (chosen.step 1 M) := by
  rw [layer_apply, layer_apply, layer_apply, sum_range_succ, sum_range_succ _ (n+1),
    Nat.sub_self, add_right_comm _ _ (∑ i ∈ range (n+1), ∑ B ∈ degree i,
      mass B.mirror * row allCount B (n-i) (chosen.step 1 M))]
  simp only [row_zero]
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [← sum_add_distrib, show n+1-i = n-i+1 by rw [mem_range] at hi; omega]
  apply sum_congr rfl
  intro B _
  rw [row_succ, mul_add]

/-- Number of suffix choices, with both end cuts. -/
def cutCount (R : Forest) : ℝ := (splits R).length

theorem step_bound (R : Forest) : cutCount R ≤ 2 * chosen.step 1 (fun _ ↦ 1) R := by
  change cutCount R ≤ 2 * (1 * chosen.insert R (fun _ ↦ 1))
  rw [one_mul, Weights.insert, cuts_sum, ← List.sum_toFinset _ (split_nodup R), mul_sum]
  calc
    _ = ∑ _u ∈ (splits R).toFinset, (1 : ℝ) := by
      simp [cutCount, List.toFinset_card_of_nodup (split_nodup R)]
    _ ≤ _ := by
      apply sum_le_sum
      intro u _
      linarith [(price_range u.2).1]

/-- Count each eligible root separately. A bound by one per forest
would already fail on two isolated leaves. -/
theorem suffix_bound (n : ℕ) (M : Obs) (h : ∀ R, M R ≤ cutCount R) :
    layerOf allCount n M ≤ 2 * layerOf allCount (n+1) (fun _ ↦ 1) := by
  have v := layer_pos allCount n
    ((2 : ℝ) • chosen.step 1 (fun _ ↦ 1) - M)
    (fun R ↦ sub_nonneg.mpr ((h R).trans (step_bound R)))
  rw [map_sub, map_smul, smul_eq_mul] at v
  rw [layer_succ]
  linarith [layer_pos blueCount (n+1) (fun _ ↦ 1) (fun _ ↦ zero_le_one)]

/-- Both stored forests in the original paired convention. -/
def pairs (n : ℕ) : Finset Pair :=
  ((layer (n+1)) ×ˢ (layer (n+1))).filter fun p ↦ size p = n

theorem mem_pairs (n : ℕ) (p : Pair) : p ∈ pairs n ↔ size p = n := by
  rw [pairs, mem_filter, mem_product, mem_layer, mem_layer, size]
  omega

/-- The finite red row sum is the physical coefficient with its observed red forest. -/
theorem pair_sum (n : ℕ) (M : Obs) :
    ∑ p ∈ pairs n, reference p * M p.2.mirror = layerOf allCount n M := by
  have top : ∀ p ∈ pairs n, nodes p.1 ∈ range (n+1) := by
    intro p hp
    rw [mem_pairs, size] at hp
    rw [mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to (g := fun p ↦ nodes p.1) top, layer_apply]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  simp only [row_apply, mul_sum]
  rw [← sum_product']
  refine sum_bij (fun p _ ↦ (p.1, p.2.mirror)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_pairs, size] at hp
    simp only [mem_product, degree_iff, nodes_mirror]
    omega
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ eq
    exact Prod.ext (Prod.mk.inj eq).1
      (by simpa using congrArg Forest.mirror (Prod.mk.inj eq).2)
  · rintro ⟨a,b⟩ hab
    simp only [mem_product, degree_iff] at hab
    refine ⟨(a,b.mirror), ?_, by simp⟩
    simp only [mem_filter, mem_pairs, size, nodes_mirror]
    omega
  rintro ⟨a,b⟩ _
  simp only [reference, allCount_eq, mirror_mirror]
  ring

/-- A statistic of the first forest can be charged after reflection. -/
theorem reflected_layer (n : ℕ) (M : Obs) :
    ∑ p ∈ pairs n, reference p * M p.1 =
      layerOf allCount n (fun R ↦ M R.mirror) := by
  rw [← pair_sum]
  refine sum_bij (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
  · simp [mem_pairs, size_swap]
  · intro p _ q _ h
    simpa using congrArg Prod.swap h
  · intro p hp
    exact ⟨p.swap, by simpa [mem_pairs, size_swap] using hp, Prod.swap_swap p⟩
  intro p _
  simp [reference_swap]

/-- The actual zero-marker coefficient, with a mark on the blue forest. -/
def observed (M : Obs) (n : ℕ) := ∑ p ∈ pairs n, reference p * M p.1

def totalCoeff (n : ℕ) := observed (fun _ ↦ 1) n

theorem cutCount_node (c f : Forest) :
    cutCount (node c f) = cutCount f + 1 := by
  simp [cutCount, splits]

theorem cutCount_one (f : Forest) : 1 ≤ cutCount f := by
  cases f with
  | nil => simp [cutCount, splits]
  | node c f =>
    rw [cutCount_node]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem cutCount_join (f g : Forest) :
    cutCount (f.join g) + 1 = cutCount f + cutCount g := by
  induction f with
  | nil => simp [cutCount, splits, join, add_comm]
  | node c f _ ih => rw [join, cutCount_node, cutCount_node]; linarith

theorem cutCount_mirror (f : Forest) : cutCount f.mirror = cutCount f := by
  induction f with
  | nil => rfl
  | node c f _ ih =>
    rw [Forest.mirror, cutCount_node]
    have e := cutCount_join f.mirror (node c.mirror nil)
    rw [cutCount_node, ih, show cutCount nil = 1 by simp [cutCount, splits]] at e
    linarith

/-- A single added vertex encodes any one of the eligible roots,
even when the final red run has already grouped some earlier roots. -/
theorem observed_bound (M : Obs) (h : ∀ f, M f ∈ Set.Icc 0 (cutCount f)) (n : ℕ) :
    observed M n ∈ Set.Icc 0 (2 * totalCoeff (n+1)) := by
  constructor
  · exact sum_nonneg fun p _ ↦ mul_nonneg (reference_nn p) (h p.1).1
  rw [totalCoeff, observed, observed, reflected_layer, reflected_layer (n+1) (fun _ ↦ 1)]
  exact suffix_bound n _ fun R ↦ (h R.mirror).2.trans_eq (cutCount_mirror R)

theorem censor_range (u f : Forest) :
    Rates.censored u f ∈ Set.Icc 0 1 ∧ (nodes f < nodes u → Rates.censored u f = 0) := by
  by_cases e : f = nil
  · simp [Rates.censored, e]
  obtain ⟨h,k⟩ := censor_range u (promote f)
  have l := promote_lt e
  rw [Rates.censored, dite_eq_right e]
  by_cases h' : u = f
  · subst u
    simp [k l]
  rw [ite_eq_right h', zero_add]
  exact ⟨h, fun lt ↦ k (l.trans lt)⟩
termination_by nodes f
decreasing_by exact promote_lt e

/-- Exact or censored test on a blue root list, with the label in red order. -/
def uEvent (cens : Bool) (u f : Forest) :=
  if cens then Rates.censored u f.mirror else Rates.exactMark u f.mirror

/-- Count all eligible distinguished roots, applying the list test to
their following siblings. The depth predicate includes equality. -/
def vEvent (cens : Bool) (u : Forest) (d : ℕ) : Obs
  | nil => 0
  | node c f =>
    (if d ≤ lastDepth c then uEvent cens u f else 0) + vEvent cens u d f

theorem u_range (cens : Bool) (u f : Forest) : uEvent cens u f ∈ Set.Icc 0 1 := by
  rw [uEvent]
  split
  · exact (censor_range _ _).1
  unfold Rates.exactMark
  split <;> simp

theorem v_range (cens : Bool) (u : Forest) (d : ℕ) (f : Forest) :
    vEvent cens u d f ∈ Set.Icc 0 (cutCount f) := by
  induction f with
  | nil => simp [vEvent, cutCount, splits]
  | node c f _ ih =>
    rw [vEvent, cutCount_node]
    have h := u_range cens u f
    rw [Set.mem_Icc] at h ih ⊢
    split <;> constructor <;> linarith

theorem u_bound (cens : Bool) (u : Forest) (n : ℕ) :
    observed (uEvent cens u) n ∈ Set.Icc 0 (2 * totalCoeff (n+1)) := by
  apply observed_bound
  exact fun f ↦ ⟨(u_range cens u f).1, (u_range cens u f).2.trans (cutCount_one f)⟩

theorem v_bound (cens : Bool) (u : Forest) (d n : ℕ) :
    observed (vEvent cens u d) n ∈ Set.Icc 0 (2 * totalCoeff (n+1)) := by
  exact observed_bound _ (v_range cens u d) n

/-- The censored singleton occurs twice on three leaves at depth zero. -/
theorem repeated_leaf : vEvent true leaf 0 (node nil two) = 2 := by
  norm_num [vEvent, uEvent, Rates.censored, promote, Forest.mirror, join, two, leaf]

end
end Domino.Motif.Eight
