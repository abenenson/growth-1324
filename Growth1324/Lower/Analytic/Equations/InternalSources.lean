module

public import Growth1324.Lower.Analytic.Shuffles.Convolution

/-! # Internal sources for the eight prices

`toll_sources` counts the whole child list, including every eligible
sibling at each depth. The formulas for the exceptional trees retain
the marks already present inside those trees.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Finset Real
noncomputable section

variable {m : Menu} (t : Frozen m) (b : ℝ)

def atDepth (d : ℕ) (f : Forest) :=
  (t.rates d).signed (fun u ↦ vEvent false u d f) (fun u ↦ vEvent true u d f)

theorem depth_node (d : ℕ) (c f : Forest) :
    atDepth t d (node c f) =
      (if d ≤ lastDepth c then t.bonus f.mirror d else 0) + atDepth t d f := by
  rw [t.bonus_disjoint, ← Rates.signed_eq]
  by_cases h : d ≤ lastDepth c
  · simp only [atDepth, Rates.signed, vEvent, h, ite_true, uEvent, Bool.false_eq_true,
      ite_false, add_mul, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  simp [atDepth, Rates.signed, vEvent, h]

theorem root_sources (f : Forest) :
    roots t f = ∑ d ∈ range 5, atDepth t d f := by
  induction f with
  | nil => simp [roots, atDepth, Rates.signed, vEvent]
  | node c f _ ih =>
    rw [roots, ih, t.five, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ (depth_node t _ _ _).symm

theorem toll_sources (c : Forest) :
    toll t b c = b + ∑ k, chosen.cost k * tag c k +
      ∑ d ∈ range 5, (t.rates d).disjoint (fun u ↦ vEvent false u d c)
        (fun u ↦ vEvent true u d c) := by
  rw [toll, root_sources, internal_cost, sub_eq_add_neg]
  simp only [atDepth, Rates.signed_eq]

theorem price_leaf : chosen.blue leaf = chosen.y := by
  exact chosen.blue_snoc nil nil

theorem price_twig : chosen.blue twig = chosen.c := by
  exact chosen.blue_snoc nil leaf

theorem price_two : chosen.blue two = chosen.d := by
  exact chosen.blue_snoc leaf nil

theorem mark_leaf : mark t b leaf = b := by
  simp [leaf, mark, events, blue, Forest.mirror, Weights.price, roots]

theorem mark_twig : mark t b twig = 2*b - log chosen.y := by
  change toll t b leaf + mark t b leaf + mark t b nil = _
  rw [mark_leaf, toll, price_leaf]
  have e : roots t leaf = 0 := by simp [leaf, roots, Forest.mirror, t.charge_nil]
  rw [e, show mark t b nil = 0 from rfl]
  ring

theorem mark_two : mark t b two = 2*b := by
  change toll t b nil + mark t b nil + mark t b leaf = _
  rw [mark_leaf, toll, show mark t b nil = 0 from rfl]
  simp [blue, Forest.mirror, Weights.price, roots, two_mul]

theorem mark_path : mark t b (node twig nil) = 3*b - log chosen.y - log chosen.c := by
  change toll t b twig + mark t b twig + mark t b nil = _
  rw [mark_twig, toll, price_twig]
  have e : roots t twig = 0 := by simp [twig, roots, Forest.mirror, t.charge_nil]
  rw [e, show mark t b nil = 0 from rfl]
  ring

theorem roots_two : roots t two = t.bonus leaf 0 := by
  change t.charge leaf 0 + (t.charge nil 0 + 0) = _
  rw [t.charge_nil, Frozen.charge, Frozen.pending]
  ring

theorem mark_cherry :
    mark t b (node two nil) = 3*b - log chosen.d + t.bonus leaf 0 := by
  change toll t b two + mark t b two + mark t b nil = _
  rw [mark_two, toll, price_two, roots_two, show mark t b nil = 0 from rfl]
  ring

theorem v_pair (cens : Bool) (d : ℕ) :
    vEvent cens leaf d two = if d = 0 then 1 else 0 := by
  cases d with
  | zero =>
    cases cens <;>
      norm_num [vEvent, uEvent, Rates.censored, Rates.exactMark, promote,
        Forest.mirror, join, two, leaf]
  | succ n => simp [vEvent, two, leaf, lastDepth, firstDepth, Forest.mirror]

/-- The signed supplements on the last tree and on the exact lists.
The two-leaf case includes both the last-leaf and exact-list terms. -/
theorem price_split (a c : Forest) :
    chosen.blue (grow a c) = chosen.x +
      (if c = nil then chosen.j else 0) +
      (if c = leaf then chosen.e else 0) +
      (if c = twig then chosen.h else 0) +
      (if c = two then chosen.b else 0) +
      (if c = nil ∧ a = nil then chosen.a else 0) +
      (if c = leaf ∧ a = nil then chosen.i else 0) +
      (if c = nil ∧ a = leaf then chosen.o else 0) := by
  rw [grow, blue_snoc]
  by_cases h : c = nil
  · subst c
    by_cases u : a = nil
    · subst a
      simp [kind, Weights.weight, Weights.y, two, twig, leaf]
    by_cases v : a = leaf
    · subst a
      simp [kind, Weights.weight, Weights.d, two, twig, leaf]
    simp [kind, Weights.weight, u, v,
      show nil ≠ leaf by simp [leaf], show nil ≠ twig by simp [twig],
      show nil ≠ two by simp [two]]
  by_cases u : c = leaf
  · subst c
    by_cases v : a = nil <;> simp [kind, Weights.weight, Weights.c, two, twig, leaf, v]
  by_cases v : c = twig
  · subst c
    simp [kind, Weights.weight, two, twig, leaf]
  by_cases w : c = two
  · subst c
    simp [kind, Weights.weight, two, twig, leaf]
  simp [kind, Weights.weight, h, u, v, w]

theorem mark_append (a c : Forest) :
    mark t b (grow a c) = mark t b a + mark t b (node c nil) := by
  have h : mark t b (node c nil) = toll t b c + mark t b c + 0 := rfl
  rw [mark_grow, h]
  ring

private theorem test_mul (F : Forest → ℝ) (a b : Forest) (z : ℝ) :
    (if a = b then z else 0) * F a = if a = b then z * F b else 0 := by
  split <;> simp_all

private theorem pair_mul (F : Forest → Forest → ℝ) (a b c d : Forest) (z : ℝ) :
    (if c = d ∧ a = b then z else 0) * F a c =
      if c = d ∧ a = b then z * F b d else 0 := by
  split
  · rename_i h
    rw [h.1, h.2]
  rw [zero_mul]

/-- Explicit internal sources for the signed child-list term. -/
theorem marked_price (a c : Forest) :
    chosen.blue (grow a c) * mark t b (grow a c) =
      chosen.x * mark t b (grow a c) +
      (if c = nil then chosen.j * (mark t b a + b) else 0) +
      (if c = leaf then chosen.e * (mark t b a + (2*b - log chosen.y)) else 0) +
      (if c = twig then chosen.h *
        (mark t b a + (3*b - log chosen.y - log chosen.c)) else 0) +
      (if c = two then chosen.b *
        (mark t b a + (3*b - log chosen.d + t.bonus leaf 0)) else 0) +
      (if c = nil ∧ a = nil then chosen.a * b else 0) +
      (if c = leaf ∧ a = nil then chosen.i * (2*b - log chosen.y) else 0) +
      (if c = nil ∧ a = leaf then chosen.o * (2*b) else 0) := by
  rw [price_split]
  simp only [add_mul]
  let F (a c : Forest) := mark t b (grow a c)
  rw [test_mul (F a) c nil, test_mul (F a) c leaf, test_mul (F a) c twig,
    test_mul (F a) c two, pair_mul F a nil c nil, pair_mul F a nil c leaf,
    pair_mul F a leaf c nil]
  have e : F nil nil = b := mark_leaf t b
  have l : F nil leaf = 2*b - log chosen.y := mark_twig t b
  have d : F leaf nil = 2*b := mark_two t b
  rw [e, l, d]
  simp only [F, mark_append, mark_path, mark_cherry,
    show node nil nil = leaf from rfl, show node leaf nil = twig from rfl, mark_leaf, mark_twig]

end
end Domino.Motif.Eight
