module

public import Growth1324.Lower.ProductRows.Sheet
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Sums of monomials

A form is a list of monomials in the addresses of a sheet. `Form.Within` compares the multiplicities of two
forms, monomial by monomial. At nonnegative values this gives an inequality between the values of the forms.
-/

namespace Growth1324.Lower.TreeCoefficients
open ProductRows
open scoped Classical
noncomputable section

/-- A sum of monomials: multiplicity, exponent of h, addresses other than zero. The empty list claims nothing. -/
abbrev Form := List (ℕ × ℤ × List ℕ)

namespace Form

def value (h : ℝ) (y : ℕ → ℝ) (f : Form) : ℝ := (f.map fun q => (q.1 : ℝ) * h ^ q.2.1 * (q.2.2.map y).prod).sum
def count (f : Form) (e : ℤ) (s : Multiset ℕ) : ℕ :=
  (f.map fun q => if q.2.1 = e ∧ (q.2.2 : Multiset ℕ) = s then q.1 else 0).sum
def Within (f g : Form) : Prop := ∀ e s, f.count e s ≤ g.count e s
def times (f g : Form) : Form := f.flatMap fun q => g.map fun r => (q.1 * r.1, q.2.1 + r.2.1, q.2.2 ++ r.2.2)
def pow (e : ℤ) : Form := [(1, e, [])]
def ofRow (r : Row) : Form := r.terms.map fun t => (t.mult, t.exp, [r.factor, t.left, t.right].filter (· ≠ 0))

variable {f g : Form} {h : ℝ} {y : ℕ → ℝ}

theorem value_nil : value h y [] = 0 := rfl

theorem value_cons (q : ℕ × ℤ × List ℕ) (f : Form) :
    value h y (q :: f) = (q.1 : ℝ) * h ^ q.2.1 * (q.2.2.map y).prod + value h y f := by
  simp only [value, List.map_cons, List.sum_cons]

theorem value_append (f g : Form) : value h y (f ++ g) = value h y f + value h y g := by
  simp only [value, List.map_append, List.sum_append]

theorem value_one (m : ℕ) (e : ℤ) (l : List ℕ) : value h y [(m, e, l)] = (m : ℝ) * h ^ e * (l.map y).prod := by
  rw [value_cons, value_nil, add_zero]

theorem value_pow (e : ℤ) : value h y (pow e) = h ^ e := by simp [pow, value_one]

theorem value_flatMap {α : Type*} (l : List α) (F : α → Form) :
    value h y (l.flatMap F) = (l.map fun i => value h y (F i)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons, value_append, ih, List.map_cons, List.sum_cons]

theorem value_shift (hh : 0 < h) (q : ℕ × ℤ × List ℕ) (g : Form) :
    value h y (g.map fun r => (q.1 * r.1, q.2.1 + r.2.1, q.2.2 ++ r.2.2)) =
      (q.1 : ℝ) * h ^ q.2.1 * (q.2.2.map y).prod * value h y g := by
  induction g with
  | nil => simp [value_nil]
  | cons r g ih =>
    rw [List.map_cons, value_cons, ih, value_cons]
    simp only [Nat.cast_mul, zpow_add₀ hh.ne', List.map_append, List.prod_append]
    ring

theorem value_times (hh : 0 < h) (f g : Form) : value h y (times f g) = value h y f * value h y g := by
  induction f with
  | nil => simp [times, value_nil]
  | cons q f ih =>
    change value h y ((g.map fun r => (q.1 * r.1, q.2.1 + r.2.1, q.2.2 ++ r.2.2)) ++ times f g) = _
    rw [value_append, value_shift hh, ih, value_cons]
    ring

theorem value_nonneg (hh : 0 < h) (hy : ∀ a, 0 ≤ y a) (f : Form) : 0 ≤ value h y f := by
  refine List.sum_nonneg fun x m => ?_
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp m
  refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg hh.le _)) (List.prod_nonneg fun z k => ?_)
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp k
  exact hy a

/-- The exponent and the addresses of a monomial, without their order. -/
def key (q : ℕ × ℤ × List ℕ) : ℤ × Multiset ℕ := (q.2.1, (q.2.2 : Multiset ℕ))

/-- The value is a sum over any finite set that contains the monomials of the form. -/
theorem value_keys (f : Form) (K : Finset (ℤ × Multiset ℕ)) (sub : ∀ q ∈ f, key q ∈ K) :
    value h y f = ∑ k ∈ K, (f.count k.1 k.2 : ℝ) * (h ^ k.1 * (k.2.map y).prod) := by
  induction f with
  | nil => simp [value_nil, count]
  | cons q f ih =>
    have split (k : ℤ × Multiset ℕ) : (count (q :: f) k.1 k.2 : ℝ) * (h ^ k.1 * (k.2.map y).prod) =
        (if key q = k then (q.1 : ℝ) * (h ^ k.1 * (k.2.map y).prod) else 0) +
          (count f k.1 k.2 : ℝ) * (h ^ k.1 * (k.2.map y).prod) := by
      have e : (q.2.1 = k.1 ∧ (q.2.2 : Multiset ℕ) = k.2) ↔ key q = k := by simp [key, Prod.ext_iff]
      simp only [count, List.map_cons, List.sum_cons, e, Nat.cast_add]
      split <;> simp [add_mul]
    rw [value_cons, ih fun r m => sub r (List.mem_cons_of_mem _ m), Finset.sum_congr rfl fun k _ => split k,
      Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (sub q List.mem_cons_self)]
    simp [key, mul_assoc]

/-- If one form is contained in another, its value is not larger. -/
theorem within_value (f g : Form) (h : ℝ) (y : ℕ → ℝ) (hh : 0 < h) (hy : ∀ a, 0 ≤ y a) (sub : f.Within g) :
    f.value h y ≤ g.value h y := by
  let K := (f.map key ++ g.map key).toFinset
  rw [value_keys f K fun q m => List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem m)),
    value_keys g K fun q m => List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem m))]
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (by exact_mod_cast sub k.1 k.2) ?_
  refine mul_nonneg (zpow_nonneg hh.le _) (Multiset.prod_nonneg fun z m => ?_)
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp m
  exact hy a

/-- Leaving out the address zero does not change a product, because its value is one. -/
theorem prod_filter (one : y 0 = 1) (l : List ℕ) : ((l.filter (· ≠ 0)).map y).prod = (l.map y).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases e : a = 0
    · simpa [e, one] using ih
    · simpa [e] using congrArg (y a * ·) ih

/-- The form of a row has the value of the row. -/
theorem value_ofRow (one : y 0 = 1) (r : Row) :
    value h y (ofRow r) = y r.factor * (r.terms.map fun t => (t.mult : ℝ) * h ^ t.exp * y t.left * y t.right).sum := by
  rw [value, ofRow, List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  simp only [Function.comp_apply, prod_filter one, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  ring

/-- A monomial that counts is one of the list. -/
theorem mem_of_count {f : Form} {e : ℤ} {s : Multiset ℕ} (pos : 0 < f.count e s) :
    ∃ q ∈ f, 0 < q.1 ∧ q.2.1 = e ∧ (q.2.2 : Multiset ℕ) = s := by
  by_contra no
  push Not at no
  refine pos.ne' (List.sum_eq_zero fun x m => ?_)
  obtain ⟨q, k, rfl⟩ := List.mem_map.mp m
  split
  · rename_i c
    by_contra n
    exact no q k (Nat.pos_of_ne_zero n) c.1 c.2
  · rfl

theorem count_pos {f : Form} {q : ℕ × ℤ × List ℕ} (m : q ∈ f) (pos : 0 < q.1) : 0 < f.count q.2.1 q.2.2 := by
  refine pos.trans_le (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨q, m, ?_⟩))
  simp

end Form
end
end Growth1324.Lower.TreeCoefficients

open Growth1324.Lower.TreeCoefficients
