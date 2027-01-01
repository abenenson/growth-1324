module

public import Growth1324.Lower.ProductRows.Check
public import Growth1324.Lower.ProductRows.Packed
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# What the tests compute

`shares` lists the products of a row with their payments and allowances, and `entries` lists the
payments by address. The packed sum of a part is the packed sum of these entries, with each address
replaced by its account.
-/

namespace Growth1324.Lower.ProductRows

theorem field_eq (w x i : ℕ) : field w x i = x >>> (w * i) % 2 ^ w :=
  Nat.and_two_pow_sub_one_eq_mod _ _

theorem packed_cons (w : ℕ) (q : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    packed w (q :: l) = q.2 <<< (w * q.1) + packed w l := by simp [packed]

namespace Table

theorem add_eq (f : ℕ → ℕ) (l : List ℕ) : add f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl

theorem every_iff (f : ℕ → Bool) (l : List ℕ) : every f l = true ↔ ∀ x ∈ l, f x = true := by
  induction l with
  | nil => simp [every]
  | cons x l ih =>
    have e : every f (x :: l) = (f x && every f l) := rfl
    rw [e, Bool.and_eq_true, ih]
    simp

theorem addRows_eq (f : ℕ → ℕ → ℕ) (l : List ℕ) (v : ℕ) :
    addRows f l v = ((l.zipIdx v).map fun q => f q.2 q.1).sum := by
  induction l generalizing v with
  | nil => rfl
  | cons r l ih => rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ← ih]; rfl

variable (d : Table)

theorem valuesTest_iff (l : List ℕ) (v : ℕ) :
    d.valuesTest l v = true ↔ ∀ i r, l[i]? = some r → d.valueTest (v + i) r = true := by
  induction l generalizing v with
  | nil => simp [valuesTest]
  | cons r l ih =>
    have e : d.valuesTest (r :: l) v = (d.valueTest v r && d.valuesTest l (v + 1)) := rfl
    rw [e, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨a, b⟩ i s h
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; exact h ▸ a
      | succ i => rw [show v + (i + 1) = v + 1 + i by omega]; exact b i s (by simpa using h)
    · intro h
      refine ⟨h 0 r rfl, fun i s e => ?_⟩
      rw [show v + 1 + i = v + (i + 1) by omega]
      exact h (i + 1) s (by simpa using e)

theorem total_eq (r : ℕ) : d.total r = ((products r).map d.weight).sum := by
  rw [products, List.map_cons, List.sum_cons, ← add_eq]; rfl

/-- The facts behind the test of a value. -/
theorem value_facts {v r : ℕ} (h : d.valueTest v r = true) :
    0 < d.value v ∧ 0 < d.weight (head r) ∧ factor r < v ∧
      (∀ x ∈ products r, left x < v ∧ right x < v) ∧
      d.value v * (2 ^ 36) ^ 3 ≤ d.value (factor r) * d.total r := by
  simp only [valueTest, Bool.and_eq_true, Nat.ble_eq, every_iff] at h
  obtain ⟨a, b, c, e, f⟩ := h
  refine ⟨a, b, c, e, ?_⟩
  rw [← pow_mul]
  exact (Nat.shiftLeft_eq (d.value v) 108).symm.trans_le f

/-- Every product with its payment and its allowance. -/
noncomputable def shares (p r : ℕ) : List (ℕ × ℕ × ℕ) :=
  (head r, d.rest p r, d.allowance p r) :: (tail r).map fun x => (x, d.part p r x, 0)

theorem shares_products (p r : ℕ) : (d.shares p r).map Prod.fst = products r := by
  simp [shares, products, Function.comp_def]

theorem shares_allowance (p r : ℕ) : ((d.shares p r).map fun q => q.2.2).sum = d.allowance p r := by
  simp [shares, Function.comp_def]

theorem parts_le (p r : ℕ) : add (d.part p r) (tail r) ≤ p := by
  rcases Nat.eq_zero_or_pos (d.total r) with z | pos
  · rw [add_eq, show d.part p r = fun _ => 0 from funext fun x => by
      unfold part; rw [z]; exact Nat.div_zero _]
    simp
  · refine Nat.le_of_mul_le_mul_right ?_ pos
    calc
      _ ≤ p * add d.weight (tail r) := by
        rw [add_eq, add_eq]
        induction tail r with
        | nil => simp
        | cons x l ih =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
          exact Nat.add_le_add (Nat.div_mul_le_self _ _) ih
      _ ≤ p * d.total r := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem shares_sum (p r : ℕ) : ((d.shares p r).map fun q => q.2.1).sum = p := by
  have h : ((d.shares p r).map fun q => q.2.1).sum =
      p - add (d.part p r) (tail r) + add (d.part p r) (tail r) := by
    rw [add_eq (d.part p r)]
    simp only [shares, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    rw [← add_eq]; rfl
  rw [h, Nat.sub_add_cancel (d.parts_le p r)]

theorem shares_bound {p r : ℕ} (h : 0 < d.weight (head r)) :
    ∀ q ∈ d.shares p r, q.2.1 * d.total r ≤ (p + q.2.2) * d.weight q.1 := by
  intro q m
  rcases List.mem_cons.mp m with rfl | m
  · have lt : d.rest p r * d.total r < (d.rest p r * d.total r / d.weight (head r) + 1) * d.weight (head r) := by
      rw [Nat.mul_comm (_ + 1)]
      exact Nat.lt_mul_div_succ _ h
    refine lt.le.trans (Nat.mul_le_mul_right _ ?_)
    change _ ≤ p + (d.rest p r * d.total r / d.weight (head r) + 1 - p)
    omega
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp m
    exact Nat.div_mul_le_self _ _

/-- The two payments of a product. -/
def both (q : ℕ × ℕ × ℕ) : List (ℕ × ℕ) := [(left q.1, q.2.1), (right q.1, q.2.1)]

/-- The payments of a row by address. -/
noncomputable def entries (p r : ℕ) : List (ℕ × ℕ) := (factor r, p) :: (d.shares p r).flatMap both

/-- The packed sum of a list by address. -/
noncomputable def posted (l : List (ℕ × ℕ)) : ℕ := packed 52 (l.map fun q => (d.account q.1, q.2))

theorem posted_cons (q : ℕ × ℕ) (l : List (ℕ × ℕ)) : d.posted (q :: l) = d.post q.1 q.2 + d.posted l := by
  rw [posted, List.map_cons, packed_cons]; rfl

theorem posted_append (l r : List (ℕ × ℕ)) : d.posted (l ++ r) = d.posted l + d.posted r := by
  rw [posted, List.map_append, packed_append]; rfl

theorem posted_both (q : ℕ × ℕ × ℕ) : d.posted (both q) = d.postBoth q.1 q.2.1 := by
  rw [both, posted_cons, posted_cons]; rfl

theorem payments_eq (p r : ℕ) : d.payments p r = d.posted (d.entries p r) := by
  have side (l : List ℕ) : add (fun x => d.postBoth x (d.part p r x)) l =
      d.posted ((l.map fun x => (x, d.part p r x, 0)).flatMap both) := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.map_cons, List.flatMap_cons, posted_append, posted_both, ← ih]; rfl
  rw [entries, shares, posted_cons, List.flatMap_cons, posted_append, posted_both, ← side]; rfl

theorem entries_total (p r : ℕ) : ((d.entries p r).map Prod.snd).sum = 3 * p := by
  have h (l : List (ℕ × ℕ × ℕ)) : ((l.flatMap both).map Prod.snd).sum = 2 * (l.map fun q => q.2.1).sum := by
    induction l with
    | nil => rfl
    | cons q l ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
      simp only [both, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
  rw [entries, List.map_cons, List.sum_cons, h, shares_sum]
  omega

/-- The payments of all rows of a list that begins at the address v. -/
noncomputable def allEntries (l : List ℕ) (v : ℕ) : List (ℕ × ℕ) :=
  (l.zipIdx v).flatMap fun q => d.entries (d.load q.2) q.1

theorem allEntries_append (l r : List ℕ) (v : ℕ) :
    d.allEntries (l ++ r) v = d.allEntries l v ++ d.allEntries r (v + l.length) := by
  rw [allEntries, List.zipIdx_append, List.flatMap_append]; rfl

theorem addRows_payments (l : List ℕ) (v : ℕ) :
    addRows (fun a r => d.payments (d.load a) r) l v = d.posted (d.allEntries l v) := by
  rw [addRows_eq, allEntries]
  induction l.zipIdx v with
  | nil => rfl
  | cons q l ih => rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, posted_append, payments_eq]

theorem allEntries_total (l : List ℕ) (v : ℕ) :
    ((d.allEntries l v).map Prod.snd).sum = 3 * addRows (fun a _ => d.load a) l v := by
  rw [addRows_eq, allEntries]
  induction l.zipIdx v with
  | nil => rfl
  | cons q l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, entries_total, List.map_cons, List.sum_cons]
    omega

end Table
end Growth1324.Lower.ProductRows

open Growth1324.Lower.ProductRows
