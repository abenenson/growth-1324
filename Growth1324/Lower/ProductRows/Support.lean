module

public import Growth1324.Lower.ProductRows.Sheet

@[expose] public section

/-!
# Positive values

At positive coordinates every value of an accepted sheet is positive. At a fixed address the stored value
is a lower bound for the real one.
-/

namespace Growth1324.Lower.ProductRows.Sheet
open IntegerSplit
noncomputable section
variable {n : ℕ} (T : Sheet n)

private theorem cast_sum (l : List Term) (f : Term → ℕ) (g : Term → ℝ) (c : ℝ)
    (h : ∀ t ∈ l, (f t : ℝ) / c ≤ g t) : ((l.map f).sum : ℝ) / c ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    exact add_le_add (h t List.mem_cons_self) (ih fun s m => h s (List.mem_cons_of_mem t m))

/-- The stored values are positive, so every row has a product. -/
theorem terms_ne_nil {h : ℝ} {lines : ℕ → List Line} {incoming : Fin n → ℕ} (A : T.Accepted lines incoming h)
    {i : ℕ} {r : Row} (e : T.rows[i]? = some r) : r.terms ≠ [] := by
  intro z
  have lt : i < T.rows.length := (List.getElem?_eq_some_iff.mp e).1
  have pos := Nat.mul_pos (A.positive (T.first + i) (by unfold size; omega)) (Nat.pow_pos (n := 3) A.scale)
  have := pos.trans_le (A.row i r e)
  simp [z] at this

theorem dot_supported (h : ℝ) (lines : ℕ → List Line) (incoming : Fin n → ℕ) (u : Fin n → ℝ)
    (A : T.Accepted lines incoming h) (hu : ∀ j, 0 < u j) :
    ∀ a < T.size, 0 < T.value h u a ∧ (T.Fixed a → (T.z a : ℝ) / T.scale ≤ T.value h u a) := by
  obtain ⟨v0, v1, v2, v3⟩ := T.value_spec h u A.linked
  have hs : (0 : ℝ) < T.scale := by exact_mod_cast A.scale
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro lt
  rcases Nat.eq_zero_or_pos a with rfl | pos
  · rw [v0, A.one, div_self hs.ne']
    exact ⟨one_pos, fun _ => le_rfl⟩
  by_cases h1 : a ≤ n
  · have e := v1 ⟨a - 1, by omega⟩
    rw [show 1 + (a - 1) = a by omega] at e
    rw [e]
    exact ⟨hu _, fun f => by rcases f with rfl | f <;> omega⟩
  by_cases h2 : a < T.first
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show 1 + n ≤ a by omega)
    have li : i < T.constants.length := by unfold first at h2; omega
    have e := List.getElem?_eq_getElem li
    rw [v2 i _ e, A.constants i _ e]
    refine ⟨div_pos ?_ hs, fun _ => le_rfl⟩
    rw [← A.constants i _ e]
    exact_mod_cast A.positive _ lt
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h2)
  have li : i < T.rows.length := by unfold size at lt; omega
  have e := List.getElem?_eq_getElem li
  set r := T.rows[i]
  obtain ⟨hf, ht⟩ := A.linked i r e
  have fpos := ih r.factor hf (hf.trans lt)
  have tpos (t : Term) (m : t ∈ r.terms) :
      0 < (t.mult : ℝ) * h ^ t.exp * T.value h u t.left * T.value h u t.right := by
    obtain ⟨m0, l0, r0⟩ := ht t m
    have m1 : (0 : ℝ) < t.mult := by exact_mod_cast m0
    exact mul_pos (mul_pos (mul_pos m1 (zpow_pos A.price _)) (ih _ l0 (l0.trans lt)).1)
      (ih _ r0 (r0.trans lt)).1
  rw [v3 i r e]
  refine ⟨mul_pos fpos.1 (List.sum_pos _ ?_ ?_), fun f => ?_⟩
  · simpa using tpos
  · simpa using T.terms_ne_nil A e
  have fi : i < T.fixed := by rcases f with f | f <;> omega
  obtain ⟨xf, xt⟩ := A.fixed i r e fi
  have row : (T.z (T.first + i) : ℝ) * T.scale ^ 3 ≤ T.z r.factor * (r.terms.map T.amount).sum := by
    exact_mod_cast A.row i r e
  have sum := cast_sum r.terms T.amount
    (fun t => (t.mult : ℝ) * h ^ t.exp * T.value h u t.left * T.value h u t.right) (T.scale ^ 3) fun t m => by
      obtain ⟨_, l0, r0⟩ := ht t m
      have l1 := (ih _ l0 (l0.trans lt)).2 (xt t m).1
      have r1 := (ih _ r0 (r0.trans lt)).2 (xt t m).2
      have p1 := A.powers t.exp
      have h0 := zpow_pos A.price t.exp
      calc
        _ = (t.mult : ℝ) * (T.power t.exp / T.scale) * (T.z t.left / T.scale) * (T.z t.right / T.scale) := by
          unfold amount; push_cast; field_simp
        _ ≤ _ := by
          have l2 := (ih _ l0 (l0.trans lt)).1
          gcongr
  calc
    _ = (T.z (T.first + i) : ℝ) * T.scale ^ 3 / T.scale ^ 4 := by field_simp
    _ ≤ T.z r.factor * (r.terms.map T.amount).sum / T.scale ^ 4 := by gcongr
    _ = (T.z r.factor / T.scale : ℝ) * ((r.terms.map T.amount).sum / T.scale ^ 3) := by field_simp
    _ ≤ _ := mul_le_mul (fpos.2 xf) sum (by positivity) fpos.1.le

end
end Growth1324.Lower.ProductRows.Sheet

open Growth1324.Lower.ProductRows
