module

public import Growth1324.Lower.ProductRows.Support

@[expose] public section

/-!
# The balance of all rows

The inequalities of the rows with a load are added. Every such row receives its load, so its potential
cancels. What remains compares the potentials of the inputs with those of the outputs.
-/

namespace Growth1324.Lower.ProductRows
open IntegerSplit Finset
noncomputable section

/-- The sum of amount times P over a list of payments. -/
def weigh (P : ℕ → ℝ) (l : List (ℕ × ℕ)) : ℝ := (l.map fun q => (q.2 : ℝ) * P q.1).sum

theorem weigh_append (P : ℕ → ℝ) (l r : List (ℕ × ℕ)) : weigh P (l ++ r) = weigh P l + weigh P r := by
  simp [weigh]

theorem weigh_cons (P : ℕ → ℝ) (q : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    weigh P (q :: l) = q.2 * P q.1 + weigh P l := by simp [weigh]

theorem weigh_ofFn (P : ℕ → ℝ) {n : ℕ} (f : Fin n → ℕ × ℕ) :
    weigh P (List.ofFn f) = ∑ j, ((f j).2 : ℝ) * P (f j).1 := by
  simp [weigh, List.map_ofFn, List.sum_ofFn]

theorem weigh_eq_sum (P : ℕ → ℝ) (n : ℕ) (l : List (ℕ × ℕ)) (h : ∀ q ∈ l, q.1 < n) :
    weigh P l = ∑ i ∈ range n, (tally l i : ℝ) * P i := by
  induction l with
  | nil => simp [weigh, tally]
  | cons q l ih =>
    have step (i : ℕ) : tally (q :: l) i = (if q.1 = i then q.2 else 0) + tally l i := by simp [tally]
    rw [weigh_cons, ih fun a m => h a (List.mem_cons_of_mem q m)]
    simp only [step, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, add_mul, sum_add_distrib, ite_mul, zero_mul]
    rw [sum_ite_eq, ite_eq_left (mem_range.mpr (h q List.mem_cons_self))]

/-- Lists with the same accounts have the same weighted sums. -/
theorem weigh_tally (P : ℕ → ℝ) {l r : List (ℕ × ℕ)} (h : ∀ a, tally l a = tally r a) :
    weigh P l = weigh P r := by
  have top (l : List (ℕ × ℕ)) : ∀ q ∈ l, q.1 < (l.map Prod.fst).sum + 1 := fun q m =>
    Nat.lt_succ_of_le (List.single_le_sum (by simp) _ (List.mem_map_of_mem m))
  rw [weigh_eq_sum P ((l.map Prod.fst).sum + 1 + ((r.map Prod.fst).sum + 1)) l fun q m =>
      (top l q m).trans_le (Nat.le_add_right _ _),
    weigh_eq_sum P ((l.map Prod.fst).sum + 1 + ((r.map Prod.fst).sum + 1)) r fun q m =>
      (top r q m).trans_le (Nat.le_add_left _ _)]
  simp only [h]

theorem weigh_filter_le (P : ℕ → ℝ) (keep : ℕ × ℕ → Bool) (l : List (ℕ × ℕ))
    (h : ∀ q ∈ l, keep q = false → 0 ≤ P q.1) : weigh P (l.filter keep) ≤ weigh P l := by
  induction l with
  | nil => exact le_rfl
  | cons q l ih =>
    have le := ih fun a m => h a (List.mem_cons_of_mem q m)
    rw [List.filter_cons, weigh_cons]
    split
    · rw [weigh_cons]
      exact add_le_add le_rfl le
    · next no =>
      exact le.trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _)
        (h q List.mem_cons_self (by simpa using no))))

private theorem weigh_flatMap_le (P : ℕ → ℝ) (E : ℕ → List (ℕ × ℕ)) (a : ℕ → ℝ) (c : ℕ → ℕ) (L : List ℕ)
    (h : ∀ i ∈ L, weigh P (E i) ≤ a i + c i) :
    weigh P (L.flatMap E) ≤ (L.map a).sum + ((L.map c).sum : ℕ) := by
  induction L with
  | nil => simp [weigh]
  | cons i L ih =>
    rw [List.flatMap_cons, weigh_append]
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    linarith only [h i List.mem_cons_self, ih fun k m => h k (List.mem_cons_of_mem i m)]

namespace Sheet
variable {n : ℕ} (T : Sheet n)

def sides (l : List Line) : List (ℕ × ℕ) := l.flatMap fun q => [(q.left, q.pay), (q.right, q.pay)]

private theorem weigh_sides (P : ℕ → ℝ) (l : List Line) :
    weigh P (sides l) = (l.map fun q => (q.pay : ℝ) * (P q.left + P q.right)).sum := by
  induction l with
  | nil => simp [sides, weigh]
  | cons q l ih =>
    rw [sides, List.flatMap_cons, weigh_append, ← sides, ih, List.map_cons, List.sum_cons]
    simp [weigh, mul_add]

/-- The potential of an address. -/
def potential (h : ℝ) (u : Fin n → ℝ) (a : ℕ) : ℝ := pot T.scale (T.z a) (T.value h u a)

variable {T} {h : ℝ} {lines : ℕ → List Line} {incoming : Fin n → ℕ} {u : Fin n → ℝ}

theorem mem_loaded {i : ℕ} (m : i ∈ T.loaded) : i < T.rows.length ∧ T.fixed ≤ i := by
  simpa [loaded] using m

theorem factorOf_eq {i : ℕ} {r : Row} (e : T.rows[i]? = some r) : T.factorOf i = r.factor := by
  simp [factorOf, e]

/-- One row: what it pays is at most what it receives and its allowance. -/
theorem row_le (A : T.Accepted lines incoming h) (hu : ∀ j, 0 < u j) {i : ℕ} (m : i ∈ T.loaded) :
    weigh (T.potential h u) ((T.factorOf i, T.load i) :: sides (lines i)) ≤
      T.load i * T.potential h u (T.first + i) + (((lines i).map Line.extra).sum : ℕ) := by
  obtain ⟨li, fi⟩ := mem_loaded m
  have e := List.getElem?_eq_getElem li
  set r := T.rows[i]
  obtain ⟨hf, ht⟩ := A.linked i r e
  obtain ⟨same, total, bounds⟩ := A.shares i r e fi
  have lt : T.first + i < T.size := by unfold size; omega
  have sup := T.dot_supported h lines incoming u A hu
  have mem {q : Line} (mq : q ∈ lines i) : q.toTerm ∈ r.terms := same ▸ List.mem_map_of_mem mq
  have sum : (r.terms.map T.amount).sum =
      ((lines i).map fun q => q.mult * T.power q.exp * T.z q.left * T.z q.right).sum := by
    rw [← same, List.map_map]; rfl
  have real : T.value h u (T.first + i) = T.value h u r.factor * ((lines i).map fun q =>
      (q.mult : ℝ) * h ^ q.exp * T.value h u q.left * T.value h u q.right).sum := by
    rw [(T.value_spec h u A.linked).2.2.2 i r e, ← same, List.map_map]; rfl
  have bound := dot_bound (lines i) (p := T.load i) (f := T.z r.factor) (v := T.z (T.first + i))
    (m := fun q => q.mult * T.power q.exp) (a := fun q => T.z q.left) (b := fun q => T.z q.right)
    (k := Line.pay) (e := Line.extra) (μ := fun q => (q.mult : ℝ) * h ^ q.exp)
    (α := fun q => T.value h u q.left) (β := fun q => T.value h u q.right)
    A.scale (A.positive _ lt) (sup _ (hf.trans lt)).1
    (fun q _ => by
      rw [Nat.cast_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (A.powers _) (Nat.cast_nonneg _))
    (fun q mq => (sup _ ((ht _ (mem mq)).2.1.trans lt)).1)
    (fun q mq => (sup _ ((ht _ (mem mq)).2.2.trans lt)).1)
    (sum ▸ A.row i r e) real.ge total (fun q mq => sum ▸ bounds q mq)
  rw [weigh_cons, weigh_sides, factorOf_eq e]
  exact bound

private theorem entry_lt (A : T.Accepted lines incoming h) {q : ℕ × ℕ}
    (m : q ∈ (T.loaded.flatMap fun i => (T.factorOf i, T.load i) :: sides (lines i)) ++
      List.ofFn fun j => ((T.out j).2, T.weight j)) : q.1 < T.size := by
  rcases List.mem_append.mp m with m | m
  · obtain ⟨i, mi, m⟩ := List.mem_flatMap.mp m
    obtain ⟨li, fi⟩ := mem_loaded mi
    have e := List.getElem?_eq_getElem li
    obtain ⟨hf, ht⟩ := A.linked i _ e
    have lt : T.first + i < T.size := by unfold size; omega
    rcases List.mem_cons.mp m with rfl | m
    · exact (factorOf_eq e).trans_lt (hf.trans lt)
    · obtain ⟨l, ml, m⟩ := List.mem_flatMap.mp m
      have t := ht l.toTerm ((A.shares i _ e fi).1 ▸ List.mem_map_of_mem ml)
      rcases List.mem_cons.mp m with rfl | m
      · exact t.2.1.trans lt
      · rw [List.mem_singleton.mp m]
        exact t.2.2.trans lt
  · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp m
    exact (A.outputs j).1

/-- The balance of an accepted sheet. -/
theorem dot_telescope {n : ℕ} (T : Sheet n) (h : ℝ) (lines : ℕ → List Line) (incoming : Fin n → ℕ)
    (u : Fin n → ℝ) (A : T.Accepted lines incoming h) (hu : ∀ j, 0 < u j) :
    ∑ j, (incoming j : ℝ) * pot T.scale (T.z (1 + j.val)) (u j) ≤
      ∑ j, (T.weight j : ℝ) * pot T.scale (T.z (T.out j).2) (T.value h u (T.out j).2) + T.charge lines := by
  have sup := T.dot_supported h lines incoming u A hu
  have hs : (0 : ℝ) < T.scale := by exact_mod_cast A.scale
  have paid := weigh_flatMap_le (T.potential h u) (fun i => (T.factorOf i, T.load i) :: sides (lines i))
    (fun i => T.load i * T.potential h u (T.first + i)) (fun i => ((lines i).map Line.extra).sum) T.loaded
    fun i m => row_le A hu m
  have kept : weigh (T.potential h u) (T.entries lines) ≤
      weigh (T.potential h u) ((T.loaded.flatMap fun i => (T.factorOf i, T.load i) :: sides (lines i)) ++
        List.ofFn fun j => ((T.out j).2, T.weight j)) := by
    refine weigh_filter_le _ _ _ fun q m no => ?_
    have lt := entry_lt A m
    have low := (sup _ lt).2 (by simpa using no)
    have pos : (0 : ℝ) < T.z q.1 := by exact_mod_cast A.positive _ lt
    exact Real.log_nonneg ((one_le_div (div_pos pos hs)).2 low)
  rw [weigh_tally _ A.accounts, demand, weigh_append, weigh_append, weigh_ofFn, weigh_ofFn] at kept
  have loads : weigh (T.potential h u) (T.loaded.map fun i => (T.first + i, T.load i)) =
      (T.loaded.map fun i => (T.load i : ℝ) * T.potential h u (T.first + i)).sum := by
    simp [weigh, Function.comp_def]
  have inputs (j : Fin n) : T.potential h u (1 + j.val) = pot T.scale (T.z (1 + j.val)) (u j) := by
    rw [potential, (T.value_spec h u A.linked).2.1 j]
  rw [loads] at kept
  simp only [inputs] at kept
  unfold charge
  unfold potential at kept paid
  linarith only [kept, paid]

end Sheet
end
end Growth1324.Lower.ProductRows

open Growth1324.Lower.ProductRows
