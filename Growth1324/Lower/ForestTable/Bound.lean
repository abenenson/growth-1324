module

public import Growth1324.Bounds
public import Growth1324.Lower.ForestTable.Packet
public import Growth1324.Lower.PositiveCircuit.Geometric
public import Growth1324.Lower.TreeCoefficients.PowerFloor

@[expose] public section

/-!
# The lower bound from the table

Rows 3312 through 3327 store lower bounds for the two inverses at addresses 4661 through 4676. With them the claims
of the table are closed, and the tests of the rows give accepted loads. So the packet is valid, and
`forest_lower_bound` proves `ForestLowerBound`.
The module `Exchange` shows that the list of the shapes matters: after one exchange in it the claims are not closed.
-/

namespace Growth1324.Lower.ForestTable
open TreeGaps ProductRows ProductRows.Table BlockRenewal TreeCoefficients
open MaskedJoins (node children Inside discount discount_bounds)
noncomputable section

/-! ## The two inverses -/

/-- The row with the number i has no common factor, and l has multiplicity, exponent and addresses of its products. -/
def RowIs (i : ℕ) (l : List (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  factor (rows.get i) = 0 ∧ (products (rows.get i)).map (fun x => (store.mult x, store.exp x, left x, right x)) = l

instance (i : ℕ) (l : List (ℕ × ℕ × ℕ × ℕ)) : Decidable (RowIs i l) := inferInstanceAs (Decidable (_ ∧ _))

theorem row_value {h : ℝ} {u : Fin 411 → ℝ} {y : ℕ → ℝ} (hy : sheet.Values h u y) {i : ℕ}
    {l : List (ℕ × ℕ × ℕ × ℕ)} (r : RowIs i l) (lt : i < 7100) :
    y (1349 + i) = (l.map fun t => (t.1 : ℝ) * h ^ t.2.1 * y t.2.2.1 * y t.2.2.2).sum := by
  have e := hy.2.2.2 i _ (row_at lt)
  rw [first_eq] at e
  rw [e, ← r.2, Store.row, r.1, hy.1, one_mul, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  simp only [Function.comp_apply, Store.term, zpow_natCast]

theorem coord_flat (j : Fin 411) (k : Fin 7) (e : field 3 store.flats (field 10 store.list j) = k + 1) :
    store.coord j = flat (D := Shapes) k := by
  refine Subtype.ext ?_
  rw [(Store.coord_eq tested j).2.2.1, catalog.flat (Store.coord_eq tested j).2.1 (by omega), e]
  rfl

/-- The shapes with one to seven single vertices are the coordinates with the numbers 0, 1, 3, 8, 22, 64 and 196. -/
theorem flat_values {h : ℝ} {v : Index Shapes → ℝ} {y : ℕ → ℝ} (hy : sheet.Values h (v ∘ store.coord) y) :
    y 1 = v (flat (D := Shapes) (0 : Fin 7)) ∧ y 2 = v (flat (D := Shapes) (1 : Fin 7)) ∧
    y 4 = v (flat (D := Shapes) (2 : Fin 7)) ∧ y 9 = v (flat (D := Shapes) (3 : Fin 7)) ∧
    y 23 = v (flat (D := Shapes) (4 : Fin 7)) ∧ y 65 = v (flat (D := Shapes) (5 : Fin 7)) ∧
    y 197 = v (flat (D := Shapes) (6 : Fin 7)) := by
  have at' (j : Fin 411) (k : Fin 7) (e : field 3 store.flats (field 10 store.list j) = k + 1) :
      y (1 + j) = v (flat (D := Shapes) k) := (hy.2.1 j).trans (congrArg v (coord_flat j k e))
  exact ⟨at' 0 0 (by decide +kernel), at' 1 1 (by decide +kernel), at' 3 2 (by decide +kernel),
    at' 8 3 (by decide +kernel), at' 22 4 (by decide +kernel), at' 64 5 (by decide +kernel),
    at' 196 6 (by decide +kernel)⟩

theorem inverses {h : ℝ} (lo : 0 ≤ h) (hi : h ≤ 1) (v : Index Shapes → ℝ) (hv : Inside v) (y : ℕ → ℝ)
    (hy : sheet.Values h (v ∘ store.coord) y) :
    y store.inverse ≤ (1 - U v)⁻¹ ∧ y store.inverse' ≤ (1 - discount h v)⁻¹ := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := flat_values hy
  have one := hy.1
  have value {i : ℕ} {l : List (ℕ × ℕ × ℕ × ℕ)} (r : RowIs i l) (lt : i < 7100) := row_value hy r lt
  have r1 := value (show RowIs 3312 [(1, 0, 1, 0), (1, 0, 2, 0), (1, 0, 4, 0), (1, 0, 9, 0), (1, 0, 23, 0),
    (1, 0, 65, 0), (1, 0, 197, 0)] by decide +kernel) (by decide)
  have r2 := value (show RowIs 3313 [(1, 0, 4661, 4661)] by decide +kernel) (by decide)
  have r3 := value (show RowIs 3314 [(1, 0, 4662, 4662)] by decide +kernel) (by decide)
  have r4 := value (show RowIs 3315 [(1, 0, 4663, 4663)] by decide +kernel) (by decide)
  have r5 := value (show RowIs 3316 [(1, 0, 4664, 4664)] by decide +kernel) (by decide)
  have r6 := value (show RowIs 3317 [(1, 0, 0, 0), (1, 0, 4661, 0), (1, 0, 4662, 0), (1, 0, 4661, 4662)]
    by decide +kernel) (by decide)
  have r7 := value (show RowIs 3318 [(1, 0, 4666, 0), (1, 0, 4663, 4666)] by decide +kernel) (by decide)
  have r8 := value (show RowIs 3319 [(1, 0, 4667, 0), (1, 0, 4664, 4667)] by decide +kernel) (by decide)
  have r9 := value (show RowIs 3320 [(1, 0, 4668, 0), (1, 0, 4665, 4668)] by decide +kernel) (by decide)
  have d1 := value (show RowIs 3321 [(1, 0, 1, 0), (1, 1, 2, 0), (1, 2, 4, 0), (1, 3, 9, 0), (1, 4, 23, 0),
    (1, 5, 65, 0), (1, 6, 197, 0)] by decide +kernel) (by decide)
  have d2 := value (show RowIs 3322 [(1, 0, 4670, 4670)] by decide +kernel) (by decide)
  have d3 := value (show RowIs 3323 [(1, 0, 4671, 4671)] by decide +kernel) (by decide)
  have d4 := value (show RowIs 3324 [(1, 0, 4672, 4672)] by decide +kernel) (by decide)
  have d5 := value (show RowIs 3325 [(1, 0, 0, 0), (1, 1, 4670, 0), (1, 2, 4671, 0), (1, 3, 4670, 4671)]
    by decide +kernel) (by decide)
  have d6 := value (show RowIs 3326 [(1, 0, 4674, 0), (1, 4, 4672, 4674)] by decide +kernel) (by decide)
  have d7 := value (show RowIs 3327 [(1, 0, 4675, 0), (1, 8, 4673, 4675)] by decide +kernel) (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.cast_one, pow_zero, one_mul,
    mul_one, add_zero, one] at r1 r2 r3 r4 r5 r6 r7 r8 r9 d1 d2 d3 d4 d5 d6 d7
  have sum : U v = y 4661 := by
    change ∑' j : Fin 7, v (flat (D := Shapes) j) = _
    rw [tsum_fintype, Fin.sum_univ_seven, r1, f1, f2, f3, f4, f5, f6, f7]
    ring
  have disc : discount h v = h * y 4670 := by
    change ∑' j : Fin 7, v (flat (D := Shapes) j) * h ^ (j.val + 1) = _
    rw [tsum_fintype, Fin.sum_univ_seven, d1, f1, f2, f3, f4, f5, f6, f7]
    change _ * h ^ 1 + _ * h ^ 2 + _ * h ^ 3 + _ * h ^ 4 + _ * h ^ 5 + _ * h ^ 6 + _ * h ^ 7 = _
    ring
  obtain ⟨nn, le⟩ := discount_bounds lo hi hv.1
  constructor
  · refine le_trans (le_of_eq ?_) ((PositiveCircuit.geom32_le (nn.trans le) le_rfl hv.2).trans_eq (one_div _))
    change y 4669 = _
    rw [r9, r8, r7, r6, r5, r4, r3, r2, sum, PositiveCircuit.geom32]
    ring
  · refine le_trans ?_ ((PositiveCircuit.geom32_le nn le_rfl (le.trans_lt hv.2)).trans_eq (one_div _))
    change y 4676 ≤ _
    rw [d7, d6, d5, d4, d3, d2, disc] at *
    set s := h * y 4670 with hs
    have big : (1 + s) * (1 + s ^ 2) * (1 + s ^ 4) * (1 + s ^ 8) ≤ PositiveCircuit.geom32 s :=
      le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
    refine le_trans (le_of_eq ?_) big
    rw [hs]
    ring

/-! ## The claims and the rows -/

theorem price_cast : ((1 - price : ℚ) : ℝ) = 7033 / 10000 := by
  rw [price]
  norm_num

/-- The claims are closed. The list `table.coord` names the inputs and the outputs. -/
theorem claims_closed :
    table.claims.Closed (RoundedParents.reading floorSeven ∅) table.coord ((1 - price : ℚ) : ℝ) table.sheet :=
  Store.closed tested _ (inverses (by rw [price_cast]; norm_num) (by rw [price_cast]; norm_num))

theorem passes : certificate.Passes where
  fixed := Checks.fixed
  parts := by
    rw [show Nat.succ certificate.table.last = 4661 by decide +kernel]
    exact .cons Checks.part0 (by decide +kernel) <| .cons Checks.part1 (by decide +kernel) <|
      .cons Checks.part2 (by decide +kernel) <| .cons Checks.part3 (by decide +kernel) <|
      .cons Checks.part4 (by decide +kernel) <| .cons (w := 8449) Checks.part5 (by decide +kernel) trivial
  final := Checks.final

/-- The rows and their loads are accepted. -/
theorem rows_accepted : table.sheet.Accepted table.lines table.incoming ((1 - price : ℚ) : ℝ) := by
  refine certificate.accepted passes (by rw [price_cast]; norm_num) fun e => ?_
  rw [price_cast]
  exact power_floor (2 ^ 36) 7033 10000 e (by decide) (by decide) (by decide)

theorem valid : table.Valid price where
  root := root
  injective := list_injective
  prices := grid_prices.2
  closed := by
    have c := claims_closed
    rwa [Rat.cast_sub, Rat.cast_one] at c
  loss := by decide +kernel
  accepted := by
    have c := rows_accepted
    rwa [Rat.cast_sub, Rat.cast_one] at c

/-- The growth constant of the permutations that avoid 1324 is larger than 100000000 / 8803089. -/
theorem forest_lower_bound : ForestLowerBound := by
  have b := table.bound price (by rw [price]; norm_num) (by rw [price]; norm_num) valid
  rw [ForestLowerBound]
  refine lt_of_eq_of_lt ?_ b
  rw [price]
  norm_num

end
end Growth1324.Lower.ForestTable
