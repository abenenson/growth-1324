module

public import Growth1324.Lower.ForestTable.Bound
public import Mathlib.Algebra.Order.Floor.Semifield
public import Tests.Paper.MapBelow
public import Tests.Paper.RowCertificate

@[expose] public section

/-! # The lower bound, the stored table passes its tests

The data of the lower bound are `ForestTable.table`. They have 411 coordinates and belong to m = 7 and
p = 2967/10000, which is `ForestTable.price`. This file proves that they pass the coefficient test, the recursion test and
the certificate test. -/

open Growth1324.Lower TreeGaps RoundedParents Finset
open ProductRows ProductRows.Table

namespace PaperLower
noncomputable section

/-! ## The coefficient test -/

theorem certified_range {g : TreeCoefficients.Grid} {p : ℚ} {A D : Forest} (c : g.Certified p 7 8 A D) :
    InRange 7 A D := by
  cases c with
  | empty _ _ => exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le 8⟩
  | step _ region _ _ _ _ _ _ => exact region

/-- Every pair in the range has a list of terms of the sums B_e that gives (T2). -/
theorem table_certified (A D : Forest) (r : InRange 7 A D) :
    ForestTable.table.grid.Certified ForestTable.price 7 8 A D :=
  ForestTable.Costs.certified ForestTable.catalog
    (fun a ha ↦ ForestTable.below_iff.mp (ForestTable.Checks.grid a a.zero_le ha))
    (Nat.eq_of_beq_eq_true ForestTable.Checks.base) A D r

/-- A sum over some of the terms of B_e is at most the sum over all of them. -/
theorem partial_le {g : TreeCoefficients.Grid} {p : ℚ} (zn : ∀ A D, 0 ≤ g.z A D) (vn : ∀ P D, 0 ≤ g.v P D)
    {A D : Forest} {e : ℕ} {s : Finset TreeCoefficients.Rule}
    (ok : ∀ i ∈ s, TreeCoefficients.Allowed (TreeCoefficients.cut A e) D i) :
    g.b p s ≤ lowB p g.z g.v A D e := by
  rw [lowB,terms_residual]
  exact sum_le_sum_of_subset_of_nonneg (fun i hi ↦ (ok i hi).mem) fun i _ _ ↦
    mul_nonneg (sq_nonneg _) (mul_nonneg (zn _ _) (vn _ _))

theorem table_z (A D : Forest) : 0 ≤ ForestTable.table.grid.z A D :=
  div_nonneg (Nat.cast_nonneg _) (by positivity)

theorem table_v (P : Forest × Forest) (D : Forest) : 0 ≤ ForestTable.table.grid.v P D :=
  div_nonneg (Nat.cast_nonneg _) (by positivity)

theorem table_coefficients : CoefficientTest ForestTable.table ForestTable.price where
  nonneg A D _ := ⟨table_z A D,fun _ _ ↦ table_v _ D⟩
  T1 := by
    refine ⟨of_decide_eq_true ForestTable.root,?_⟩
    cases table_certified [] [] ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le 8⟩ with
    | empty hz he => exact ⟨hz,he⟩
    | step _ _ pos _ _ _ _ _ => exact (Nat.lt_irrefl 0 pos).elim
  T2 A D r ne := by
    cases table_certified A D r with
    | empty _ _ => exact (ne ⟨rfl,rfl⟩).elim
    | step s _ _ ok _ _ hz he =>
      constructor
      · rw [mul_comm]
        exact (of_decide_eq_true hz).2.2.trans (sum_le_sum fun e me ↦
          partial_le table_z table_v (ok e (Nat.lt_succ_iff.mp (mem_range.mp me))))
      · intro e le
        rw [mul_comm]
        exact (of_decide_eq_true (he e le)).2.2.trans (add_le_add (partial_le table_z table_v (ok e le)) le_rfl)
  tau D A i e := by
    obtain ⟨k,at',quote⟩ := ForestTable.grid_prices.2 _ _ i e
    have data := (certificate_of ForestTable.valid.accepted).1
    rcases quote with zero | ⟨cert,le⟩
    · have pos : (0 : ℚ) < (k : ℚ) / ForestTable.table.sheet.scale :=
        div_pos (Nat.cast_pos.mpr (data.constants k (List.mem_of_getElem? at'))) (Nat.cast_pos.mpr data.scale)
      exact absurd zero pos.ne'
    · rw [node_eq,MaskedJoins.children_node,MaskedJoins.children_node] at cert le
      have h := of_decide_eq_true le
      refine ⟨certified_range cert,k,at',?_⟩
      rw [div_mul_eq_mul_div,le_div_iff₀ h.1]
      exact h.2.2

/-! ## The recursion test -/

/-- Rows 3312 through 3327 store the two sums at addresses 4661 through 4676. -/
theorem inverse_sums {h : ℝ} (v : Shape 7 → ℝ) (y : ℕ → ℝ)
    (hy : ForestTable.table.sheet.Values h (v ∘ shapeAt ForestTable.table) y) :
    y ForestTable.store.inverse = ∑ i ∈ range 32, U v ^ i ∧
    y ForestTable.store.inverse' = ∑ i ∈ range 16, Lam h v ^ i := by
  let w : BlockRenewal.Index ForestTable.Shapes → ℝ := pull ForestTable.floorSeven ∅ v
  have hy : ForestTable.sheet.Values h (w ∘ ForestTable.store.coord) y := hy
  obtain ⟨f1,f2,f3,f4,f5,f6,f7⟩ := ForestTable.flat_values hy
  have one := hy.1
  have value {i : ℕ} {l : List (ℕ × ℕ × ℕ × ℕ)} (r : ForestTable.RowIs i l) (lt : i < 7100) :=
    ForestTable.row_value hy r lt
  have r1 := value (show ForestTable.RowIs 3312 [(1,0,1,0),(1,0,2,0),(1,0,4,0),(1,0,9,0),(1,0,23,0),
    (1,0,65,0),(1,0,197,0)] by decide +kernel) (by decide)
  have r2 := value (show ForestTable.RowIs 3313 [(1,0,4661,4661)] by decide +kernel) (by decide)
  have r3 := value (show ForestTable.RowIs 3314 [(1,0,4662,4662)] by decide +kernel) (by decide)
  have r4 := value (show ForestTable.RowIs 3315 [(1,0,4663,4663)] by decide +kernel) (by decide)
  have r5 := value (show ForestTable.RowIs 3316 [(1,0,4664,4664)] by decide +kernel) (by decide)
  have r6 := value (show ForestTable.RowIs 3317 [(1,0,0,0),(1,0,4661,0),(1,0,4662,0),(1,0,4661,4662)]
    by decide +kernel) (by decide)
  have r7 := value (show ForestTable.RowIs 3318 [(1,0,4666,0),(1,0,4663,4666)] by decide +kernel) (by decide)
  have r8 := value (show ForestTable.RowIs 3319 [(1,0,4667,0),(1,0,4664,4667)] by decide +kernel) (by decide)
  have r9 := value (show ForestTable.RowIs 3320 [(1,0,4668,0),(1,0,4665,4668)] by decide +kernel) (by decide)
  have d1 := value (show ForestTable.RowIs 3321 [(1,0,1,0),(1,1,2,0),(1,2,4,0),(1,3,9,0),(1,4,23,0),
    (1,5,65,0),(1,6,197,0)] by decide +kernel) (by decide)
  have d2 := value (show ForestTable.RowIs 3322 [(1,0,4670,4670)] by decide +kernel) (by decide)
  have d3 := value (show ForestTable.RowIs 3323 [(1,0,4671,4671)] by decide +kernel) (by decide)
  have d4 := value (show ForestTable.RowIs 3324 [(1,0,4672,4672)] by decide +kernel) (by decide)
  have d5 := value (show ForestTable.RowIs 3325 [(1,0,0,0),(1,1,4670,0),(1,2,4671,0),(1,3,4670,4671)]
    by decide +kernel) (by decide)
  have d6 := value (show ForestTable.RowIs 3326 [(1,0,4674,0),(1,4,4672,4674)] by decide +kernel) (by decide)
  have d7 := value (show ForestTable.RowIs 3327 [(1,0,4675,0),(1,8,4673,4675)] by decide +kernel) (by decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.reduceAdd,Nat.cast_one,pow_zero,one_mul,
    mul_one,add_zero,one] at r1 r2 r3 r4 r5 r6 r7 r8 r9 d1 d2 d3 d4 d5 d6 d7
  have sum : U v = y 4661 := by
    rw [u_eq ForestTable.floorSeven ∅ v]
    change ∑' j : Fin 7, w (BlockRenewal.flat (D := ForestTable.Shapes) j) = _
    rw [tsum_fintype,Fin.sum_univ_seven,r1,f1,f2,f3,f4,f5,f6,f7]
    ring
  have disc : Lam h v = h * y 4670 := by
    rw [← lam_eq ForestTable.floorSeven h v]
    change ∑' j : Fin 7, w (BlockRenewal.flat (D := ForestTable.Shapes) j) * h ^ (j.val + 1) = _
    rw [tsum_fintype,Fin.sum_univ_seven,d1,f1,f2,f3,f4,f5,f6,f7]
    change _ * h ^ 1 + _ * h ^ 2 + _ * h ^ 3 + _ * h ^ 4 + _ * h ^ 5 + _ * h ^ 6 + _ * h ^ 7 = _
    ring
  constructor
  · rw [← PositiveCircuit.geom32_eq,sum]
    change y 4669 = _
    rw [r9,r8,r7,r6,r5,r4,r3,r2,PositiveCircuit.geom32]
    ring
  · rw [show 16 = 8 + 8 from rfl,PositiveCircuit.double_sum,PositiveCircuit.double_sum _ 4,
      PositiveCircuit.double_sum _ 2,geom_sum_two,disc]
    change y 4676 = _
    rw [d7,d6,d5,d4,d3,d2]
    ring

theorem table_recursion : RecursionTest ForestTable.table (1 - (ForestTable.price : ℝ)) where
  different := ForestTable.valid.injective
  rows := ForestTable.valid.accepted.linked
  shifts := ForestTable.valid.closed.child
  rest := ForestTable.valid.closed.rest
  nil := ForestTable.valid.closed.nil
  peel := ForestTable.valid.closed.peel
  restart := by
    have h := ForestTable.valid.closed.restart
    rw [show (reading ForestTable.floorSeven ∅).forest = fun I ↦ I from
      funext (forest_id ForestTable.floorSeven ∅)] at h
    exact h
  start := by
    have h := ForestTable.valid.closed.start
    rw [show (reading ForestTable.floorSeven ∅).forest = fun I ↦ I from
      funext (forest_id ForestTable.floorSeven ∅)] at h
    exact h
  full := ForestTable.valid.closed.full
  alignedNil := ForestTable.valid.closed.alignedNil
  aligned := ForestTable.valid.closed.aligned
  unequal := ForestTable.valid.closed.unequal
  inverse v y hy := by
    obtain ⟨a,b⟩ := inverse_sums v y hy
    have single (k : ℕ) : TreeCoefficients.Form.value (1 - (ForestTable.price : ℝ)) y [(1,0,[k])] = y k := by
      simp [TreeCoefficients.Form.value_one]
    exact ⟨(single _).trans a,(single _).trans b⟩
  output := ForestTable.valid.closed.output

/-! ## The certificate test -/

theorem price_eq : ((ForestTable.price : ℚ) : ℝ) = 2967 / 10000 := by
  rw [ForestTable.price]
  norm_num

/-- π_e is σ h^e, rounded down. -/
theorem power_eq (e : ℤ) :
    ForestTable.table.sheet.power e = ⌊(2 : ℝ) ^ 36 * (1 - (ForestTable.price : ℝ)) ^ e⌋₊ := by
  have base : (1 : ℝ) - (ForestTable.price : ℝ) = 7033 / 10000 := by
    rw [price_eq]
    norm_num
  rw [base]
  change ForestTable.powers e = _
  unfold ForestTable.powers
  split
  · rename_i h
    obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le h
    have real : (2 : ℝ) ^ 36 * (7033 / 10000) ^ k = ((2 ^ 36 * 7033 ^ k : ℕ) : ℝ) / ((10000 ^ k : ℕ) : ℝ) := by
      push_cast
      rw [div_pow]
      ring
    rw [zpow_natCast,real,Nat.floor_div_eq_div]
    rfl
  · rename_i h
    obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -e by omega)
    obtain rfl : e = -(k : ℤ) := by omega
    have real : (2 : ℝ) ^ 36 * ((7033 / 10000) ^ k)⁻¹ = ((2 ^ 36 * 10000 ^ k : ℕ) : ℝ) / ((7033 ^ k : ℕ) : ℝ) := by
      push_cast
      rw [div_pow,inv_div]
      ring
    rw [zpow_neg,zpow_natCast,real,Nat.floor_div_eq_div,neg_neg]
    rfl

/-! ## The proposition -/

/-- The proposition on the data. The stored data for m = 7 and p = 2967/10000 pass the coefficient test, the recursion test
and the certificate test, that is, the rows satisfy the conditions on the data, (K1) to (K4) hold, and the score is
positive. Here σ = 2^36, Δ = 128 and π_e = ⌊σ h^e⌋ for h = 1-p. -/
theorem proposition_data :
    CoefficientTest ForestTable.table ForestTable.price ∧
    RecursionTest ForestTable.table (1 - (ForestTable.price : ℝ)) ∧
    (RowData ForestTable.table.sheet ∧
      Certificate ForestTable.table.sheet ForestTable.table.lines ForestTable.table.incoming
        (1 - (ForestTable.price : ℝ)) ∧
      0 < score ForestTable.table.sheet ForestTable.table.lines ForestTable.table.incoming) ∧
    ForestTable.price = 2967 / 10000 ∧ ForestTable.table.sheet.scale = 2 ^ 36 ∧
    ForestTable.table.sheet.loss = 128 ∧
    ∀ e, ForestTable.table.sheet.power e = ⌊(2 : ℝ) ^ 36 * (1 - (ForestTable.price : ℝ)) ^ e⌋₊ :=
  ⟨table_coefficients,table_recursion,certificate_of ForestTable.valid.accepted,rfl,by decide +kernel,by decide +kernel,
    power_eq⟩

end
end PaperLower

/-- info: 'PaperLower.proposition_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperLower.proposition_data
