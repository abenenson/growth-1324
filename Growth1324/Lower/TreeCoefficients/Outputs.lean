module

public import Growth1324.Lower.TreeCoefficients.Numerator

@[expose] public section

namespace Growth1324.Lower.TreeCoefficients.Label
open BlockRenewal MaskedJoins AlignedTransfer
open scoped Classical
noncomputable section
variable {B : Library}

def operandList (h : ℚ) (b : Bool) (l : Listing (Fin B.m)) : Label B :=
  sum l fun j => if b then .mul (.input (flat j)) (lit (h^(j.val+1))) else .input (flat j)

theorem operandList_eval (h : ℚ) (b : Bool) (l : Listing (Fin B.m))
    (t : Table B) (v : Values B) :
    (operandList h b l).eval h t v = arg h v b := by
  rw [operandList,eval_sum]
  cases b
  · rfl
  · change (∑' j : Fin B.m, v (flat j) * ((h^(j.val+1) : ℚ) : ℝ)) = discount h v
    simp [discount]

def cell (d a : B.shape) : Label B :=
  if hd : Used B d then
    if ha : Used B a then .param (.inr (⟨d,hd⟩,⟨a,ha⟩)) else lit 0
  else lit 0

def product : List B.shape → List B.shape → Label B
  | [], [] => lit 1
  | d::J, a::I => .mul (cell d a) (product J I)
  | _, _ => lit 0

theorem cell_eval (h : ℝ) (t : Table B) (v : Values B) (d a : B.shape) :
    (cell d a).eval h t v = entry t d a := by
  unfold cell entry
  split
  · split
    · rfl
    · exact Rat.cast_zero
  · exact Rat.cast_zero

theorem product_eval (h : ℝ) (t : Table B) (v : Values B) (J I : List B.shape) :
    (product J I).eval h t v = tensor (entry t) J I := by
  induction J generalizing I with
  | nil => cases I <;> simp [product,tensor,eval_lit]
  | cons d J ih =>
    cases I with
    | nil => exact Rat.cast_zero
    | cons a I => rw [product,eval,cell_eval,ih,tensor]

/-- Keep the full coordinate set. The budget applies to aligned pairs only. -/
def output (budget : ℕ) (l : Listing (Index B)) (num : Index B → Label B)
    (J : Index B) : Label B :=
  sum l fun I => guard (cost B.order J.val I.val ≤ budget)
    (.mul (product J.val I.val) (.mul (num I) (.geom false)))

variable [Finite (Index B)] {r : ℚ} {L : ReadingMap B} {v : Values B}

theorem output_eval (hp : PriceOK (1-(r : ℝ))) (hv : Inside v) (t : Table B)
    (budget : ℕ) (l : Listing (Index B)) {num : Index B → Label B}
    (ok : ∀ i, Recipe L (1-r) (.start i) (num i)) (J : Index B) :
    (output budget l num J).eval (1-(r : ℝ)) t v =
      applyKernel (restricted B.order (entry t) budget) (L.alpha hp v) J := by
  rw [output, eval_sum, applyKernel]
  apply tsum_congr
  intro I
  by_cases h : cost B.order J.val I.val ≤ budget
  · rw [guard,ite_eq_left h,restricted,ite_eq_left h,eval,product_eval,eval,
      (ok I).numerator hp hv t]
    rfl
  · rw [guard,ite_eq_right h,eval_lit,Rat.cast_zero,restricted,ite_eq_right h,zero_mul]

theorem output_le (hp : PriceOK (1-(r : ℝ))) (hv : Inside v) {t : Table B} (ht : 0 ≤ t)
    (budget : ℕ) (l : Listing (Index B)) {num : Index B → Label B}
    (ok : ∀ i, Recipe L (1-r) (.start i) (num i)) (J : Index B) :
    (output budget l num J).eval (1-(r : ℝ)) t v ≤ L.step hp t v J := by
  rw [output_eval hp hv t budget l ok, ReadingMap.step, applyKernel, applyKernel]
  have low : Lowering (entry t) (entry t) := fun d a => ⟨entry_nn ht d a, le_rfl⟩
  refine Summable.tsum_le_tsum (fun I => mul_le_mul_of_nonneg_right
    (low.cut B.order budget J.val I.val).2 ?_) Summable.of_finite Summable.of_finite
  exact mul_nonneg (L.both_directions hp hv I).1 (inv_nonneg.mpr (sub_nonneg.mpr hv.2.le))

end
end Growth1324.Lower.TreeCoefficients.Label
