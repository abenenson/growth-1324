module

public import Growth1324.Lower.Analytic.Slope.Packed.Strict.LastOrder

/-! # The value series at the zero of the undepthed divisor

One kernel evaluation for the orders 1 to 17. With order 18 the interval series is
equal to the literal list. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Strict
open Det Forest
set_option Elab.async false
set_option maxRecDepth 100000

theorem orders_low : ordersS scaleData.flat.cell Pack.jetL 0 17 = true := by decide +kernel

theorem first_eq : litN (Pack.jetL.take 1) = [hull scaleData.flat.mid] := rfl
theorem cell_good : GoodNum scaleData.flat.cell := ⟨rfl,by decide⟩
theorem mid_good : GoodNum (hull scaleData.flat.mid) := ⟨rfl,by decide⟩

/-- THE VALUE SERIES, all 19 coefficients. The guards are the interval ones (`ready_line` in `Growth1324.Lower.Analytic.Slope.Rows.ChosenDataTests`). -/
theorem jet_eq (t : jetTest scaleData.flat.cell (hull scaleData.flat.mid) 18 = true) :
    flatJet 18 scaleData = ⟨litN Pack.jetL⟩ ∧ Ord Pack.jetL := by
  refine jet_strict cell_good mid_good first_eq 18 t fun j hj ↦ ?_
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
  · exact ordersS_iff orders_low j (Nat.zero_le j) (by omega)
  exact order17

end Domino.Motif.Eight.Arith.Strict
