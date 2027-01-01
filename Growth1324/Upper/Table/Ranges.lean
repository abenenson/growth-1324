module

public import Growth1324.Upper.Table.Survival

@[expose] public section

/-! # The ranges of the stored numbers

The modules before define the stored numbers and check their equations. The theorems of this module say that every
stored number consists of 64-bit values in fields of 128 bits, and that its values are not larger than a bound. They
also say that the simple masks are the numbers they should be, that the survival value of the empty forest is 1, and
that the probabilities in one row for the empty forest have a sum of at most 1. The kernel proves them by its own
calculation. No number is defined here. -/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Growth1324.Upper.Table

/-- The number `v` in each of `n` fields. -/
def repeated (n v : Nat) : Nat :=
  Nat.mul (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul 128 n)) 1) 340282366920938463463374607431768211455) v

/-- In each of the `n` fields of `x` stands a value of at most 64 bits, and it is at most `b`. -/
def bounded (n b x : Nat) : Bool :=
  and (Nat.beq (Nat.land x (repeated n 18446744073709551615)) x)
    (fieldsLe (repeated n 1267650600228229401496703205376) x (repeated n b))

/-- The masks for all forests with at most eight and with at most nine vertices, and for the places of the network. -/
theorem masks_ok :
    and (and (and (Nat.beq fields8 (repeated 2056 18446744073709551615))
        (Nat.beq fields9 (repeated 6918 18446744073709551615)))
      (and (Nat.beq guard8 (repeated 2056 1267650600228229401496703205376))
        (Nat.beq guard9 (repeated 6918 1267650600228229401496703205376))))
      (and (Nat.beq ones9 (repeated 6918 1)) (Nat.beq wide14 (repeated 16384 18446744073709551615))) = true := by
  decide +kernel

/-! ## First descents, for all states -/

/-- The columns of 64 states with an end state other than 0 have values of at most `1/2`. -/
noncomputable def endsBatch (n : Nat) : Bool := allBelow 64 fun j => allBelow 8 fun g =>
  bounded 2056 576460752303423488 (endColumn (64 * n + j) g)

theorem ends_0 : endsBatch 0 = true := by decide +kernel
theorem ends_1 : endsBatch 1 = true := by decide +kernel
theorem ends_2 : endsBatch 2 = true := by decide +kernel
theorem ends_3 : endsBatch 3 = true := by decide +kernel
theorem ends_4 : endsBatch 4 = true := by decide +kernel
theorem ends_5 : endsBatch 5 = true := by decide +kernel
theorem ends_6 : endsBatch 6 = true := by decide +kernel
theorem ends_7 : endsBatch 7 = true := by decide +kernel

/-- The columns with the end state 0 have values of at most `1/2`. -/
theorem zeros_bounded : allBelow 512 (fun i => bounded 2056 576460752303423488 (zeroColumn i)) = true := by
  decide +kernel

/-! ## Survival and the gaps, at the sites -/

/-- The survival values are at most 1, and the value of the empty forest is 1. -/
theorem survival_bounded : allBelow 256 (fun n => and (bounded 6918 one60 (survivalValue (2 * n)))
    (Nat.beq (head (survivalValue (2 * n))) one60)) = true := by decide +kernel

/-- The values of the gap `g` are at most 1. -/
noncomputable def gapBounded (g : Nat) : Bool := allBelow 256 fun n => bounded 6918 one60 (gapValue g (2 * n))

theorem gap_bounded_1 : gapBounded 1 = true := by decide +kernel
theorem gap_bounded_2 : gapBounded 2 = true := by decide +kernel
theorem gap_bounded_3 : gapBounded 3 = true := by decide +kernel
theorem gap_bounded_4 : gapBounded 4 = true := by decide +kernel
theorem gap_bounded_5 : gapBounded 5 = true := by decide +kernel
theorem gap_bounded_6 : gapBounded 6 = true := by decide +kernel
theorem gap_bounded_7 : gapBounded 7 = true := by decide +kernel

/-- The sum of the probabilities in a row. -/
def rowTotal : List Nat → Nat
  | [] => 0
  | w :: r => Nat.add w (rowTotal r)

/-- One first descent over the empty forest has a total probability of at most 1. -/
theorem rows_bounded : (rows.all fun r => Nat.ble (rowTotal r) one60) = true := by decide +kernel

end Growth1324.Upper.Table
