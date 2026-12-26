module

public import Init

/-! # Banks of stored numbers

Raw chart tables import the bank type here and use `TableCommands` to read the stored values.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Checker.Direct.Chart

/-- Stored numbers under increasing keys. `fork p` sends the keys up to `p` to the left. -/
inductive Bank where
  | slot (key row : Nat)
  | fork (pivot : Nat) (left right : Bank)

namespace Bank

/-- The number under a key, or nothing. -/
noncomputable def find (t : Bank) (i : Nat) : Option Nat :=
  Bank.rec (motive := fun _ ↦ Option Nat) (fun k w ↦ bif Nat.beq k i then some w else none)
    (fun p _ _ l r ↦ bif Nat.ble i p then l else r) t

/-- The number under a key. Zero can also mean that nothing is stored, so readers also need `full`. -/
noncomputable def get (t : Bank) (i : Nat) : Nat := (t.find i).getD 0

end Bank
end Domino.Checker.Direct.Chart
