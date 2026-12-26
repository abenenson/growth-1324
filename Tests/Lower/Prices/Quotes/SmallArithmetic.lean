module

public import Growth1324.Lower.Finite.Prices.Quotes.RowArithmetic

/-! # Small arithmetic controls

Column zero and its tail at column one have different values. The inner
weight is one chart unit and the outer weight is one final price unit.
The default price therefore records the mixed term without rescaling.
-/
public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.QuoteLanes.Controls

def line (p w : ℕ) := 1 + (p <<< 8) + (w <<< 20)
def index := (1 <<< 12) + (1 <<< (24*63+12))
def gains := one + (one <<< (80*63))

def sample (A B own : ℕ) : ℕ :=
  sumWord 107 (fun _ ↦ mixWord 248 80 one A B index gains own 1) (line 0 one)

def readPrice (A B own p w : ℕ) : ℕ :=
  price 248 107 (sample A B own) (line p w)

def check (q : ℕ) : Bool :=
  rowTest 248 107 (sample 5 2 1) (fun _ ↦ line 0 (10^32)) (fun _ ↦ q) 1

-- First and last lanes, with a zero lane in between.
theorem endpoints :
    readPrice 5 2 1 0 (10^32) = 4 ∧
    readPrice 5 2 1 63 (10^32) = 4 ∧
    readPrice 5 2 1 1 (10^32) = 0 := by decide +kernel

-- A negative intermediate saturates at zero, leaving just the gain.
theorem truncation :
    readPrice 1 2 1 0 (10^32) = 1 ∧
    readPrice 1 2 1 63 (10^32) = 1 := by decide +kernel

theorem changes :
    readPrice 6 2 1 0 (10^32) = 5 ∧
    readPrice 5 3 1 0 (10^32) = 3 ∧
    readPrice 5 2 2 0 (10^32) = 5 ∧
    readPrice 5 2 1 0 (10^32-1) = 3 := by decide +kernel

-- Both high endpoints and the tail's lower endpoint contribute.
theorem widths :
    readPrice 5 (2+2^128) 1 0 (10^32) = 3 ∧
    readPrice (5+2^320) 2 1 0 (10^32) = 3 ∧
    readPrice 5 (2+2^192) 1 0 (10^32) = 5 := by decide +kernel

theorem rowChecks :
    check 4 = true ∧ check 3 = false ∧ check 5 = false := by decide +kernel

-- Two half units must be floored before weighting. Adding the two
-- contributions prior to the floor would incorrectly yield one.
theorem separateFloors :
    price 248 107 (one/2 + ((one/2) <<< 248))
      (2 + (10^32 <<< 20) + (1 <<< 127) + (10^32 <<< 139)) = 0 := by decide +kernel

-- The room inequality is tight at 130 + 102 + 8 = 240. Maximal
-- 102-bit weights and 130-bit terms leave the upper lane unchanged.
def stress : ℕ :=
  sumWord 102 (fun i ↦ 2^130-1 + ((i+1) <<< 240))
    (2 + ((2^102-1) <<< 20) + (1 <<< 122) + ((2^102-1) <<< 134))

theorem carry :
    stress % 2^240 = 2 * (2^102-1) * (2^130-1) ∧
    stress >>> 240 = 3 * (2^102-1) := by decide +kernel

theorem boundary :
    digit 12 ((3 <<< (12*63)) + (5 <<< (12*64))) 63 = 3 ∧
    digit 12 ((3 <<< (12*63)) + (5 <<< (12*64))) 64 = 5 := by decide +kernel

end Domino.Motif.QuoteLanes.Controls
