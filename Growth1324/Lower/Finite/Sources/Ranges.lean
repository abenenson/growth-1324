module

public import Growth1324.Lower.Finite.Sources.InsideAndPaid
public import Growth1324.Lower.Finite.Sources.SourceColumns

/-! # The 2,400 sources and their ranges

The menu is read from four columns. Its coordinates are those of the shared columns by definition, so no walk
along the codes is needed at any site. `walk_sources` also checks the coordinates by traversing the list. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.SourceMarks.Certificate
open Checker (Mark)
open Checker.Direct (Code)

/-- The digits of a code word, first digit lowest, under a leading one. -/
def codeOf : ℕ → ℕ → Code
  | 0, _ => []
  | f+1, w => if Nat.ble w 1 then [] else Nat.mod w 16 :: codeOf f (Nat.div w 16)

/-- The sources of the certificate in its order. -/
noncomputable def sources : List (Code × Mark) :=
  packed (fun i ↦ codeOf 15 (Column.raw codeWords i)) (Column.raw budgetWords) xs ys 2400

theorem sources_length : sources.length = 2400 := packed_length ..

theorem coords : Coords sources xs ys := packed_coords _ _ _ _ _

/-! ## Every record is there -/

theorem codes_stored : stored codeWords 2400 = true := by decide +kernel
theorem budgets_stored : stored budgetWords 2400 = true := by decide +kernel
theorem xs_stored : stored xs 2400 = true := by decide +kernel
theorem ys_stored : stored ys 2400 = true := by decide +kernel

/-! ## Ranges -/

theorem range_pages : rangePages 2400 0 38 xs ys = true := by decide +kernel

/-- The premise `inside` of `finite80_of_parts` for the real sources. -/
theorem inside : ∀ i : Fin sources.length, RangeLaw (sources.get i).2.x (sources.get i).2.y :=
  inside_premise (q := 38) coords (by rw [sources_length]; decide) (by rw [sources_length]; exact range_pages)

/-- The same link by a walk along the list, which is what a menu from another file would need. -/
theorem walk_sources : coordsFrom xs ys 0 sources = true := by decide +kernel

end Domino.Motif.Bind.SourceMarks.Certificate
