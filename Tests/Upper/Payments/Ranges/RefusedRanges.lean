import Growth1324.Upper.Data.Sites.Coarse.Folds.Part000
import Growth1324.Upper.Data.Sites.Coarse.Direct.Part000
import Growth1324.Upper.Check.Payments.Ranges.OneSlot
import Tests.Upper.Payments.Ranges.AlteredRecords

/-! Altered records of the range checks: one stored output, one direct coefficient, and a source
word whose input or mask is any other number than the packed one.

The scalar test of a row, and the refusals of an output and of a coefficient, use part 0 of the
stored coarse bank. -/
open Lean Elab Command in
run_cmd do
  if autoImplicit.get (← getOptions) then throwError "autoImplicit is on"

namespace RealTables
open Packed (valueAt rd total)
open SliceGuard
open TableCodec (Bank dotAt wordOf rowOf)
open Word22 (strict each)
open CloseRule (cut)
open FoldTables (coarseFoldPart0)
open Growth1324.Upper.Data.Sites.Coarse.Direct (coarseDirectPart0)

/-- One slot, from the row's record, the site's features and the lane's coefficients. -/
def slotTest (R S L r l : ℕ) : Bool :=
  decide (valueAt 128 (93+l) (2^127) R =
      rd 30 .nearest ((2^30-424128020) * valueAt 128 l (2^127) R) +
        rd 60 .nearest (total 10 fun j =>
          valueAt 44 j (2^42) S * valueAt 128 (10*r+j) (2^127) L) ∧
    (valueAt 128 (93+l) (2^127) R).natAbs < 2^90)

/-- The 92 slots of one row, for any three words in place of the tables. -/
def rowTest (outputs features direct z : ℕ) : Bool :=
  strict (cut outputs (128*185) z) fun R => strict (cut features (44*26) (z/8)) fun S =>
    strict (z%8) fun r => each (fun l =>
      strict (cut direct (128*80) l) fun L => slotTest R S L r l) 92

/-- The real row 0 passes. -/
theorem row_00 : rowTest coarseFoldPart0 _root_.Tables.phiPart0 coarseDirectPart0 0 = true := by
  decide +kernel

/-- The real row 21, which the two alterations below start from, passes. -/
theorem row_21 : rowTest coarseFoldPart0 _root_.Tables.phiPart0 coarseDirectPart0 21 = true := by
  decide +kernel

/-- Row 21, lane 40: the last bit of the stored output. -/
theorem output_refused : rowTest (coarseFoldPart0 ^^^ 2^(128*(185*21+93+40)))
    _root_.Tables.phiPart0 coarseDirectPart0 21 = false := by decide +kernel

/-- Row 21, lane 40: one unit of the direct coefficient of feature 3. -/
theorem coefficient_refused : rowTest coarseFoldPart0 _root_.Tables.phiPart0
    (coarseDirectPart0 ^^^ 2^(128*(80*40+10*5+3)+60)) 21 = false := by decide +kernel

/-! A source word whose input is any other number than the packed fields. The shift of a word is
a parameter that none of its fields mentions, so it is given by name. -/

theorem input_refused {t count : ℕ} {f : Packed.Vec} {o : Packed.Mode} {n : ℤ}
    (ne : n ≠ Packed.pack 192 count f) :
    SliceGuard.check (RowSource.view (t := t) { wordOf t count f o with input := n }) =
      false := by
  apply Bool.eq_false_of_not_eq_true
  intro ok
  obtain ⟨_,h,_⟩ := (check_iff _).mp ok
  have a : n = Packed.pack 192 count
      (RowSource.view (t := t) { wordOf t count f o with input := n }).fields := h
  have e : Packed.pack 192 count
      (RowSource.view (t := t) { wordOf t count f o with input := n }).fields =
        Packed.pack 192 count f := by
    refine Packed.pack_eq fun j hj => ?_
    have b := PriceRange.cell_in (t := t) (count := count) (f := f) (o := o) hj
    exact congrArg Prod.fst b
  exact ne (a.trans e)

/-- The same for the mask. -/
theorem mask_refused {t count : ℕ} {f : Packed.Vec} {o : Packed.Mode} {n : ℕ}
    (ne : n ≠ Packed.low 192 count t) :
    SliceGuard.check (RowSource.view (t := t) { wordOf t count f o with mask := n }) =
      false := by
  apply Bool.eq_false_of_not_eq_true
  intro ok
  obtain ⟨_,_,_,_,h,_⟩ := (check_iff _).mp ok
  exact ne h

/-- A codec row of any tier with one wrong direct word fails the source check. -/
theorem row_refused {k m : ℕ} {φ M d c F : Bank} (pos : 0 < m) (z : ℕ) {n : ℤ}
    (ne : n ≠ Packed.pack 192 m (dotAt φ d k (z/8) (z%8))) :
    RowSource.rowCheck (m := m) (t := 30) { rowOf φ M d c F k m z with
      dot := { (rowOf φ M d c F k m z).dot with input := n } } = false := by
  apply Bool.eq_false_of_not_eq_true
  intro ok
  have h := (Bool.and_eq_true_iff.mp ok).1
  rw [ite_eq_left pos] at h
  have s : SliceGuard.check (RowSource.view (t := 60)
      { wordOf 60 m (dotAt φ d k (z/8) (z%8)) .nearest with input := n }) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  exact Bool.false_ne_true ((input_refused ne).symm.trans s)

#print axioms output_refused
#print axioms coefficient_refused
#print axioms input_refused
#print axioms mask_refused
#print axioms row_refused
end RealTables
