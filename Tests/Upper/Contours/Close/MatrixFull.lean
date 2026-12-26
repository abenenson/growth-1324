import Tests.Upper.Contours.Close.Length

/-! Both packed close matrices have the lengths specified by their headers.

`natCoef_eq` compares a record number with that count only. `Full` tests the two ends of a stored
number: the last record is there and nothing lies above it. It does not see a blank record in the
middle. -/
namespace Tables

theorem fineClose_full : Full 128 27840 (fineClose.parts.get 0 0 0) := by decide +kernel
theorem coarseClose_full : Full 128 7360 (coarseClose.parts.get 0 0 0) := by decide +kernel

/-- A close matrix that has lost its last record is refused. -/
theorem fineClose_short : ¬ Full 128 27840 (fineClosePart0 % 2^(128*27839)) := by decide +kernel
theorem coarseClose_short : ¬ Full 128 7360 (coarseClosePart0 % 2^(128*7359)) := by
  decide +kernel

end Tables

#print axioms Tables.fineClose_full
#print axioms Tables.coarseClose_full
#print axioms Tables.fineClose_short
#print axioms Tables.coarseClose_short
