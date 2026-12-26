import Growth1324.Upper.Check.Contours.Production.SharedFacts

/-! Contour chunk 25 covers states 6400 through 6655. Its third block includes state 6581. -/
namespace RealWalk
open ContourParts

theorem chunk25_a : part real 6400 64 = true := by decide +kernel
theorem chunk25_b : part real 6464 64 = true := by decide +kernel
theorem chunk25_c : part real 6528 64 = true := by decide +kernel
theorem chunk25_d : part real 6592 64 = true := by decide +kernel

/-- From the cursor before state 6400 to the cursor before state 6656, both read from the table. -/
theorem chunk25_walk : hop real 256 6400 (cut real 6400) = some (cut real 6656) := by decide +kernel

theorem ticket25 (x : Sharded.Input) (S : Supplied real Tables.phi x) :
    Ticket x (dir real) 256 6400 256 (cursor 6400) (cursor 6656) := by
  refine ticket_ok S phi_small (by decide) (by decide) (by decide) chunk25_walk fun j l r => ?_
  rw [first x S]
  by_cases a : j < 6464
  · exact part_ok chunk25_a l (by omega)
  by_cases b : j < 6528
  · exact part_ok chunk25_b (by omega) (by omega)
  by_cases c : j < 6592
  · exact part_ok chunk25_c (by omega) (by omega)
  exact part_ok chunk25_d (by omega) (by omega)

/-- The output cursor of this chunk is the input cursor of the next one. -/
theorem link25 (x : Sharded.Input) (S : Supplied real Tables.phi x) {ns : List ℕ}
    (rest : Batch x (dir real) 256 6656 (cursor 6656) ns) :
    Batch x (dir real) 256 6400 (cursor 6400) (256 :: ns) :=
  .join (ticket25 x S) rest

end RealWalk
