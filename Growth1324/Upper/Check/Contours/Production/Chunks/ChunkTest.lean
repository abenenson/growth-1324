import Growth1324.Upper.Check.Contours.Production.SharedFacts

/-! What the test of one contour chunk says, for all chunks. -/
namespace RealPacket
open RealWalk

/-- Contour chunk `j` with `n` states: every record passes, and the walk leads from the cursor before
its first state to the cursor after its last one. -/
def Good (j n : ℕ) : Prop :=
  (∀ i, 256*j ≤ i → i < 256*j+n →
    good RealWalk.real (qOf (RealWalk.real.node 10)) i = true) ∧
  hop RealWalk.real n (256*j) (cut RealWalk.real (256*j)) = some (cut RealWalk.real (256*j+n))

theorem good_full {j : ℕ} (a : part RealWalk.real (256*j) 64 = true)
    (b : part RealWalk.real (256*j+64) 64 = true) (c : part RealWalk.real (256*j+128) 64 = true)
    (d : part RealWalk.real (256*j+192) 64 = true)
    (w : hop RealWalk.real 256 (256*j) (cut RealWalk.real (256*j)) =
      some (cut RealWalk.real (256*j+256))) : Good j 256 := by
  refine ⟨fun i l r => ?_,w⟩
  by_cases x : i < 256*j+64
  · exact part_ok a l x
  by_cases y : i < 256*j+128
  · exact part_ok b (by omega) (by omega)
  by_cases z : i < 256*j+192
  · exact part_ok c (by omega) (by omega)
  exact part_ok d (by omega) (by omega)

/-- The last chunk has 162 states. -/
theorem good_last {j : ℕ} (a : part RealWalk.real (256*j) 64 = true)
    (b : part RealWalk.real (256*j+64) 64 = true) (c : part RealWalk.real (256*j+128) 34 = true)
    (w : hop RealWalk.real 162 (256*j) (cut RealWalk.real (256*j)) =
      some (cut RealWalk.real (256*j+162))) : Good j 162 := by
  refine ⟨fun i l r => ?_,w⟩
  by_cases x : i < 256*j+64
  · exact part_ok a l x
  by_cases y : i < 256*j+128
  · exact part_ok b (by omega) (by omega)
  exact part_ok c (by omega) (by omega)

end RealPacket
