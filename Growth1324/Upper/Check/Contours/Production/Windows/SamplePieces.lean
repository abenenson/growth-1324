import Growth1324.Upper.Check.Contours.Production.Checkpoints.FineStep

/-! Fine window 25, states 6400 to 6655, in four pieces of 64 states. Each piece starts at the cursor
that the table gives for its first state and ends at the cursor of the next piece. Each equality
has its own `by decide +kernel` proof. -/
namespace RealPacket

theorem piece25_a : walkF 64 6400 (cutF 6400) = some (cutF 6464) := by decide +kernel
theorem piece25_b : walkF 64 6464 (cutF 6464) = some (cutF 6528) := by decide +kernel
theorem piece25_c : walkF 64 6528 (cutF 6528) = some (cutF 6592) := by decide +kernel
theorem piece25_d : walkF 64 6592 (cutF 6592) = some (cutF 6656) := by decide +kernel

/-- Every fold part that the window reads is in the list. -/
theorem covered25 : ((List.range 256).all fun j => covered (6400+j)) = true := by decide +kernel

/-- From the cursor before state 6400 to the cursor before state 6656. -/
theorem walk25 : walkF 256 6400 (cutF 6400) = some (cutF 6656) :=
  hopW_add (m := 64) (n := 192) piece25_a
    (hopW_add (m := 64) (n := 128) piece25_b (hopW_add (m := 64) (n := 64) piece25_c piece25_d))

end RealPacket
