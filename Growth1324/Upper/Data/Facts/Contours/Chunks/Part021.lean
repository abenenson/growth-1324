import Growth1324.Upper.Check.Contours.Production.Chunks.ChunkTest

/-! Contour chunks 85 to 88. -/
namespace RealPacket.Chunks
open RealWalk

theorem c85a : part RealWalk.real (256*85) 64 = true := by decide +kernel
theorem c85b : part RealWalk.real (256*85+64) 64 = true := by decide +kernel
theorem c85c : part RealWalk.real (256*85+128) 64 = true := by decide +kernel
theorem c85d : part RealWalk.real (256*85+192) 64 = true := by decide +kernel
theorem c85w : hop RealWalk.real 256 (256*85) (cut RealWalk.real (256*85)) =
    some (cut RealWalk.real (256*85+256)) := by decide +kernel
theorem chunk85 : Good 85 256 := good_full c85a c85b c85c c85d c85w

theorem c86a : part RealWalk.real (256*86) 64 = true := by decide +kernel
theorem c86b : part RealWalk.real (256*86+64) 64 = true := by decide +kernel
theorem c86c : part RealWalk.real (256*86+128) 64 = true := by decide +kernel
theorem c86d : part RealWalk.real (256*86+192) 64 = true := by decide +kernel
theorem c86w : hop RealWalk.real 256 (256*86) (cut RealWalk.real (256*86)) =
    some (cut RealWalk.real (256*86+256)) := by decide +kernel
theorem chunk86 : Good 86 256 := good_full c86a c86b c86c c86d c86w

theorem c87a : part RealWalk.real (256*87) 64 = true := by decide +kernel
theorem c87b : part RealWalk.real (256*87+64) 64 = true := by decide +kernel
theorem c87c : part RealWalk.real (256*87+128) 64 = true := by decide +kernel
theorem c87d : part RealWalk.real (256*87+192) 64 = true := by decide +kernel
theorem c87w : hop RealWalk.real 256 (256*87) (cut RealWalk.real (256*87)) =
    some (cut RealWalk.real (256*87+256)) := by decide +kernel
theorem chunk87 : Good 87 256 := good_full c87a c87b c87c c87d c87w

theorem c88a : part RealWalk.real (256*88) 64 = true := by decide +kernel
theorem c88b : part RealWalk.real (256*88+64) 64 = true := by decide +kernel
theorem c88c : part RealWalk.real (256*88+128) 64 = true := by decide +kernel
theorem c88d : part RealWalk.real (256*88+192) 64 = true := by decide +kernel
theorem c88w : hop RealWalk.real 256 (256*88) (cut RealWalk.real (256*88)) =
    some (cut RealWalk.real (256*88+256)) := by decide +kernel
theorem chunk88 : Good 88 256 := good_full c88a c88b c88c c88d c88w

end RealPacket.Chunks
