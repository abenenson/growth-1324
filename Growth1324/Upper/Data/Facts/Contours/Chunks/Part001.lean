import Growth1324.Upper.Check.Contours.Production.Chunks.ChunkTest

/-! Contour chunks 4 to 7. -/
namespace RealPacket.Chunks
open RealWalk

theorem c4a : part RealWalk.real (256*4) 64 = true := by decide +kernel
theorem c4b : part RealWalk.real (256*4+64) 64 = true := by decide +kernel
theorem c4c : part RealWalk.real (256*4+128) 64 = true := by decide +kernel
theorem c4d : part RealWalk.real (256*4+192) 64 = true := by decide +kernel
theorem c4w : hop RealWalk.real 256 (256*4) (cut RealWalk.real (256*4)) =
    some (cut RealWalk.real (256*4+256)) := by decide +kernel
theorem chunk4 : Good 4 256 := good_full c4a c4b c4c c4d c4w

theorem c5a : part RealWalk.real (256*5) 64 = true := by decide +kernel
theorem c5b : part RealWalk.real (256*5+64) 64 = true := by decide +kernel
theorem c5c : part RealWalk.real (256*5+128) 64 = true := by decide +kernel
theorem c5d : part RealWalk.real (256*5+192) 64 = true := by decide +kernel
theorem c5w : hop RealWalk.real 256 (256*5) (cut RealWalk.real (256*5)) =
    some (cut RealWalk.real (256*5+256)) := by decide +kernel
theorem chunk5 : Good 5 256 := good_full c5a c5b c5c c5d c5w

theorem c6a : part RealWalk.real (256*6) 64 = true := by decide +kernel
theorem c6b : part RealWalk.real (256*6+64) 64 = true := by decide +kernel
theorem c6c : part RealWalk.real (256*6+128) 64 = true := by decide +kernel
theorem c6d : part RealWalk.real (256*6+192) 64 = true := by decide +kernel
theorem c6w : hop RealWalk.real 256 (256*6) (cut RealWalk.real (256*6)) =
    some (cut RealWalk.real (256*6+256)) := by decide +kernel
theorem chunk6 : Good 6 256 := good_full c6a c6b c6c c6d c6w

theorem c7a : part RealWalk.real (256*7) 64 = true := by decide +kernel
theorem c7b : part RealWalk.real (256*7+64) 64 = true := by decide +kernel
theorem c7c : part RealWalk.real (256*7+128) 64 = true := by decide +kernel
theorem c7d : part RealWalk.real (256*7+192) 64 = true := by decide +kernel
theorem c7w : hop RealWalk.real 256 (256*7) (cut RealWalk.real (256*7)) =
    some (cut RealWalk.real (256*7+256)) := by decide +kernel
theorem chunk7 : Good 7 256 := good_full c7a c7b c7c c7d c7w

end RealPacket.Chunks
