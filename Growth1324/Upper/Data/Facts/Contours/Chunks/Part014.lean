import Growth1324.Upper.Check.Contours.Production.Chunks.ChunkTest

/-! Contour chunks 57 to 60. -/
namespace RealPacket.Chunks
open RealWalk

theorem c57a : part RealWalk.real (256*57) 64 = true := by decide +kernel
theorem c57b : part RealWalk.real (256*57+64) 64 = true := by decide +kernel
theorem c57c : part RealWalk.real (256*57+128) 64 = true := by decide +kernel
theorem c57d : part RealWalk.real (256*57+192) 64 = true := by decide +kernel
theorem c57w : hop RealWalk.real 256 (256*57) (cut RealWalk.real (256*57)) =
    some (cut RealWalk.real (256*57+256)) := by decide +kernel
theorem chunk57 : Good 57 256 := good_full c57a c57b c57c c57d c57w

theorem c58a : part RealWalk.real (256*58) 64 = true := by decide +kernel
theorem c58b : part RealWalk.real (256*58+64) 64 = true := by decide +kernel
theorem c58c : part RealWalk.real (256*58+128) 64 = true := by decide +kernel
theorem c58d : part RealWalk.real (256*58+192) 64 = true := by decide +kernel
theorem c58w : hop RealWalk.real 256 (256*58) (cut RealWalk.real (256*58)) =
    some (cut RealWalk.real (256*58+256)) := by decide +kernel
theorem chunk58 : Good 58 256 := good_full c58a c58b c58c c58d c58w

theorem c59a : part RealWalk.real (256*59) 64 = true := by decide +kernel
theorem c59b : part RealWalk.real (256*59+64) 64 = true := by decide +kernel
theorem c59c : part RealWalk.real (256*59+128) 64 = true := by decide +kernel
theorem c59d : part RealWalk.real (256*59+192) 64 = true := by decide +kernel
theorem c59w : hop RealWalk.real 256 (256*59) (cut RealWalk.real (256*59)) =
    some (cut RealWalk.real (256*59+256)) := by decide +kernel
theorem chunk59 : Good 59 256 := good_full c59a c59b c59c c59d c59w

theorem c60a : part RealWalk.real (256*60) 64 = true := by decide +kernel
theorem c60b : part RealWalk.real (256*60+64) 64 = true := by decide +kernel
theorem c60c : part RealWalk.real (256*60+128) 64 = true := by decide +kernel
theorem c60d : part RealWalk.real (256*60+192) 64 = true := by decide +kernel
theorem c60w : hop RealWalk.real 256 (256*60) (cut RealWalk.real (256*60)) =
    some (cut RealWalk.real (256*60+256)) := by decide +kernel
theorem chunk60 : Good 60 256 := good_full c60a c60b c60c c60d c60w

end RealPacket.Chunks
