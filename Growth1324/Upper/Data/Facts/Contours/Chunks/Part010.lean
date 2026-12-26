import Growth1324.Upper.Check.Contours.Production.Chunks.ChunkTest

/-! Contour chunks 41 to 44. -/
namespace RealPacket.Chunks
open RealWalk

theorem c41a : part RealWalk.real (256*41) 64 = true := by decide +kernel
theorem c41b : part RealWalk.real (256*41+64) 64 = true := by decide +kernel
theorem c41c : part RealWalk.real (256*41+128) 64 = true := by decide +kernel
theorem c41d : part RealWalk.real (256*41+192) 64 = true := by decide +kernel
theorem c41w : hop RealWalk.real 256 (256*41) (cut RealWalk.real (256*41)) =
    some (cut RealWalk.real (256*41+256)) := by decide +kernel
theorem chunk41 : Good 41 256 := good_full c41a c41b c41c c41d c41w

theorem c42a : part RealWalk.real (256*42) 64 = true := by decide +kernel
theorem c42b : part RealWalk.real (256*42+64) 64 = true := by decide +kernel
theorem c42c : part RealWalk.real (256*42+128) 64 = true := by decide +kernel
theorem c42d : part RealWalk.real (256*42+192) 64 = true := by decide +kernel
theorem c42w : hop RealWalk.real 256 (256*42) (cut RealWalk.real (256*42)) =
    some (cut RealWalk.real (256*42+256)) := by decide +kernel
theorem chunk42 : Good 42 256 := good_full c42a c42b c42c c42d c42w

theorem c43a : part RealWalk.real (256*43) 64 = true := by decide +kernel
theorem c43b : part RealWalk.real (256*43+64) 64 = true := by decide +kernel
theorem c43c : part RealWalk.real (256*43+128) 64 = true := by decide +kernel
theorem c43d : part RealWalk.real (256*43+192) 64 = true := by decide +kernel
theorem c43w : hop RealWalk.real 256 (256*43) (cut RealWalk.real (256*43)) =
    some (cut RealWalk.real (256*43+256)) := by decide +kernel
theorem chunk43 : Good 43 256 := good_full c43a c43b c43c c43d c43w

theorem c44a : part RealWalk.real (256*44) 64 = true := by decide +kernel
theorem c44b : part RealWalk.real (256*44+64) 64 = true := by decide +kernel
theorem c44c : part RealWalk.real (256*44+128) 64 = true := by decide +kernel
theorem c44d : part RealWalk.real (256*44+192) 64 = true := by decide +kernel
theorem c44w : hop RealWalk.real 256 (256*44) (cut RealWalk.real (256*44)) =
    some (cut RealWalk.real (256*44+256)) := by decide +kernel
theorem chunk44 : Good 44 256 := good_full c44a c44b c44c c44d c44w

end RealPacket.Chunks
