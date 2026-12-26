import Growth1324.Upper.Check.Contours.Production.Chunks.ChunkTest

/-! Contour chunks 49 to 52. -/
namespace RealPacket.Chunks
open RealWalk

theorem c49a : part RealWalk.real (256*49) 64 = true := by decide +kernel
theorem c49b : part RealWalk.real (256*49+64) 64 = true := by decide +kernel
theorem c49c : part RealWalk.real (256*49+128) 64 = true := by decide +kernel
theorem c49d : part RealWalk.real (256*49+192) 64 = true := by decide +kernel
theorem c49w : hop RealWalk.real 256 (256*49) (cut RealWalk.real (256*49)) =
    some (cut RealWalk.real (256*49+256)) := by decide +kernel
theorem chunk49 : Good 49 256 := good_full c49a c49b c49c c49d c49w

theorem c50a : part RealWalk.real (256*50) 64 = true := by decide +kernel
theorem c50b : part RealWalk.real (256*50+64) 64 = true := by decide +kernel
theorem c50c : part RealWalk.real (256*50+128) 64 = true := by decide +kernel
theorem c50d : part RealWalk.real (256*50+192) 64 = true := by decide +kernel
theorem c50w : hop RealWalk.real 256 (256*50) (cut RealWalk.real (256*50)) =
    some (cut RealWalk.real (256*50+256)) := by decide +kernel
theorem chunk50 : Good 50 256 := good_full c50a c50b c50c c50d c50w

theorem c51a : part RealWalk.real (256*51) 64 = true := by decide +kernel
theorem c51b : part RealWalk.real (256*51+64) 64 = true := by decide +kernel
theorem c51c : part RealWalk.real (256*51+128) 64 = true := by decide +kernel
theorem c51d : part RealWalk.real (256*51+192) 64 = true := by decide +kernel
theorem c51w : hop RealWalk.real 256 (256*51) (cut RealWalk.real (256*51)) =
    some (cut RealWalk.real (256*51+256)) := by decide +kernel
theorem chunk51 : Good 51 256 := good_full c51a c51b c51c c51d c51w

theorem c52a : part RealWalk.real (256*52) 64 = true := by decide +kernel
theorem c52b : part RealWalk.real (256*52+64) 64 = true := by decide +kernel
theorem c52c : part RealWalk.real (256*52+128) 64 = true := by decide +kernel
theorem c52d : part RealWalk.real (256*52+192) 64 = true := by decide +kernel
theorem c52w : hop RealWalk.real 256 (256*52) (cut RealWalk.real (256*52)) =
    some (cut RealWalk.real (256*52+256)) := by decide +kernel
theorem chunk52 : Good 52 256 := good_full c52a c52b c52c c52d c52w

end RealPacket.Chunks
