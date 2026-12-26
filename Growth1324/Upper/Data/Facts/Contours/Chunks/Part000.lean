import Growth1324.Upper.Check.Contours.Production.Chunks.ChunkTest

/-! Contour chunks 0 to 3. -/
namespace RealPacket.Chunks
open RealWalk

theorem c0a : part RealWalk.real (256*0) 64 = true := by decide +kernel
theorem c0b : part RealWalk.real (256*0+64) 64 = true := by decide +kernel
theorem c0c : part RealWalk.real (256*0+128) 64 = true := by decide +kernel
theorem c0d : part RealWalk.real (256*0+192) 64 = true := by decide +kernel
theorem c0w : hop RealWalk.real 256 (256*0) (cut RealWalk.real (256*0)) =
    some (cut RealWalk.real (256*0+256)) := by decide +kernel
theorem chunk0 : Good 0 256 := good_full c0a c0b c0c c0d c0w

theorem c1a : part RealWalk.real (256*1) 64 = true := by decide +kernel
theorem c1b : part RealWalk.real (256*1+64) 64 = true := by decide +kernel
theorem c1c : part RealWalk.real (256*1+128) 64 = true := by decide +kernel
theorem c1d : part RealWalk.real (256*1+192) 64 = true := by decide +kernel
theorem c1w : hop RealWalk.real 256 (256*1) (cut RealWalk.real (256*1)) =
    some (cut RealWalk.real (256*1+256)) := by decide +kernel
theorem chunk1 : Good 1 256 := good_full c1a c1b c1c c1d c1w

theorem c2a : part RealWalk.real (256*2) 64 = true := by decide +kernel
theorem c2b : part RealWalk.real (256*2+64) 64 = true := by decide +kernel
theorem c2c : part RealWalk.real (256*2+128) 64 = true := by decide +kernel
theorem c2d : part RealWalk.real (256*2+192) 64 = true := by decide +kernel
theorem c2w : hop RealWalk.real 256 (256*2) (cut RealWalk.real (256*2)) =
    some (cut RealWalk.real (256*2+256)) := by decide +kernel
theorem chunk2 : Good 2 256 := good_full c2a c2b c2c c2d c2w

theorem c3a : part RealWalk.real (256*3) 64 = true := by decide +kernel
theorem c3b : part RealWalk.real (256*3+64) 64 = true := by decide +kernel
theorem c3c : part RealWalk.real (256*3+128) 64 = true := by decide +kernel
theorem c3d : part RealWalk.real (256*3+192) 64 = true := by decide +kernel
theorem c3w : hop RealWalk.real 256 (256*3) (cut RealWalk.real (256*3)) =
    some (cut RealWalk.real (256*3+256)) := by decide +kernel
theorem chunk3 : Good 3 256 := good_full c3a c3b c3c c3d c3w

end RealPacket.Chunks
