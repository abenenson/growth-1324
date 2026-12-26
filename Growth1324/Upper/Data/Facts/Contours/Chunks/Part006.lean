import Growth1324.Upper.Check.Contours.Production.Chunks.ChunkTest

/-! Contour chunks 24 and 26 to 28. Chunk 25 is checked separately in `SampleChunk`. -/
namespace RealPacket.Chunks
open RealWalk

theorem c24a : part RealWalk.real (256*24) 64 = true := by decide +kernel
theorem c24b : part RealWalk.real (256*24+64) 64 = true := by decide +kernel
theorem c24c : part RealWalk.real (256*24+128) 64 = true := by decide +kernel
theorem c24d : part RealWalk.real (256*24+192) 64 = true := by decide +kernel
theorem c24w : hop RealWalk.real 256 (256*24) (cut RealWalk.real (256*24)) =
    some (cut RealWalk.real (256*24+256)) := by decide +kernel
theorem chunk24 : Good 24 256 := good_full c24a c24b c24c c24d c24w

theorem c26a : part RealWalk.real (256*26) 64 = true := by decide +kernel
theorem c26b : part RealWalk.real (256*26+64) 64 = true := by decide +kernel
theorem c26c : part RealWalk.real (256*26+128) 64 = true := by decide +kernel
theorem c26d : part RealWalk.real (256*26+192) 64 = true := by decide +kernel
theorem c26w : hop RealWalk.real 256 (256*26) (cut RealWalk.real (256*26)) =
    some (cut RealWalk.real (256*26+256)) := by decide +kernel
theorem chunk26 : Good 26 256 := good_full c26a c26b c26c c26d c26w

theorem c27a : part RealWalk.real (256*27) 64 = true := by decide +kernel
theorem c27b : part RealWalk.real (256*27+64) 64 = true := by decide +kernel
theorem c27c : part RealWalk.real (256*27+128) 64 = true := by decide +kernel
theorem c27d : part RealWalk.real (256*27+192) 64 = true := by decide +kernel
theorem c27w : hop RealWalk.real 256 (256*27) (cut RealWalk.real (256*27)) =
    some (cut RealWalk.real (256*27+256)) := by decide +kernel
theorem chunk27 : Good 27 256 := good_full c27a c27b c27c c27d c27w

theorem c28a : part RealWalk.real (256*28) 64 = true := by decide +kernel
theorem c28b : part RealWalk.real (256*28+64) 64 = true := by decide +kernel
theorem c28c : part RealWalk.real (256*28+128) 64 = true := by decide +kernel
theorem c28d : part RealWalk.real (256*28+192) 64 = true := by decide +kernel
theorem c28w : hop RealWalk.real 256 (256*28) (cut RealWalk.real (256*28)) =
    some (cut RealWalk.real (256*28+256)) := by decide +kernel
theorem chunk28 : Good 28 256 := good_full c28a c28b c28c c28d c28w

end RealPacket.Chunks
