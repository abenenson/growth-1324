import Growth1324.Upper.Check.Contours.Production.Chunks.ChunkTest

/-! Contour chunks 53 to 56. -/
namespace RealPacket.Chunks
open RealWalk

theorem c53a : part RealWalk.real (256*53) 64 = true := by decide +kernel
theorem c53b : part RealWalk.real (256*53+64) 64 = true := by decide +kernel
theorem c53c : part RealWalk.real (256*53+128) 64 = true := by decide +kernel
theorem c53d : part RealWalk.real (256*53+192) 64 = true := by decide +kernel
theorem c53w : hop RealWalk.real 256 (256*53) (cut RealWalk.real (256*53)) =
    some (cut RealWalk.real (256*53+256)) := by decide +kernel
theorem chunk53 : Good 53 256 := good_full c53a c53b c53c c53d c53w

theorem c54a : part RealWalk.real (256*54) 64 = true := by decide +kernel
theorem c54b : part RealWalk.real (256*54+64) 64 = true := by decide +kernel
theorem c54c : part RealWalk.real (256*54+128) 64 = true := by decide +kernel
theorem c54d : part RealWalk.real (256*54+192) 64 = true := by decide +kernel
theorem c54w : hop RealWalk.real 256 (256*54) (cut RealWalk.real (256*54)) =
    some (cut RealWalk.real (256*54+256)) := by decide +kernel
theorem chunk54 : Good 54 256 := good_full c54a c54b c54c c54d c54w

theorem c55a : part RealWalk.real (256*55) 64 = true := by decide +kernel
theorem c55b : part RealWalk.real (256*55+64) 64 = true := by decide +kernel
theorem c55c : part RealWalk.real (256*55+128) 64 = true := by decide +kernel
theorem c55d : part RealWalk.real (256*55+192) 64 = true := by decide +kernel
theorem c55w : hop RealWalk.real 256 (256*55) (cut RealWalk.real (256*55)) =
    some (cut RealWalk.real (256*55+256)) := by decide +kernel
theorem chunk55 : Good 55 256 := good_full c55a c55b c55c c55d c55w

theorem c56a : part RealWalk.real (256*56) 64 = true := by decide +kernel
theorem c56b : part RealWalk.real (256*56+64) 64 = true := by decide +kernel
theorem c56c : part RealWalk.real (256*56+128) 64 = true := by decide +kernel
theorem c56d : part RealWalk.real (256*56+192) 64 = true := by decide +kernel
theorem c56w : hop RealWalk.real 256 (256*56) (cut RealWalk.real (256*56)) =
    some (cut RealWalk.real (256*56+256)) := by decide +kernel
theorem chunk56 : Good 56 256 := good_full c56a c56b c56c c56d c56w

end RealPacket.Chunks
