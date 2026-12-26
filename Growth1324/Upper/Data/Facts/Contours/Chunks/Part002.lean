import Growth1324.Upper.Check.Contours.Production.Chunks.ChunkTest

/-! Contour chunks 8 to 11. -/
namespace RealPacket.Chunks
open RealWalk

theorem c8a : part RealWalk.real (256*8) 64 = true := by decide +kernel
theorem c8b : part RealWalk.real (256*8+64) 64 = true := by decide +kernel
theorem c8c : part RealWalk.real (256*8+128) 64 = true := by decide +kernel
theorem c8d : part RealWalk.real (256*8+192) 64 = true := by decide +kernel
theorem c8w : hop RealWalk.real 256 (256*8) (cut RealWalk.real (256*8)) =
    some (cut RealWalk.real (256*8+256)) := by decide +kernel
theorem chunk8 : Good 8 256 := good_full c8a c8b c8c c8d c8w

theorem c9a : part RealWalk.real (256*9) 64 = true := by decide +kernel
theorem c9b : part RealWalk.real (256*9+64) 64 = true := by decide +kernel
theorem c9c : part RealWalk.real (256*9+128) 64 = true := by decide +kernel
theorem c9d : part RealWalk.real (256*9+192) 64 = true := by decide +kernel
theorem c9w : hop RealWalk.real 256 (256*9) (cut RealWalk.real (256*9)) =
    some (cut RealWalk.real (256*9+256)) := by decide +kernel
theorem chunk9 : Good 9 256 := good_full c9a c9b c9c c9d c9w

theorem c10a : part RealWalk.real (256*10) 64 = true := by decide +kernel
theorem c10b : part RealWalk.real (256*10+64) 64 = true := by decide +kernel
theorem c10c : part RealWalk.real (256*10+128) 64 = true := by decide +kernel
theorem c10d : part RealWalk.real (256*10+192) 64 = true := by decide +kernel
theorem c10w : hop RealWalk.real 256 (256*10) (cut RealWalk.real (256*10)) =
    some (cut RealWalk.real (256*10+256)) := by decide +kernel
theorem chunk10 : Good 10 256 := good_full c10a c10b c10c c10d c10w

theorem c11a : part RealWalk.real (256*11) 64 = true := by decide +kernel
theorem c11b : part RealWalk.real (256*11+64) 64 = true := by decide +kernel
theorem c11c : part RealWalk.real (256*11+128) 64 = true := by decide +kernel
theorem c11d : part RealWalk.real (256*11+192) 64 = true := by decide +kernel
theorem c11w : hop RealWalk.real 256 (256*11) (cut RealWalk.real (256*11)) =
    some (cut RealWalk.real (256*11+256)) := by decide +kernel
theorem chunk11 : Good 11 256 := good_full c11a c11b c11c c11d c11w

end RealPacket.Chunks
