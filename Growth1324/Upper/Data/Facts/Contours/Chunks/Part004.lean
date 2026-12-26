import Growth1324.Upper.Check.Contours.Production.Chunks.ChunkTest

/-! Contour chunks 16 to 19. -/
namespace RealPacket.Chunks
open RealWalk

theorem c16a : part RealWalk.real (256*16) 64 = true := by decide +kernel
theorem c16b : part RealWalk.real (256*16+64) 64 = true := by decide +kernel
theorem c16c : part RealWalk.real (256*16+128) 64 = true := by decide +kernel
theorem c16d : part RealWalk.real (256*16+192) 64 = true := by decide +kernel
theorem c16w : hop RealWalk.real 256 (256*16) (cut RealWalk.real (256*16)) =
    some (cut RealWalk.real (256*16+256)) := by decide +kernel
theorem chunk16 : Good 16 256 := good_full c16a c16b c16c c16d c16w

theorem c17a : part RealWalk.real (256*17) 64 = true := by decide +kernel
theorem c17b : part RealWalk.real (256*17+64) 64 = true := by decide +kernel
theorem c17c : part RealWalk.real (256*17+128) 64 = true := by decide +kernel
theorem c17d : part RealWalk.real (256*17+192) 64 = true := by decide +kernel
theorem c17w : hop RealWalk.real 256 (256*17) (cut RealWalk.real (256*17)) =
    some (cut RealWalk.real (256*17+256)) := by decide +kernel
theorem chunk17 : Good 17 256 := good_full c17a c17b c17c c17d c17w

theorem c18a : part RealWalk.real (256*18) 64 = true := by decide +kernel
theorem c18b : part RealWalk.real (256*18+64) 64 = true := by decide +kernel
theorem c18c : part RealWalk.real (256*18+128) 64 = true := by decide +kernel
theorem c18d : part RealWalk.real (256*18+192) 64 = true := by decide +kernel
theorem c18w : hop RealWalk.real 256 (256*18) (cut RealWalk.real (256*18)) =
    some (cut RealWalk.real (256*18+256)) := by decide +kernel
theorem chunk18 : Good 18 256 := good_full c18a c18b c18c c18d c18w

theorem c19a : part RealWalk.real (256*19) 64 = true := by decide +kernel
theorem c19b : part RealWalk.real (256*19+64) 64 = true := by decide +kernel
theorem c19c : part RealWalk.real (256*19+128) 64 = true := by decide +kernel
theorem c19d : part RealWalk.real (256*19+192) 64 = true := by decide +kernel
theorem c19w : hop RealWalk.real 256 (256*19) (cut RealWalk.real (256*19)) =
    some (cut RealWalk.real (256*19+256)) := by decide +kernel
theorem chunk19 : Good 19 256 := good_full c19a c19b c19c c19d c19w

end RealPacket.Chunks
