import Growth1324.Upper.Check.Contours.Production.Chunks.ChunkTest

/-! Contour chunks 12 to 15. -/
namespace RealPacket.Chunks
open RealWalk

theorem c12a : part RealWalk.real (256*12) 64 = true := by decide +kernel
theorem c12b : part RealWalk.real (256*12+64) 64 = true := by decide +kernel
theorem c12c : part RealWalk.real (256*12+128) 64 = true := by decide +kernel
theorem c12d : part RealWalk.real (256*12+192) 64 = true := by decide +kernel
theorem c12w : hop RealWalk.real 256 (256*12) (cut RealWalk.real (256*12)) =
    some (cut RealWalk.real (256*12+256)) := by decide +kernel
theorem chunk12 : Good 12 256 := good_full c12a c12b c12c c12d c12w

theorem c13a : part RealWalk.real (256*13) 64 = true := by decide +kernel
theorem c13b : part RealWalk.real (256*13+64) 64 = true := by decide +kernel
theorem c13c : part RealWalk.real (256*13+128) 64 = true := by decide +kernel
theorem c13d : part RealWalk.real (256*13+192) 64 = true := by decide +kernel
theorem c13w : hop RealWalk.real 256 (256*13) (cut RealWalk.real (256*13)) =
    some (cut RealWalk.real (256*13+256)) := by decide +kernel
theorem chunk13 : Good 13 256 := good_full c13a c13b c13c c13d c13w

theorem c14a : part RealWalk.real (256*14) 64 = true := by decide +kernel
theorem c14b : part RealWalk.real (256*14+64) 64 = true := by decide +kernel
theorem c14c : part RealWalk.real (256*14+128) 64 = true := by decide +kernel
theorem c14d : part RealWalk.real (256*14+192) 64 = true := by decide +kernel
theorem c14w : hop RealWalk.real 256 (256*14) (cut RealWalk.real (256*14)) =
    some (cut RealWalk.real (256*14+256)) := by decide +kernel
theorem chunk14 : Good 14 256 := good_full c14a c14b c14c c14d c14w

theorem c15a : part RealWalk.real (256*15) 64 = true := by decide +kernel
theorem c15b : part RealWalk.real (256*15+64) 64 = true := by decide +kernel
theorem c15c : part RealWalk.real (256*15+128) 64 = true := by decide +kernel
theorem c15d : part RealWalk.real (256*15+192) 64 = true := by decide +kernel
theorem c15w : hop RealWalk.real 256 (256*15) (cut RealWalk.real (256*15)) =
    some (cut RealWalk.real (256*15+256)) := by decide +kernel
theorem chunk15 : Good 15 256 := good_full c15a c15b c15c c15d c15w

end RealPacket.Chunks
