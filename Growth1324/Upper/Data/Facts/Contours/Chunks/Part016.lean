import Growth1324.Upper.Check.Contours.Production.Chunks.ChunkTest

/-! Contour chunks 65 to 68. -/
namespace RealPacket.Chunks
open RealWalk

theorem c65a : part RealWalk.real (256*65) 64 = true := by decide +kernel
theorem c65b : part RealWalk.real (256*65+64) 64 = true := by decide +kernel
theorem c65c : part RealWalk.real (256*65+128) 64 = true := by decide +kernel
theorem c65d : part RealWalk.real (256*65+192) 64 = true := by decide +kernel
theorem c65w : hop RealWalk.real 256 (256*65) (cut RealWalk.real (256*65)) =
    some (cut RealWalk.real (256*65+256)) := by decide +kernel
theorem chunk65 : Good 65 256 := good_full c65a c65b c65c c65d c65w

theorem c66a : part RealWalk.real (256*66) 64 = true := by decide +kernel
theorem c66b : part RealWalk.real (256*66+64) 64 = true := by decide +kernel
theorem c66c : part RealWalk.real (256*66+128) 64 = true := by decide +kernel
theorem c66d : part RealWalk.real (256*66+192) 64 = true := by decide +kernel
theorem c66w : hop RealWalk.real 256 (256*66) (cut RealWalk.real (256*66)) =
    some (cut RealWalk.real (256*66+256)) := by decide +kernel
theorem chunk66 : Good 66 256 := good_full c66a c66b c66c c66d c66w

theorem c67a : part RealWalk.real (256*67) 64 = true := by decide +kernel
theorem c67b : part RealWalk.real (256*67+64) 64 = true := by decide +kernel
theorem c67c : part RealWalk.real (256*67+128) 64 = true := by decide +kernel
theorem c67d : part RealWalk.real (256*67+192) 64 = true := by decide +kernel
theorem c67w : hop RealWalk.real 256 (256*67) (cut RealWalk.real (256*67)) =
    some (cut RealWalk.real (256*67+256)) := by decide +kernel
theorem chunk67 : Good 67 256 := good_full c67a c67b c67c c67d c67w

theorem c68a : part RealWalk.real (256*68) 64 = true := by decide +kernel
theorem c68b : part RealWalk.real (256*68+64) 64 = true := by decide +kernel
theorem c68c : part RealWalk.real (256*68+128) 64 = true := by decide +kernel
theorem c68d : part RealWalk.real (256*68+192) 64 = true := by decide +kernel
theorem c68w : hop RealWalk.real 256 (256*68) (cut RealWalk.real (256*68)) =
    some (cut RealWalk.real (256*68+256)) := by decide +kernel
theorem chunk68 : Good 68 256 := good_full c68a c68b c68c c68d c68w

end RealPacket.Chunks
