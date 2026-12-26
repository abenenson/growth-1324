import Growth1324.Upper.Check.Contours.Production.Chunks.ChunkTest

/-! Contour chunks 20 to 23. -/
namespace RealPacket.Chunks
open RealWalk

theorem c20a : part RealWalk.real (256*20) 64 = true := by decide +kernel
theorem c20b : part RealWalk.real (256*20+64) 64 = true := by decide +kernel
theorem c20c : part RealWalk.real (256*20+128) 64 = true := by decide +kernel
theorem c20d : part RealWalk.real (256*20+192) 64 = true := by decide +kernel
theorem c20w : hop RealWalk.real 256 (256*20) (cut RealWalk.real (256*20)) =
    some (cut RealWalk.real (256*20+256)) := by decide +kernel
theorem chunk20 : Good 20 256 := good_full c20a c20b c20c c20d c20w

theorem c21a : part RealWalk.real (256*21) 64 = true := by decide +kernel
theorem c21b : part RealWalk.real (256*21+64) 64 = true := by decide +kernel
theorem c21c : part RealWalk.real (256*21+128) 64 = true := by decide +kernel
theorem c21d : part RealWalk.real (256*21+192) 64 = true := by decide +kernel
theorem c21w : hop RealWalk.real 256 (256*21) (cut RealWalk.real (256*21)) =
    some (cut RealWalk.real (256*21+256)) := by decide +kernel
theorem chunk21 : Good 21 256 := good_full c21a c21b c21c c21d c21w

theorem c22a : part RealWalk.real (256*22) 64 = true := by decide +kernel
theorem c22b : part RealWalk.real (256*22+64) 64 = true := by decide +kernel
theorem c22c : part RealWalk.real (256*22+128) 64 = true := by decide +kernel
theorem c22d : part RealWalk.real (256*22+192) 64 = true := by decide +kernel
theorem c22w : hop RealWalk.real 256 (256*22) (cut RealWalk.real (256*22)) =
    some (cut RealWalk.real (256*22+256)) := by decide +kernel
theorem chunk22 : Good 22 256 := good_full c22a c22b c22c c22d c22w

theorem c23a : part RealWalk.real (256*23) 64 = true := by decide +kernel
theorem c23b : part RealWalk.real (256*23+64) 64 = true := by decide +kernel
theorem c23c : part RealWalk.real (256*23+128) 64 = true := by decide +kernel
theorem c23d : part RealWalk.real (256*23+192) 64 = true := by decide +kernel
theorem c23w : hop RealWalk.real 256 (256*23) (cut RealWalk.real (256*23)) =
    some (cut RealWalk.real (256*23+256)) := by decide +kernel
theorem chunk23 : Good 23 256 := good_full c23a c23b c23c c23d c23w

end RealPacket.Chunks
