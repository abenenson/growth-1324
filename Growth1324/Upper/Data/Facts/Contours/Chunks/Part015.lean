import Growth1324.Upper.Check.Contours.Production.Chunks.ChunkTest

/-! Contour chunks 61 to 64. -/
namespace RealPacket.Chunks
open RealWalk

theorem c61a : part RealWalk.real (256*61) 64 = true := by decide +kernel
theorem c61b : part RealWalk.real (256*61+64) 64 = true := by decide +kernel
theorem c61c : part RealWalk.real (256*61+128) 64 = true := by decide +kernel
theorem c61d : part RealWalk.real (256*61+192) 64 = true := by decide +kernel
theorem c61w : hop RealWalk.real 256 (256*61) (cut RealWalk.real (256*61)) =
    some (cut RealWalk.real (256*61+256)) := by decide +kernel
theorem chunk61 : Good 61 256 := good_full c61a c61b c61c c61d c61w

theorem c62a : part RealWalk.real (256*62) 64 = true := by decide +kernel
theorem c62b : part RealWalk.real (256*62+64) 64 = true := by decide +kernel
theorem c62c : part RealWalk.real (256*62+128) 64 = true := by decide +kernel
theorem c62d : part RealWalk.real (256*62+192) 64 = true := by decide +kernel
theorem c62w : hop RealWalk.real 256 (256*62) (cut RealWalk.real (256*62)) =
    some (cut RealWalk.real (256*62+256)) := by decide +kernel
theorem chunk62 : Good 62 256 := good_full c62a c62b c62c c62d c62w

theorem c63a : part RealWalk.real (256*63) 64 = true := by decide +kernel
theorem c63b : part RealWalk.real (256*63+64) 64 = true := by decide +kernel
theorem c63c : part RealWalk.real (256*63+128) 64 = true := by decide +kernel
theorem c63d : part RealWalk.real (256*63+192) 64 = true := by decide +kernel
theorem c63w : hop RealWalk.real 256 (256*63) (cut RealWalk.real (256*63)) =
    some (cut RealWalk.real (256*63+256)) := by decide +kernel
theorem chunk63 : Good 63 256 := good_full c63a c63b c63c c63d c63w

theorem c64a : part RealWalk.real (256*64) 64 = true := by decide +kernel
theorem c64b : part RealWalk.real (256*64+64) 64 = true := by decide +kernel
theorem c64c : part RealWalk.real (256*64+128) 64 = true := by decide +kernel
theorem c64d : part RealWalk.real (256*64+192) 64 = true := by decide +kernel
theorem c64w : hop RealWalk.real 256 (256*64) (cut RealWalk.real (256*64)) =
    some (cut RealWalk.real (256*64+256)) := by decide +kernel
theorem chunk64 : Good 64 256 := good_full c64a c64b c64c c64d c64w

end RealPacket.Chunks
