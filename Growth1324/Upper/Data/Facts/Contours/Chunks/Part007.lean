import Growth1324.Upper.Check.Contours.Production.Chunks.ChunkTest

/-! Contour chunks 29 to 32. -/
namespace RealPacket.Chunks
open RealWalk

theorem c29a : part RealWalk.real (256*29) 64 = true := by decide +kernel
theorem c29b : part RealWalk.real (256*29+64) 64 = true := by decide +kernel
theorem c29c : part RealWalk.real (256*29+128) 64 = true := by decide +kernel
theorem c29d : part RealWalk.real (256*29+192) 64 = true := by decide +kernel
theorem c29w : hop RealWalk.real 256 (256*29) (cut RealWalk.real (256*29)) =
    some (cut RealWalk.real (256*29+256)) := by decide +kernel
theorem chunk29 : Good 29 256 := good_full c29a c29b c29c c29d c29w

theorem c30a : part RealWalk.real (256*30) 64 = true := by decide +kernel
theorem c30b : part RealWalk.real (256*30+64) 64 = true := by decide +kernel
theorem c30c : part RealWalk.real (256*30+128) 64 = true := by decide +kernel
theorem c30d : part RealWalk.real (256*30+192) 64 = true := by decide +kernel
theorem c30w : hop RealWalk.real 256 (256*30) (cut RealWalk.real (256*30)) =
    some (cut RealWalk.real (256*30+256)) := by decide +kernel
theorem chunk30 : Good 30 256 := good_full c30a c30b c30c c30d c30w

theorem c31a : part RealWalk.real (256*31) 64 = true := by decide +kernel
theorem c31b : part RealWalk.real (256*31+64) 64 = true := by decide +kernel
theorem c31c : part RealWalk.real (256*31+128) 64 = true := by decide +kernel
theorem c31d : part RealWalk.real (256*31+192) 64 = true := by decide +kernel
theorem c31w : hop RealWalk.real 256 (256*31) (cut RealWalk.real (256*31)) =
    some (cut RealWalk.real (256*31+256)) := by decide +kernel
theorem chunk31 : Good 31 256 := good_full c31a c31b c31c c31d c31w

theorem c32a : part RealWalk.real (256*32) 64 = true := by decide +kernel
theorem c32b : part RealWalk.real (256*32+64) 64 = true := by decide +kernel
theorem c32c : part RealWalk.real (256*32+128) 64 = true := by decide +kernel
theorem c32d : part RealWalk.real (256*32+192) 64 = true := by decide +kernel
theorem c32w : hop RealWalk.real 256 (256*32) (cut RealWalk.real (256*32)) =
    some (cut RealWalk.real (256*32+256)) := by decide +kernel
theorem chunk32 : Good 32 256 := good_full c32a c32b c32c c32d c32w

end RealPacket.Chunks
