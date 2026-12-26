import Growth1324.Upper.Check.Contours.Production.Chunks.ChunkTest

/-! Contour chunks 81 to 84. -/
namespace RealPacket.Chunks
open RealWalk

theorem c81a : part RealWalk.real (256*81) 64 = true := by decide +kernel
theorem c81b : part RealWalk.real (256*81+64) 64 = true := by decide +kernel
theorem c81c : part RealWalk.real (256*81+128) 64 = true := by decide +kernel
theorem c81d : part RealWalk.real (256*81+192) 64 = true := by decide +kernel
theorem c81w : hop RealWalk.real 256 (256*81) (cut RealWalk.real (256*81)) =
    some (cut RealWalk.real (256*81+256)) := by decide +kernel
theorem chunk81 : Good 81 256 := good_full c81a c81b c81c c81d c81w

theorem c82a : part RealWalk.real (256*82) 64 = true := by decide +kernel
theorem c82b : part RealWalk.real (256*82+64) 64 = true := by decide +kernel
theorem c82c : part RealWalk.real (256*82+128) 64 = true := by decide +kernel
theorem c82d : part RealWalk.real (256*82+192) 64 = true := by decide +kernel
theorem c82w : hop RealWalk.real 256 (256*82) (cut RealWalk.real (256*82)) =
    some (cut RealWalk.real (256*82+256)) := by decide +kernel
theorem chunk82 : Good 82 256 := good_full c82a c82b c82c c82d c82w

theorem c83a : part RealWalk.real (256*83) 64 = true := by decide +kernel
theorem c83b : part RealWalk.real (256*83+64) 64 = true := by decide +kernel
theorem c83c : part RealWalk.real (256*83+128) 64 = true := by decide +kernel
theorem c83d : part RealWalk.real (256*83+192) 64 = true := by decide +kernel
theorem c83w : hop RealWalk.real 256 (256*83) (cut RealWalk.real (256*83)) =
    some (cut RealWalk.real (256*83+256)) := by decide +kernel
theorem chunk83 : Good 83 256 := good_full c83a c83b c83c c83d c83w

theorem c84a : part RealWalk.real (256*84) 64 = true := by decide +kernel
theorem c84b : part RealWalk.real (256*84+64) 64 = true := by decide +kernel
theorem c84c : part RealWalk.real (256*84+128) 64 = true := by decide +kernel
theorem c84d : part RealWalk.real (256*84+192) 64 = true := by decide +kernel
theorem c84w : hop RealWalk.real 256 (256*84) (cut RealWalk.real (256*84)) =
    some (cut RealWalk.real (256*84+256)) := by decide +kernel
theorem chunk84 : Good 84 256 := good_full c84a c84b c84c c84d c84w

end RealPacket.Chunks
