import Growth1324.Upper.Check.Contours.Production.Chunks.ChunkTest

/-! Contour chunks 37 to 40. -/
namespace RealPacket.Chunks
open RealWalk

theorem c37a : part RealWalk.real (256*37) 64 = true := by decide +kernel
theorem c37b : part RealWalk.real (256*37+64) 64 = true := by decide +kernel
theorem c37c : part RealWalk.real (256*37+128) 64 = true := by decide +kernel
theorem c37d : part RealWalk.real (256*37+192) 64 = true := by decide +kernel
theorem c37w : hop RealWalk.real 256 (256*37) (cut RealWalk.real (256*37)) =
    some (cut RealWalk.real (256*37+256)) := by decide +kernel
theorem chunk37 : Good 37 256 := good_full c37a c37b c37c c37d c37w

theorem c38a : part RealWalk.real (256*38) 64 = true := by decide +kernel
theorem c38b : part RealWalk.real (256*38+64) 64 = true := by decide +kernel
theorem c38c : part RealWalk.real (256*38+128) 64 = true := by decide +kernel
theorem c38d : part RealWalk.real (256*38+192) 64 = true := by decide +kernel
theorem c38w : hop RealWalk.real 256 (256*38) (cut RealWalk.real (256*38)) =
    some (cut RealWalk.real (256*38+256)) := by decide +kernel
theorem chunk38 : Good 38 256 := good_full c38a c38b c38c c38d c38w

theorem c39a : part RealWalk.real (256*39) 64 = true := by decide +kernel
theorem c39b : part RealWalk.real (256*39+64) 64 = true := by decide +kernel
theorem c39c : part RealWalk.real (256*39+128) 64 = true := by decide +kernel
theorem c39d : part RealWalk.real (256*39+192) 64 = true := by decide +kernel
theorem c39w : hop RealWalk.real 256 (256*39) (cut RealWalk.real (256*39)) =
    some (cut RealWalk.real (256*39+256)) := by decide +kernel
theorem chunk39 : Good 39 256 := good_full c39a c39b c39c c39d c39w

theorem c40a : part RealWalk.real (256*40) 64 = true := by decide +kernel
theorem c40b : part RealWalk.real (256*40+64) 64 = true := by decide +kernel
theorem c40c : part RealWalk.real (256*40+128) 64 = true := by decide +kernel
theorem c40d : part RealWalk.real (256*40+192) 64 = true := by decide +kernel
theorem c40w : hop RealWalk.real 256 (256*40) (cut RealWalk.real (256*40)) =
    some (cut RealWalk.real (256*40+256)) := by decide +kernel
theorem chunk40 : Good 40 256 := good_full c40a c40b c40c c40d c40w

end RealPacket.Chunks
