import Growth1324.Upper.Check.Contours.Production.Chunks.ChunkTest

/-! Contour chunks 33 to 36. -/
namespace RealPacket.Chunks
open RealWalk

theorem c33a : part RealWalk.real (256*33) 64 = true := by decide +kernel
theorem c33b : part RealWalk.real (256*33+64) 64 = true := by decide +kernel
theorem c33c : part RealWalk.real (256*33+128) 64 = true := by decide +kernel
theorem c33d : part RealWalk.real (256*33+192) 64 = true := by decide +kernel
theorem c33w : hop RealWalk.real 256 (256*33) (cut RealWalk.real (256*33)) =
    some (cut RealWalk.real (256*33+256)) := by decide +kernel
theorem chunk33 : Good 33 256 := good_full c33a c33b c33c c33d c33w

theorem c34a : part RealWalk.real (256*34) 64 = true := by decide +kernel
theorem c34b : part RealWalk.real (256*34+64) 64 = true := by decide +kernel
theorem c34c : part RealWalk.real (256*34+128) 64 = true := by decide +kernel
theorem c34d : part RealWalk.real (256*34+192) 64 = true := by decide +kernel
theorem c34w : hop RealWalk.real 256 (256*34) (cut RealWalk.real (256*34)) =
    some (cut RealWalk.real (256*34+256)) := by decide +kernel
theorem chunk34 : Good 34 256 := good_full c34a c34b c34c c34d c34w

theorem c35a : part RealWalk.real (256*35) 64 = true := by decide +kernel
theorem c35b : part RealWalk.real (256*35+64) 64 = true := by decide +kernel
theorem c35c : part RealWalk.real (256*35+128) 64 = true := by decide +kernel
theorem c35d : part RealWalk.real (256*35+192) 64 = true := by decide +kernel
theorem c35w : hop RealWalk.real 256 (256*35) (cut RealWalk.real (256*35)) =
    some (cut RealWalk.real (256*35+256)) := by decide +kernel
theorem chunk35 : Good 35 256 := good_full c35a c35b c35c c35d c35w

theorem c36a : part RealWalk.real (256*36) 64 = true := by decide +kernel
theorem c36b : part RealWalk.real (256*36+64) 64 = true := by decide +kernel
theorem c36c : part RealWalk.real (256*36+128) 64 = true := by decide +kernel
theorem c36d : part RealWalk.real (256*36+192) 64 = true := by decide +kernel
theorem c36w : hop RealWalk.real 256 (256*36) (cut RealWalk.real (256*36)) =
    some (cut RealWalk.real (256*36+256)) := by decide +kernel
theorem chunk36 : Good 36 256 := good_full c36a c36b c36c c36d c36w

end RealPacket.Chunks
