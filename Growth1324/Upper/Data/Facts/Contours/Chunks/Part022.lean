import Growth1324.Upper.Check.Contours.Production.Chunks.ChunkTest

/-! Contour chunks 89 to 92. -/
namespace RealPacket.Chunks
open RealWalk

theorem c89a : part RealWalk.real (256*89) 64 = true := by decide +kernel
theorem c89b : part RealWalk.real (256*89+64) 64 = true := by decide +kernel
theorem c89c : part RealWalk.real (256*89+128) 64 = true := by decide +kernel
theorem c89d : part RealWalk.real (256*89+192) 64 = true := by decide +kernel
theorem c89w : hop RealWalk.real 256 (256*89) (cut RealWalk.real (256*89)) =
    some (cut RealWalk.real (256*89+256)) := by decide +kernel
theorem chunk89 : Good 89 256 := good_full c89a c89b c89c c89d c89w

theorem c90a : part RealWalk.real (256*90) 64 = true := by decide +kernel
theorem c90b : part RealWalk.real (256*90+64) 64 = true := by decide +kernel
theorem c90c : part RealWalk.real (256*90+128) 64 = true := by decide +kernel
theorem c90d : part RealWalk.real (256*90+192) 64 = true := by decide +kernel
theorem c90w : hop RealWalk.real 256 (256*90) (cut RealWalk.real (256*90)) =
    some (cut RealWalk.real (256*90+256)) := by decide +kernel
theorem chunk90 : Good 90 256 := good_full c90a c90b c90c c90d c90w

theorem c91a : part RealWalk.real (256*91) 64 = true := by decide +kernel
theorem c91b : part RealWalk.real (256*91+64) 64 = true := by decide +kernel
theorem c91c : part RealWalk.real (256*91+128) 64 = true := by decide +kernel
theorem c91d : part RealWalk.real (256*91+192) 64 = true := by decide +kernel
theorem c91w : hop RealWalk.real 256 (256*91) (cut RealWalk.real (256*91)) =
    some (cut RealWalk.real (256*91+256)) := by decide +kernel
theorem chunk91 : Good 91 256 := good_full c91a c91b c91c c91d c91w

theorem c92a : part RealWalk.real (256*92) 64 = true := by decide +kernel
theorem c92b : part RealWalk.real (256*92+64) 64 = true := by decide +kernel
theorem c92c : part RealWalk.real (256*92+128) 34 = true := by decide +kernel
theorem c92w : hop RealWalk.real 162 (256*92) (cut RealWalk.real (256*92)) =
    some (cut RealWalk.real (256*92+162)) := by decide +kernel
theorem chunk92 : Good 92 162 := good_last c92a c92b c92c c92w

end RealPacket.Chunks
