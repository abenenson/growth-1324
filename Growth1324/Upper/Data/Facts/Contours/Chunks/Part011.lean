import Growth1324.Upper.Check.Contours.Production.Chunks.ChunkTest

/-! Contour chunks 45 to 48. -/
namespace RealPacket.Chunks
open RealWalk

theorem c45a : part RealWalk.real (256*45) 64 = true := by decide +kernel
theorem c45b : part RealWalk.real (256*45+64) 64 = true := by decide +kernel
theorem c45c : part RealWalk.real (256*45+128) 64 = true := by decide +kernel
theorem c45d : part RealWalk.real (256*45+192) 64 = true := by decide +kernel
theorem c45w : hop RealWalk.real 256 (256*45) (cut RealWalk.real (256*45)) =
    some (cut RealWalk.real (256*45+256)) := by decide +kernel
theorem chunk45 : Good 45 256 := good_full c45a c45b c45c c45d c45w

theorem c46a : part RealWalk.real (256*46) 64 = true := by decide +kernel
theorem c46b : part RealWalk.real (256*46+64) 64 = true := by decide +kernel
theorem c46c : part RealWalk.real (256*46+128) 64 = true := by decide +kernel
theorem c46d : part RealWalk.real (256*46+192) 64 = true := by decide +kernel
theorem c46w : hop RealWalk.real 256 (256*46) (cut RealWalk.real (256*46)) =
    some (cut RealWalk.real (256*46+256)) := by decide +kernel
theorem chunk46 : Good 46 256 := good_full c46a c46b c46c c46d c46w

theorem c47a : part RealWalk.real (256*47) 64 = true := by decide +kernel
theorem c47b : part RealWalk.real (256*47+64) 64 = true := by decide +kernel
theorem c47c : part RealWalk.real (256*47+128) 64 = true := by decide +kernel
theorem c47d : part RealWalk.real (256*47+192) 64 = true := by decide +kernel
theorem c47w : hop RealWalk.real 256 (256*47) (cut RealWalk.real (256*47)) =
    some (cut RealWalk.real (256*47+256)) := by decide +kernel
theorem chunk47 : Good 47 256 := good_full c47a c47b c47c c47d c47w

theorem c48a : part RealWalk.real (256*48) 64 = true := by decide +kernel
theorem c48b : part RealWalk.real (256*48+64) 64 = true := by decide +kernel
theorem c48c : part RealWalk.real (256*48+128) 64 = true := by decide +kernel
theorem c48d : part RealWalk.real (256*48+192) 64 = true := by decide +kernel
theorem c48w : hop RealWalk.real 256 (256*48) (cut RealWalk.real (256*48)) =
    some (cut RealWalk.real (256*48+256)) := by decide +kernel
theorem chunk48 : Good 48 256 := good_full c48a c48b c48c c48d c48w

end RealPacket.Chunks
