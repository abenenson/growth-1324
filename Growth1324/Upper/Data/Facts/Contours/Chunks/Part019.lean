import Growth1324.Upper.Check.Contours.Production.Chunks.ChunkTest

/-! Contour chunks 77 to 80. -/
namespace RealPacket.Chunks
open RealWalk

theorem c77a : part RealWalk.real (256*77) 64 = true := by decide +kernel
theorem c77b : part RealWalk.real (256*77+64) 64 = true := by decide +kernel
theorem c77c : part RealWalk.real (256*77+128) 64 = true := by decide +kernel
theorem c77d : part RealWalk.real (256*77+192) 64 = true := by decide +kernel
theorem c77w : hop RealWalk.real 256 (256*77) (cut RealWalk.real (256*77)) =
    some (cut RealWalk.real (256*77+256)) := by decide +kernel
theorem chunk77 : Good 77 256 := good_full c77a c77b c77c c77d c77w

theorem c78a : part RealWalk.real (256*78) 64 = true := by decide +kernel
theorem c78b : part RealWalk.real (256*78+64) 64 = true := by decide +kernel
theorem c78c : part RealWalk.real (256*78+128) 64 = true := by decide +kernel
theorem c78d : part RealWalk.real (256*78+192) 64 = true := by decide +kernel
theorem c78w : hop RealWalk.real 256 (256*78) (cut RealWalk.real (256*78)) =
    some (cut RealWalk.real (256*78+256)) := by decide +kernel
theorem chunk78 : Good 78 256 := good_full c78a c78b c78c c78d c78w

theorem c79a : part RealWalk.real (256*79) 64 = true := by decide +kernel
theorem c79b : part RealWalk.real (256*79+64) 64 = true := by decide +kernel
theorem c79c : part RealWalk.real (256*79+128) 64 = true := by decide +kernel
theorem c79d : part RealWalk.real (256*79+192) 64 = true := by decide +kernel
theorem c79w : hop RealWalk.real 256 (256*79) (cut RealWalk.real (256*79)) =
    some (cut RealWalk.real (256*79+256)) := by decide +kernel
theorem chunk79 : Good 79 256 := good_full c79a c79b c79c c79d c79w

theorem c80a : part RealWalk.real (256*80) 64 = true := by decide +kernel
theorem c80b : part RealWalk.real (256*80+64) 64 = true := by decide +kernel
theorem c80c : part RealWalk.real (256*80+128) 64 = true := by decide +kernel
theorem c80d : part RealWalk.real (256*80+192) 64 = true := by decide +kernel
theorem c80w : hop RealWalk.real 256 (256*80) (cut RealWalk.real (256*80)) =
    some (cut RealWalk.real (256*80+256)) := by decide +kernel
theorem chunk80 : Good 80 256 := good_full c80a c80b c80c c80d c80w

end RealPacket.Chunks
