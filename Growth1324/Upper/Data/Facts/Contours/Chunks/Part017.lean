import Growth1324.Upper.Check.Contours.Production.Chunks.ChunkTest

/-! Contour chunks 69 to 72. -/
namespace RealPacket.Chunks
open RealWalk

theorem c69a : part RealWalk.real (256*69) 64 = true := by decide +kernel
theorem c69b : part RealWalk.real (256*69+64) 64 = true := by decide +kernel
theorem c69c : part RealWalk.real (256*69+128) 64 = true := by decide +kernel
theorem c69d : part RealWalk.real (256*69+192) 64 = true := by decide +kernel
theorem c69w : hop RealWalk.real 256 (256*69) (cut RealWalk.real (256*69)) =
    some (cut RealWalk.real (256*69+256)) := by decide +kernel
theorem chunk69 : Good 69 256 := good_full c69a c69b c69c c69d c69w

theorem c70a : part RealWalk.real (256*70) 64 = true := by decide +kernel
theorem c70b : part RealWalk.real (256*70+64) 64 = true := by decide +kernel
theorem c70c : part RealWalk.real (256*70+128) 64 = true := by decide +kernel
theorem c70d : part RealWalk.real (256*70+192) 64 = true := by decide +kernel
theorem c70w : hop RealWalk.real 256 (256*70) (cut RealWalk.real (256*70)) =
    some (cut RealWalk.real (256*70+256)) := by decide +kernel
theorem chunk70 : Good 70 256 := good_full c70a c70b c70c c70d c70w

theorem c71a : part RealWalk.real (256*71) 64 = true := by decide +kernel
theorem c71b : part RealWalk.real (256*71+64) 64 = true := by decide +kernel
theorem c71c : part RealWalk.real (256*71+128) 64 = true := by decide +kernel
theorem c71d : part RealWalk.real (256*71+192) 64 = true := by decide +kernel
theorem c71w : hop RealWalk.real 256 (256*71) (cut RealWalk.real (256*71)) =
    some (cut RealWalk.real (256*71+256)) := by decide +kernel
theorem chunk71 : Good 71 256 := good_full c71a c71b c71c c71d c71w

theorem c72a : part RealWalk.real (256*72) 64 = true := by decide +kernel
theorem c72b : part RealWalk.real (256*72+64) 64 = true := by decide +kernel
theorem c72c : part RealWalk.real (256*72+128) 64 = true := by decide +kernel
theorem c72d : part RealWalk.real (256*72+192) 64 = true := by decide +kernel
theorem c72w : hop RealWalk.real 256 (256*72) (cut RealWalk.real (256*72)) =
    some (cut RealWalk.real (256*72+256)) := by decide +kernel
theorem chunk72 : Good 72 256 := good_full c72a c72b c72c c72d c72w

end RealPacket.Chunks
