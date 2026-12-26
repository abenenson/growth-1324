import Growth1324.Upper.Check.Contours.Production.Chunks.ChunkTest

/-! Contour chunks 73 to 76. -/
namespace RealPacket.Chunks
open RealWalk

theorem c73a : part RealWalk.real (256*73) 64 = true := by decide +kernel
theorem c73b : part RealWalk.real (256*73+64) 64 = true := by decide +kernel
theorem c73c : part RealWalk.real (256*73+128) 64 = true := by decide +kernel
theorem c73d : part RealWalk.real (256*73+192) 64 = true := by decide +kernel
theorem c73w : hop RealWalk.real 256 (256*73) (cut RealWalk.real (256*73)) =
    some (cut RealWalk.real (256*73+256)) := by decide +kernel
theorem chunk73 : Good 73 256 := good_full c73a c73b c73c c73d c73w

theorem c74a : part RealWalk.real (256*74) 64 = true := by decide +kernel
theorem c74b : part RealWalk.real (256*74+64) 64 = true := by decide +kernel
theorem c74c : part RealWalk.real (256*74+128) 64 = true := by decide +kernel
theorem c74d : part RealWalk.real (256*74+192) 64 = true := by decide +kernel
theorem c74w : hop RealWalk.real 256 (256*74) (cut RealWalk.real (256*74)) =
    some (cut RealWalk.real (256*74+256)) := by decide +kernel
theorem chunk74 : Good 74 256 := good_full c74a c74b c74c c74d c74w

theorem c75a : part RealWalk.real (256*75) 64 = true := by decide +kernel
theorem c75b : part RealWalk.real (256*75+64) 64 = true := by decide +kernel
theorem c75c : part RealWalk.real (256*75+128) 64 = true := by decide +kernel
theorem c75d : part RealWalk.real (256*75+192) 64 = true := by decide +kernel
theorem c75w : hop RealWalk.real 256 (256*75) (cut RealWalk.real (256*75)) =
    some (cut RealWalk.real (256*75+256)) := by decide +kernel
theorem chunk75 : Good 75 256 := good_full c75a c75b c75c c75d c75w

theorem c76a : part RealWalk.real (256*76) 64 = true := by decide +kernel
theorem c76b : part RealWalk.real (256*76+64) 64 = true := by decide +kernel
theorem c76c : part RealWalk.real (256*76+128) 64 = true := by decide +kernel
theorem c76d : part RealWalk.real (256*76+192) 64 = true := by decide +kernel
theorem c76w : hop RealWalk.real 256 (256*76) (cut RealWalk.real (256*76)) =
    some (cut RealWalk.real (256*76+256)) := by decide +kernel
theorem chunk76 : Good 76 256 := good_full c76a c76b c76c c76d c76w

end RealPacket.Chunks
