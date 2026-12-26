import Growth1324.Upper.Check.Contours.Production.Windows.PieceBank

/-! Light windows 0 to 4 of the coarse walk. -/
namespace RealPacket.Windows

theorem c0a : CoarsePiece (256*0) 32 := by decide +kernel
theorem c0b : CoarsePiece (256*0+32) 32 := by decide +kernel
theorem c0c : CoarsePiece (256*0+64) 32 := by decide +kernel
theorem c0d : CoarsePiece (256*0+96) 32 := by decide +kernel
theorem c0e : CoarsePiece (256*0+128) 32 := by decide +kernel
theorem c0f : CoarsePiece (256*0+160) 32 := by decide +kernel
theorem c0g : CoarsePiece (256*0+192) 32 := by decide +kernel
theorem c0h : CoarsePiece (256*0+224) 32 := by decide +kernel
theorem c0 : CoarsePiece (256*0) 256 := full (j := 0) c0a c0b c0c c0d c0e c0f c0g c0h

theorem c1a : CoarsePiece (256*1) 32 := by decide +kernel
theorem c1b : CoarsePiece (256*1+32) 32 := by decide +kernel
theorem c1c : CoarsePiece (256*1+64) 32 := by decide +kernel
theorem c1d : CoarsePiece (256*1+96) 32 := by decide +kernel
theorem c1e : CoarsePiece (256*1+128) 32 := by decide +kernel
theorem c1f : CoarsePiece (256*1+160) 32 := by decide +kernel
theorem c1g : CoarsePiece (256*1+192) 32 := by decide +kernel
theorem c1h : CoarsePiece (256*1+224) 32 := by decide +kernel
theorem c1 : CoarsePiece (256*1) 256 := full (j := 1) c1a c1b c1c c1d c1e c1f c1g c1h

theorem c2a : CoarsePiece (256*2) 32 := by decide +kernel
theorem c2b : CoarsePiece (256*2+32) 32 := by decide +kernel
theorem c2c : CoarsePiece (256*2+64) 32 := by decide +kernel
theorem c2d : CoarsePiece (256*2+96) 32 := by decide +kernel
theorem c2e : CoarsePiece (256*2+128) 32 := by decide +kernel
theorem c2f : CoarsePiece (256*2+160) 32 := by decide +kernel
theorem c2g : CoarsePiece (256*2+192) 32 := by decide +kernel
theorem c2h : CoarsePiece (256*2+224) 32 := by decide +kernel
theorem c2 : CoarsePiece (256*2) 256 := full (j := 2) c2a c2b c2c c2d c2e c2f c2g c2h

theorem c3a : CoarsePiece (256*3) 32 := by decide +kernel
theorem c3b : CoarsePiece (256*3+32) 32 := by decide +kernel
theorem c3c : CoarsePiece (256*3+64) 32 := by decide +kernel
theorem c3d : CoarsePiece (256*3+96) 32 := by decide +kernel
theorem c3e : CoarsePiece (256*3+128) 32 := by decide +kernel
theorem c3f : CoarsePiece (256*3+160) 32 := by decide +kernel
theorem c3g : CoarsePiece (256*3+192) 32 := by decide +kernel
theorem c3h : CoarsePiece (256*3+224) 32 := by decide +kernel
theorem c3 : CoarsePiece (256*3) 256 := full (j := 3) c3a c3b c3c c3d c3e c3f c3g c3h

theorem c4a : CoarsePiece (256*4) 32 := by decide +kernel
theorem c4b : CoarsePiece (256*4+32) 32 := by decide +kernel
theorem c4c : CoarsePiece (256*4+64) 32 := by decide +kernel
theorem c4d : CoarsePiece (256*4+96) 32 := by decide +kernel
theorem c4e : CoarsePiece (256*4+128) 32 := by decide +kernel
theorem c4f : CoarsePiece (256*4+160) 32 := by decide +kernel
theorem c4g : CoarsePiece (256*4+192) 32 := by decide +kernel
theorem c4h : CoarsePiece (256*4+224) 32 := by decide +kernel
theorem c4 : CoarsePiece (256*4) 256 := full (j := 4) c4a c4b c4c c4d c4e c4f c4g c4h

end RealPacket.Windows
