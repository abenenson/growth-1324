import Growth1324.Upper.Check.Contours.Production.Windows.PieceBank

/-! Light windows 0 to 4 of the fine walk. -/
namespace RealPacket.Windows

theorem f0a : FinePiece (256*0) 32 := by decide +kernel
theorem f0b : FinePiece (256*0+32) 32 := by decide +kernel
theorem f0c : FinePiece (256*0+64) 32 := by decide +kernel
theorem f0d : FinePiece (256*0+96) 32 := by decide +kernel
theorem f0e : FinePiece (256*0+128) 32 := by decide +kernel
theorem f0f : FinePiece (256*0+160) 32 := by decide +kernel
theorem f0g : FinePiece (256*0+192) 32 := by decide +kernel
theorem f0h : FinePiece (256*0+224) 32 := by decide +kernel
theorem f0 : FinePiece (256*0) 256 := full (j := 0) f0a f0b f0c f0d f0e f0f f0g f0h

theorem f1a : FinePiece (256*1) 32 := by decide +kernel
theorem f1b : FinePiece (256*1+32) 32 := by decide +kernel
theorem f1c : FinePiece (256*1+64) 32 := by decide +kernel
theorem f1d : FinePiece (256*1+96) 32 := by decide +kernel
theorem f1e : FinePiece (256*1+128) 32 := by decide +kernel
theorem f1f : FinePiece (256*1+160) 32 := by decide +kernel
theorem f1g : FinePiece (256*1+192) 32 := by decide +kernel
theorem f1h : FinePiece (256*1+224) 32 := by decide +kernel
theorem f1 : FinePiece (256*1) 256 := full (j := 1) f1a f1b f1c f1d f1e f1f f1g f1h

theorem f2a : FinePiece (256*2) 32 := by decide +kernel
theorem f2b : FinePiece (256*2+32) 32 := by decide +kernel
theorem f2c : FinePiece (256*2+64) 32 := by decide +kernel
theorem f2d : FinePiece (256*2+96) 32 := by decide +kernel
theorem f2e : FinePiece (256*2+128) 32 := by decide +kernel
theorem f2f : FinePiece (256*2+160) 32 := by decide +kernel
theorem f2g : FinePiece (256*2+192) 32 := by decide +kernel
theorem f2h : FinePiece (256*2+224) 32 := by decide +kernel
theorem f2 : FinePiece (256*2) 256 := full (j := 2) f2a f2b f2c f2d f2e f2f f2g f2h

theorem f3a : FinePiece (256*3) 32 := by decide +kernel
theorem f3b : FinePiece (256*3+32) 32 := by decide +kernel
theorem f3c : FinePiece (256*3+64) 32 := by decide +kernel
theorem f3d : FinePiece (256*3+96) 32 := by decide +kernel
theorem f3e : FinePiece (256*3+128) 32 := by decide +kernel
theorem f3f : FinePiece (256*3+160) 32 := by decide +kernel
theorem f3g : FinePiece (256*3+192) 32 := by decide +kernel
theorem f3h : FinePiece (256*3+224) 32 := by decide +kernel
theorem f3 : FinePiece (256*3) 256 := full (j := 3) f3a f3b f3c f3d f3e f3f f3g f3h

theorem f4a : FinePiece (256*4) 32 := by decide +kernel
theorem f4b : FinePiece (256*4+32) 32 := by decide +kernel
theorem f4c : FinePiece (256*4+64) 32 := by decide +kernel
theorem f4d : FinePiece (256*4+96) 32 := by decide +kernel
theorem f4e : FinePiece (256*4+128) 32 := by decide +kernel
theorem f4f : FinePiece (256*4+160) 32 := by decide +kernel
theorem f4g : FinePiece (256*4+192) 32 := by decide +kernel
theorem f4h : FinePiece (256*4+224) 32 := by decide +kernel
theorem f4 : FinePiece (256*4) 256 := full (j := 4) f4a f4b f4c f4d f4e f4f f4g f4h

end RealPacket.Windows
