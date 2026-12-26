import Growth1324.Upper.Check.Contours.Production.Windows.WalkPieces
import Growth1324.Upper.Check.Contours.Production.Windows.FoldBanks

/-! The pieces of both walks over the stored fold banks. -/
namespace RealPacket

/-- The parts of the banks by number. -/
noncomputable def fineP (p : ℕ) : ℕ := FoldTables.fineFold.parts.get 0 10 p
noncomputable def coarseP (p : ℕ) : ℕ := FoldTables.coarseFold.parts.get 0 9 p

abbrev FinePiece (i n : ℕ) : Prop := Piece stepF (goodP fineP) rootF i n
abbrev CoarsePiece (i n : ℕ) : Prop := Piece stepC (goodC coarseP) rootC i n

end RealPacket
