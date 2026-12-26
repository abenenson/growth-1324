module

public import Growth1324.Lower.Analytic.Slope.Sum.Chunks.ByPosition
public import Growth1324.Lower.Finite.Rates.AllRates

/-! # The Boolean of a chunk over the tables

Labels, rates and the position of the promoted label are read by position from the tables of
`Growth1324.Lower.Finite.Labels.Menu` and `Growth1324.Lower.Finite.Rates.AllRates`. -/
@[expose] public section
namespace Domino.Motif.Bind
open Eight.Trajectory.SlopePage
noncomputable section

/-- THE BOOLEAN OF THE SLOPE HALF for a list of positions. -/
def chunkAt (I : List ℕ) (c : Wide) : Bool :=
  placesOk Eight.Arith.Pack.env Rule.Real.label Rule.Real.ratePos (Rule.Real.pointer 2) I c

end
end Domino.Motif.Bind
