module

public import Growth1324.Lower.Analytic.Slope.Packed.Arithmetic.Sums
public import Growth1324.Lower.Analytic.Slope.Packed.Arithmetic.Products
public import Growth1324.Lower.Analytic.Slope.Packed.Arithmetic.OnePlaceDown
public import Growth1324.Lower.Analytic.Slope.Packed.Arithmetic.CenterSizes
public import Growth1324.Lower.Analytic.Slope.Packed.Cells.PackedLiterals

/-! # The laws of packed series hold -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack

/-- EVERY LAW THAT THE RECURSION AND THE SITE CONSTANTS USE. There are no premises. -/
theorem packLaws : PackLaws where
  weaken h le := h.weaken le
  congr h e := h.congr e
  add _ ha hd := ha.add hd
  sub _ ha hd := ha.sub hd
  mul hn hm ha hd := Rel.mul hn hm ha hd
  head pos le ha u := Rel.head pos le ha u
  lift pos ha := Rel.lift pos ha
  shift le ha an e := Rel.shift le ha an e
  tight ha := ha.tight
  covers_sound hm := fun h g ↦ Pack.covers_sound hm h g

end Domino.Motif.Eight.Arith.Pack
