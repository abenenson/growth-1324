module

public import Growth1324.Lower.Analytic.Slope.Packed.PromotedLine.BlockTests
public import Growth1324.Lower.Analytic.Slope.Packed.Line.EmptyLabelTests

/-! # Control: the checks of the stored constants at the line refuse a changed constant

Requires `autoImplicit = false`. `Growth1324.Lower.Analytic.Slope.Packed.PromotedLine.BlockTests` accepts the two promoted blocks and `Growth1324.Lower.Analytic.Slope.Packed.Line.EmptyLabelTests`
accepts the five records of the empty label. Each theorem here changes one thing in one of these inputs, and the kernel finds `false`. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack.BlockRefuse
open Det
noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000

/-! ## One promoted block constant shifted by 520 packed units

An interval cell has 31 digits and the packed unit is `2^-112`, so one unit of the cells is just below 520 packed units. -/

def move (a : Pk) : Pk := ⟨a.x+520,a.r,a.g+520,a.b⟩

theorem none_const : colsOk none { lineNone with a00 := move lineNone.a00 } = false := by decide +kernel
theorem none_value : restOk none { lineNone with v2 := move lineNone.v2 } = false := by decide +kernel
theorem some_const : colsOk (some 0) { lineSome with a22 := move lineSome.a22 } = false := by decide +kernel
theorem some_inverse : restOk (some 0) { lineSome with inv := move lineSome.inv } = false := by decide +kernel

/-- The two blocks are not interchangeable. -/
theorem blocks_differ : (colsOk none lineSome || colsOk (some 0) lineNone) = false := by decide +kernel

/-! ## The records of the empty label at the line -/

theorem nils_short : LineNil.nilsOk { env with nils := env.nils.take 4 } LineNil.nilA LineNil.nilF LineNil.nilQ = false := by
  decide +kernel

/-- One unit in the last place of one center. -/
def bump (q : Quad) : Quad := { q with l := { q.l with val := { q.l.val with x := q.l.val.x+1 } } }

theorem nils_unit : LineNil.nilsOk { env with nils := env.nils.take 4 ++ (env.nils.drop 4).map bump }
    LineNil.nilA LineNil.nilF LineNil.nilQ = false := by decide +kernel

end
end Domino.Motif.Eight.Arith.Pack.BlockRefuse
