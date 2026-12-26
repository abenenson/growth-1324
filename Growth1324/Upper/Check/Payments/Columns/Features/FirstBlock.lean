import Growth1324.Upper.Check.Payments.Columns.Features.WordBlocks
import Growth1324.Upper.Check.Payments.Columns.Features.BlockSizes
import Growth1324.Upper.Check.Contours.Close.ProductionBanks
import Growth1324.Upper.Data.Payments.Columns.AllColumns

/-! The tables of the 52 feature columns and the first block, sites 0 to 1,023.

The features are those of the packet, `Tables.phi`, and the words are those of `PayOrig.columns`.
The first block has a module of its own. -/
namespace FeatureColumns

/-- The stored words by column number. -/
noncomputable def thinWord (j : ℕ) : ℤ := (PayOrig.thinT.get (0,0) 5 j).1
noncomputable def wideWord (j : ℕ) : ℤ := (PayOrig.wideT.get (0,0) 5 j).1

theorem shape : Shape _root_.Tables.phi :=
  ⟨rfl,rfl,by change 26*1024 ≤ 190650; norm_num⟩

/-- Sites `a` to `a+m-1` of all 52 columns, with the sizes of block `k`. -/
noncomputable def block (a m k : ℕ) : Bool :=
  row _root_.Tables.phi 10 thinWord wideWord (sizeAt k) a m

theorem block00 : block 0 1024 0 = true := by decide +kernel

end FeatureColumns
