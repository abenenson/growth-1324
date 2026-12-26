module

public import Growth1324.Lower.Analytic.Slope.Packed.Strict.ValueOrders
public import Growth1324.Lower.Data.Facts.Constants.BlockColumns.Part000
public import Growth1324.Lower.Data.Facts.Constants.BlockColumns.Part001
public import Growth1324.Lower.Data.Facts.Constants.BlockColumns.Part002
public import Growth1324.Lower.Data.Facts.Constants.BlockColumns.Part003
public import Growth1324.Lower.Data.Facts.Constants.BlockColumns.Part004
public import Growth1324.Lower.Data.Facts.Constants.BlockColumns.Part005
public import Growth1324.Lower.Analytic.Slope.Packed.Strict.ValueColumn
public import Growth1324.Lower.Analytic.Slope.Packed.PromotedAnchor.SixthRow
public import Growth1324.Lower.Analytic.Slope.Rows.ChosenDataTests

/-! # The literal promoted block, and the sixth anchor row for the literal environment

`flat_cols` gives the seven interval Booleans, `flat_block` gives `BlkRel` for the
literal block and `sixth_strict` gives the sixth anchor of every nonempty label of at most 18 vertices when `mn.r`, `mn.f` and `mp.f` are true. The premises
that are left concern the laws of packed series and the other constants of the environment. No kernel evaluation of
numbers happens here. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Strict
open Det Forest Weights Set Spatial Checker.Direct.Cuts
open Trajectory (actual)
open Pack (PackLaws BlkRel EnvRel Sites SixthAnchor env flatNone flatZ col0 col1 col2 col3 col4 col5 valueOk)
noncomputable section
set_option maxRecDepth 4096

/-- THE SEVEN INTERVAL BOOLEANS of the literal block. -/
theorem flat_cols : (col0 19 flatZ flatNone = true ∧ col1 19 flatZ flatNone = true ∧ col2 19 flatZ flatNone = true ∧
    col3 19 flatZ flatNone = true) ∧ col4 19 flatZ flatNone = true ∧ col5 19 flatZ flatNone = true ∧
      valueOk 19 flatZ flatNone = true := by
  obtain ⟨e,o⟩ := jet_eq ready_line
  obtain ⟨z,q,c⟩ := flat_columns ready18 o e flatNone
  exact ⟨⟨c.c0 ((q _).symm.trans flat_col0),c.c1 ((q _).symm.trans flat_col1),c.c2 ((q _).symm.trans flat_col2),
    c.c3 ((q _).symm.trans flat_col3)⟩,c.c4 ((q _).symm.trans flat_col4),c.c5 ((q _).symm.trans flat_col5),
      c.v ((q _).symm.trans flat_val)⟩

/-- THE LITERAL BLOCK at a zero `s` of the undepthed divisor in the stored cell. -/
theorem flat_block (P : PackLaws) {s : ℝ} (hs : s ∈ Ioo 0 actual.marker) (ha : Holds scaleData.flat.cell s)
    (zero : siteDiv none τ s = 0) : BlkRel 19 s env.f.none := by
  obtain ⟨⟨c₀,c₁,c₂,c₃⟩,c₄,c₅,v⟩ := flat_cols
  exact Pack.blk_rel P (by norm_num) ha (Pack.flat_site ready18 hs ha) (Pack.flat_pivot ready18) zero c₀ c₁ c₂ c₃ c₄ c₅ v

/-- THE SIXTH ANCHOR of the literal environment, with no premise about the block. -/
theorem sixth_strict (P : PackLaws) {S : Sites} (n : S.n = 19) (nf : S.nf = 19) (hs : S.f ∈ Ioo 0 actual.marker)
    (ha : Holds scaleData.flat.cell S.f) (zero : siteDiv none τ S.f = 0) (H : EnvRel S env) : SixthAnchor env 18 :=
  Pack.sixth_of P n nf zero H (flat_block P hs ha zero)

end
end Domino.Motif.Eight.Arith.Strict
