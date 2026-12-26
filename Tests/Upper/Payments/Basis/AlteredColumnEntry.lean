import Growth1324.Upper.Check.Basis.StoredColumns

/-! One altered entry of the stored major column, and the refusal of its block. -/
namespace PriceBasis
open PayBlocks

/-- The stored major column with the last bit of the entry of site 517 flipped. -/
noncomputable def bent : TableCodec.Bank :=
  { major with parts := .leaf (Tables.majorColumn ^^^ 2^(104*517)) }

noncomputable def bentEntry (i : Fin 16796) : ℤ := bent.int i.val

theorem block_refused : part 152 (2^100) (BasisZ.extendZ bentEntry) target.1 0 1024
    630707527277141545062984 = false := by decide +kernel

end PriceBasis
