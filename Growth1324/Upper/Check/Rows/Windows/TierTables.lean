import Growth1324.Upper.Check.Rows.Decode.LocalRows
import Growth1324.Upper.Data.Rows.Coefficients

/-! The tables that every row test reads, one set for each tier. Definitions, without the coefficient file.

The tables are derived from the coefficient file by a few operations on each entry. Doing that again in every declaration
would cost more than the row tests, so the results are stored once, in `Growth1324.Upper.Data.Rows.Coefficients`.
`CoefficientTables` proves that every entry read by a row equals the entry computed from the file. -/
namespace Growth1324.Upper.Check.Rows.Windows
open Decode Growth1324.Upper.Data.TierWords
open P9Leaf (field fld nth)

noncomputable section
/-- The tables of tier `t`: `true` is the coarse tier, `false` the fine one. -/
def tables (t : Bool) : Tables :=
  cond t
    ⟨fun s j => field 5120 (nth [coarseA0,coarseA1,coarseA2,coarseA3,coarseA4,coarseA5,coarseA6,coarseA7] s) j,
      field 1664 coarseC,
      fun s l => field 1856 (nth [extraR0,extraR1,extraR2,extraR3,extraR4,extraR5,extraR6,extraR7] s) l,
      fun c => fld 7552 (nth [coarseH0,coarseH1,coarseH2,coarseH3,coarseH4,coarseH5,coarseH6,coarseH7]
        (Nat.div c 10)) (Nat.mod c 10),
      fld 64 coarseS⟩
    ⟨fun s j => field 10240 (nth [fineA0,fineA1,fineA2,fineA3,fineA4,fineA5,fineA6,fineA7] s) j,
      field 1664 fineC,
      fun s l => field 1856 (nth [extraR0,extraR1,extraR2,extraR3,extraR4,extraR5,extraR6,extraR7] s) l,
      fun c => fld 8832 (nth [fineH0,fineH1,fineH2,fineH3,fineH4,fineH5,fineH6,fineH7]
        (Nat.div c 20)) (Nat.mod c 20),
      fld 64 fineS⟩

/-- The stored columns of the square table as natural numbers, with the constant still in them. -/
def heights (t : Bool) : Nat → Nat := cond t
  (fun c => field 7552 (nth [coarseH0,coarseH1,coarseH2,coarseH3,coarseH4,coarseH5,coarseH6,coarseH7]
    (Nat.div c 10)) (Nat.mod c 10))
  (fun c => field 8832 (nth [fineH0,fineH1,fineH2,fineH3,fineH4,fineH5,fineH6,fineH7]
    (Nat.div c 20)) (Nat.mod c 20))

/-- The constant that `heights` carries. -/
def heightZero (t : Bool) : Nat := cond t (Nat.pow 2 (Nat.pred 7552)) (Nat.pow 2 (Nat.pred 8832))
end

set_option exponentiation.threshold 10000 in
/-- `heights` and `heightZero` are the two parts of the stored square table. -/
theorem heights_eq (t : Bool) (c : Nat) :
    (tables t).H c = Int.subNatNat (heights t c) (heightZero t) := by
  cases t <;> rfl

end Growth1324.Upper.Check.Rows.Windows
