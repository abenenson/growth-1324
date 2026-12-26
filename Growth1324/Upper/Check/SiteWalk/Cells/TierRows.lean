import Growth1324.Upper.Check.Contours.Close.ProductionBanks
import Growth1324.Upper.Data.Payments.Weights
import Growth1324.Upper.Check.SiteWalk.Cells.LaneCells
import Growth1324.Upper.Check.SiteWalk.Cells.SharedProducts
import Growth1324.Upper.Check.SiteWalk.Residual.CoefficientSlices

/-! The rows of both tiers. `A`, `H`, `Z` and the dual are runs of entries of the coefficient file
and are not stored again. A row of at most 160 entries is read from two chunks of 8 KiB. -/
namespace PacketFields
open CloseRule (cut)
open PacketJoin (mapsFile)
open FieldInputs
open TableCodec (Bank)

/-! ### Banks -/

noncomputable def fineWeight : Bank := ⟨128,4000,27840,2^127,3,
  .node (.node (.node (.leaf fineWeight0) (.leaf fineWeight1))
    (.node (.leaf fineWeight2) (.leaf fineWeight3)))
  (.node (.node (.leaf fineWeight4) (.leaf fineWeight5)) (.node (.leaf fineWeight6) (.leaf 0)))⟩

noncomputable def coarseWeight : Bank :=
  ⟨128,4080,7360,2^127,1,.node (.leaf coarseWeight0) (.leaf coarseWeight1)⟩

/-- Weights and direct products by tier. `true` is the coarse tier. -/
noncomputable def weightBank (t : Bool) : Bank := cond t coarseWeight fineWeight
noncomputable def directBank (t : Bool) : Bank := cond t coarseDirect fineDirect

/-! ### Rows -/

/-- Pack `n ≤ 256` entries starting at `a` for `a+n ≤ 43196`, as in `map_row`. -/
noncomputable def mapRow8 (a n : ℕ) : ℕ := slice mapsFile.chunk a n 2 8

theorem map_row {a n j b : ℕ} (e : b = a+j) (hj : j < n) (tall : n ≤ 256) (size : a+n ≤ 43196) :
    entry mapsFile b = short (mapRow8 a n) j := by
  have lt : j < 131072 := by omega
  have h := slice_int (F := mapsFile) (a := a) (n := n) (p := 2) (h := 8) (i := j) rfl
    (by omega) (by omega) (by omega) size hj
  rw [e,← h,TableCodec.Bank.int]
  change (if j < n then Packed.valueAt 64 (j%131072) (2^63)
    ((PayTab.Tab.leaf (slice mapsFile.chunk a n 2 8)).get 0 0 (j/131072)) else 0) = _
  rw [ite_eq_left hj,Nat.mod_eq_of_lt lt,Nat.div_eq_of_lt lt]
  rfl

noncomputable def fineRows : Rows where
  A q := mapRow8 (160*q) 160
  H d := mapRow8 (35256+160*d) 160
  Z d := mapRow8 (37816+160*d) 160
  S := mapRow8 37656 160
  W := lane128 fineWeight 160 25
  C := cut (_root_.Tables.fineClose.part 0) (128*160)
  E := cut (fineDirect.part 0) (128*160)

noncomputable def coarseRows : Rows where
  A q := mapRow8 (25600+80*q) 80
  H d := mapRow8 (40056+80*d) 80
  Z d := mapRow8 (41176+80*d) 80
  S := mapRow8 41096 80
  W := lane128 coarseWeight 80 51
  C := cut (_root_.Tables.coarseClose.part 0) (128*80)
  E := cut (coarseDirect.part 0) (128*80)

/-! ### Presence -/

/-- Every record of the lanes `a` to `a+m-1` is stored. An absent one is the number 0. -/
def full128 (b : Bank) (n c a m : ℕ) : Bool :=
  Word22.each (fun l => Word22.each (fun j =>
    decide ((lane128 b n c (a+l) >>> (128*j)) % 2^128 ≠ 0)) n) m

end PacketFields
