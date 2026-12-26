import Growth1324.Upper.Data.Facts.Ranges.Coarse.Part000
import Growth1324.Upper.Data.Facts.Ranges.Coarse.Part001
import Growth1324.Upper.Data.Facts.Ranges.Coarse.Part002
import Growth1324.Upper.Data.Facts.Ranges.Coarse.Part003
import Growth1324.Upper.Data.Facts.Ranges.Coarse.Part004
import Growth1324.Upper.Data.Facts.Ranges.Coarse.Part005
import Growth1324.Upper.Data.Facts.Ranges.Coarse.Part006
import Growth1324.Upper.Data.Facts.Ranges.Coarse.Part007
import Growth1324.Upper.Data.Facts.Ranges.Coarse.Part008
import Growth1324.Upper.Data.Facts.Ranges.Coarse.Part009
import Growth1324.Upper.Data.Facts.Ranges.Coarse.Part010
import Growth1324.Upper.Data.Facts.Ranges.Coarse.Part011
import Growth1324.Upper.Data.Facts.Ranges.Coarse.Part012
import Growth1324.Upper.Data.Facts.Ranges.Coarse.Part013
import Growth1324.Upper.Data.Facts.Ranges.Coarse.Part014
import Growth1324.Upper.Data.Facts.Ranges.Coarse.Part015
import Growth1324.Upper.Data.Facts.Ranges.Coarse.Part016
import Growth1324.Upper.Data.Facts.Ranges.Fine.Part000
import Growth1324.Upper.Data.Facts.Ranges.Fine.Part001
import Growth1324.Upper.Data.Facts.Ranges.Fine.Part002
import Growth1324.Upper.Data.Facts.Ranges.Fine.Part003
import Growth1324.Upper.Data.Facts.Ranges.Fine.Part004
import Growth1324.Upper.Data.Facts.Ranges.Fine.Part005
import Growth1324.Upper.Data.Facts.Ranges.Fine.Part006
import Growth1324.Upper.Data.Facts.Ranges.Fine.Part007
import Growth1324.Upper.Data.Facts.Ranges.Fine.Part008
import Growth1324.Upper.Data.Facts.Ranges.Fine.Part009
import Growth1324.Upper.Data.Facts.Ranges.Fine.Part010
import Growth1324.Upper.Data.Facts.Ranges.Fine.Part011
import Growth1324.Upper.Data.Facts.Ranges.Fine.Part012
import Growth1324.Upper.Data.Facts.Ranges.Fine.Part013
import Growth1324.Upper.Data.Facts.Ranges.Fine.Part014
import Growth1324.Upper.Data.Facts.Ranges.Fine.Part015
import Growth1324.Upper.Data.Facts.Ranges.Fine.Part016

/-! Every site of both tiers on the stored fold banks, from the 34 test modules. -/
namespace RealTables
open PriceSlots

theorem coarse_spans (q : ℕ) (h : q < 525) : coarseSpan q = true := by
  have e : q = 32*(q/32)+q%32 := (Nat.div_add_mod q 32).symm
  have l : q%32 < 32 := Nat.mod_lt _ (by decide)
  generalize q/32 = g at e
  generalize q%32 = r at e l
  subst e
  match g, h with
  | 0, _ => exact coarse_00 r l
  | 1, _ => exact coarse_01 r l
  | 2, _ => exact coarse_02 r l
  | 3, _ => exact coarse_03 r l
  | 4, _ => exact coarse_04 r l
  | 5, _ => exact coarse_05 r l
  | 6, _ => exact coarse_06 r l
  | 7, _ => exact coarse_07 r l
  | 8, _ => exact coarse_08 r l
  | 9, _ => exact coarse_09 r l
  | 10, _ => exact coarse_10 r l
  | 11, _ => exact coarse_11 r l
  | 12, _ => exact coarse_12 r l
  | 13, _ => exact coarse_13 r l
  | 14, _ => exact coarse_14 r l
  | 15, _ => exact coarse_15 r l
  | 16, h => exact coarse_16 r (by omega)
  | g+17, h => omega

theorem fine_spans (q : ℕ) (h : q < 525) : fineSpan q = true := by
  have e : q = 32*(q/32)+q%32 := (Nat.div_add_mod q 32).symm
  have l : q%32 < 32 := Nat.mod_lt _ (by decide)
  generalize q/32 = g at e
  generalize q%32 = r at e l
  subst e
  match g, h with
  | 0, _ => exact fine_00 r l
  | 1, _ => exact fine_01 r l
  | 2, _ => exact fine_02 r l
  | 3, _ => exact fine_03 r l
  | 4, _ => exact fine_04 r l
  | 5, _ => exact fine_05 r l
  | 6, _ => exact fine_06 r l
  | 7, _ => exact fine_07 r l
  | 8, _ => exact fine_08 r l
  | 9, _ => exact fine_09 r l
  | 10, _ => exact fine_10 r l
  | 11, _ => exact fine_11 r l
  | 12, _ => exact fine_12 r l
  | 13, _ => exact fine_13 r l
  | 14, _ => exact fine_14 r l
  | 15, _ => exact fine_15 r l
  | 16, h => exact fine_16 r (by omega)
  | g+17, h => omega

/-- **Every slot and every row of the coarse tier.** -/
theorem coarse_sites (i : ℕ) (hi : i < 16796) :
    SiteRule _root_.Tables.phi _root_.Tables.coarseLanes _root_.Tables.coarseUp
      FoldTables.coarseFold 10 92 i := coarse_of coarse_spans i hi

/-- **Every slot and every row of the fine tier.** -/
theorem fine_sites (i : ℕ) (hi : i < 16796) :
    SiteRule _root_.Tables.phi _root_.Tables.fineLanes _root_.Tables.fineUp
      FoldTables.fineFold 20 174 i := fine_of fine_spans i hi

end RealTables
