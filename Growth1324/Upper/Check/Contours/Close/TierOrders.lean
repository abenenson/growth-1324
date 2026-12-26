import Growth1324.Upper.Check.Contours.Close.FineConstants
import Growth1324.Upper.Check.Contours.Close.CoarseConstants
import Growth1324.Upper.Check.Contours.Close.ProductionBanks
import Growth1324.Upper.Check.Contours.Close.ComputedPlan

/-! The site stage of the walk, for every site of both tiers.

The site words of a sheet are given by `rule`. Neither proof evaluates a site. -/
namespace Tables
open CloseRule

/-- The site stage of the walk for the fine tier: every site, with no evaluation. -/
theorem fine_order {p : Gauge.Packet} {t : Bool} {s : Intake.Shape} (hk : s.k = 20)
    (hm : s.m = 174) (ok : s.valid = true) (x : Intake.SheetData s) (direct F : TableCodec.Bank)
    (offsets mask blank root : ℕ)
    (e : p.sheets t = Intake.sheet (sheetWith x phi fineClose direct fineUp F
      offsets mask blank root (rule fineKit phi)) ok) :
    TierWalk.SiteOrder (Gauge.input p) t fun i => rule fineKit phi i.val := by
  refine site_order (M := fineClose) (c := fineUp) ?_ fineWidths ?_ ?_
  · rw [e]
    exact sheet_reads x phi fineClose direct fineUp F offsets mask blank root _ ok
  · rw [e]
    change fineKit.For fineClose fineUp s.k s.m
    rw [hk,hm]
    exact fine_for
  · rw [e]
    exact fun _ _ => rfl

/-- The site stage of the walk for the coarse tier. -/
theorem coarse_order {p : Gauge.Packet} {t : Bool} {s : Intake.Shape} (hk : s.k = 10)
    (hm : s.m = 92) (ok : s.valid = true) (x : Intake.SheetData s) (direct F : TableCodec.Bank)
    (offsets mask blank root : ℕ)
    (e : p.sheets t = Intake.sheet (sheetWith x phi coarseClose direct coarseUp F
      offsets mask blank root (rule coarseKit phi)) ok) :
    TierWalk.SiteOrder (Gauge.input p) t fun i => rule coarseKit phi i.val := by
  refine site_order (M := coarseClose) (c := coarseUp) ?_ coarseWidths ?_ ?_
  · rw [e]
    exact sheet_reads x phi coarseClose direct coarseUp F offsets mask blank root _ ok
  · rw [e]
    change coarseKit.For coarseClose coarseUp s.k s.m
    rw [hk,hm]
    exact coarse_for
  · rw [e]
    exact fun _ _ => rfl

end Tables
