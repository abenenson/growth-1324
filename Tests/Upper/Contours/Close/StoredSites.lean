import Growth1324.Upper.Check.Contours.Close.FineConstants
import Growth1324.Upper.Check.Contours.Close.CoarseConstants
import Tests.Upper.Contours.Close.FineWord
import Tests.Upper.Contours.Close.CoarseWord
import Growth1324.Upper.Check.Contours.Close.ComputedPlan
import Growth1324.Upper.Check.Contours.Close.TierOrders

/-! The production site test on stored literals at fine site 1700 and coarse site 3300.

Each site is the first word of stored part 100 of its tier. The two sites were chosen before
any comparison. -/
namespace Tables
open CloseRule

/-- Any bank with the production header and this part reads the rule at the site. -/
theorem fine_stored {b : TableCodec.Bank} (s : b.stride = 469056) (p : b.per = 17)
    (n : b.total = 16796) (part : b.parts.get 0 b.depth 100 = fineGroupsPart100) :
    b.nat 1700 = rule fineKit phi 1700 := by
  rw [TableCodec.Bank.nat,TableCodec.Bank.part,ite_eq_left (by rw [n]; decide),s,p,
    show 1700/17 = 100 from rfl,show 1700 % 17 = 0 from rfl,part]
  exact fine_site

theorem coarse_stored {b : TableCodec.Bank} (s : b.stride = 248640) (p : b.per = 33)
    (n : b.total = 16796) (part : b.parts.get 0 b.depth 100 = coarseGroupsPart100) :
    b.nat 3300 = rule coarseKit phi 3300 := by
  rw [TableCodec.Bank.nat,TableCodec.Bank.part,ite_eq_left (by rw [n]; decide),s,p,
    show 3300/33 = 100 from rfl,show 3300 % 33 = 0 from rfl,part]
  exact coarse_site

/-- The stored literal passes the production site test at the site, in every tier that reads
the production banks and has the specified dimensions. -/
theorem fine_accepts {D : Assembly.Tier 16796} (h : Reads D phi fineClose fineUp)
    (hk : D.k = 20) (hm : D.m = 174) :
    Fused.siteWith D (Fused.limit D.pack.a (D.pack.w*7)) (Fused.highMask D.pack.a (D.pack.w*7))
      ⟨1700,by decide⟩ ((fineGroupsPart100 >>> (469056*0)) % 2^469056) = true := by
  rw [fine_site]
  exact rule_site h fineWidths (by rw [hk,hm]; exact fine_for) ⟨1700,by decide⟩

theorem coarse_accepts {D : Assembly.Tier 16796} (h : Reads D phi coarseClose coarseUp)
    (hk : D.k = 10) (hm : D.m = 92) :
    Fused.siteWith D (Fused.limit D.pack.a (D.pack.w*7)) (Fused.highMask D.pack.a (D.pack.w*7))
      ⟨3300,by decide⟩ ((coarseGroupsPart100 >>> (248640*0)) % 2^248640) = true := by
  rw [coarse_site]
  exact rule_site h coarseWidths (by rw [hk,hm]; exact coarse_for) ⟨3300,by decide⟩

end Tables
