import Growth1324.Upper.Check.Contours.Close.TierOrders
import Tests.Upper.Contours.Close.StoredSites

/-! The stored word of coarse site 3300 with one bit of lane 7, block 3 changed. The production
site test refuses it. -/
namespace Tables
open CloseRule Packed

theorem flip_lane : ¬ valueAt 192 ((2*92+1)*3+7) (2^161)
      ((coarseGroupsPart100 >>> (248640*0)) % 2^248640 ^^^ 2^(192*((2*92+1)*3+7)+4)) =
    valueAt 192 ((2*92+1)*3+7) (2^161) (rule coarseKit phi 3300) := by
  decide +kernel

theorem flip_refused {D : Assembly.Tier 16796} (h : Reads D phi coarseClose coarseUp)
    (hk : D.k = 10) (hm : D.m = 92) :
    Fused.siteWith D (Fused.limit D.pack.a (D.pack.w*7)) (Fused.highMask D.pack.a (D.pack.w*7))
      ⟨3300,by decide⟩
      ((coarseGroupsPart100 >>> (248640*0)) % 2^248640 ^^^ 2^(192*((2*92+1)*3+7)+4)) = false := by
  refine rule_rejects h coarseWidths (by rw [hk,hm]; exact coarse_for) ⟨3300,by decide⟩
    (t := 3) (l := 7) (by decide) (by omega) ?_
  rw [hm]
  exact flip_lane

end Tables
