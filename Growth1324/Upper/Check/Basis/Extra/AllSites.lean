import Growth1324.Upper.Data.Facts.Sites.Extra.Part000
import Growth1324.Upper.Data.Facts.Sites.Extra.Part001
import Growth1324.Upper.Data.Facts.Sites.Extra.Part002
import Growth1324.Upper.Data.Facts.Sites.Extra.Part003
import Growth1324.Upper.Data.Facts.Sites.Extra.Part004

/-! The field `extra` of the packet checks, for both tiers, at all 16796 sites.

There is one explicit premise beside the walk check of the packet: `SameWalks`, that the packet
reads the walk table that was tested. It holds one equation for each site. -/

namespace ExtraSites
open Sharded
open PacketJoin (Tables Checks real basis input cache)

/-- **All 384 inequalities at every site.** No table is an argument here. -/
theorem every_site (i : Fin 16796) : Good i := by
  have h := i.isLt
  have c : i.val/4096 = 0 ∨ i.val/4096 = 1 ∨ i.val/4096 = 2 ∨ i.val/4096 = 3 ∨ i.val/4096 = 4 := by
    omega
  rcases c with g|g|g|g|g
  · exact window0 i g
  · exact window1 i g
  · exact window2 i g
  · exact window3 i g
  · exact window4 i g

/-- **The field `extra`** of `Checks (real Y)`: both tiers and all five windows, the
incomplete last one included. The tests behind it were run once, since both tiers read one basis. -/
theorem extra_field (Y : Tables) (same : SameWalks (real Y))
    (walks : ∀ j : Fin 5, window (PayTab.walkOK (input (real Y)) (cache (real Y))) j.val = true) :
    ∀ t, ∀ j : Fin 5, window (ExtraZ.siteOK SiteIndex.numbering (PacketJoin.q (real Y))
      (basis (real Y) t) 40) j.val = true :=
  fun t j => extra_window Y (walk_at same walks) t j.isLt fun i _ => every_site i

/-- The same from the walk check at the tested table itself, with no statement about `walkAt`. -/
theorem extra_direct (Y : Tables)
    (hw : ∀ i, PayWalk.walkOK SiteIndex.numbering (PacketJoin.q (real Y)) i (GapReal.path i) = true) :
    ∀ t, ∀ j : Fin 5, window (ExtraZ.siteOK SiteIndex.numbering (PacketJoin.q (real Y))
      (basis (real Y) t) 40) j.val = true :=
  fun t j => extra_window Y hw t j.isLt fun i _ => every_site i

/-- The field fits the structure of the packet as it stands. -/
theorem fits_checks {Y : Tables} {c : Bool → ℕ → TierWalk.Cursor} (same : SameWalks (real Y))
    (k : Checks (real Y) c) : Checks (real Y) c :=
  { k with extra := extra_field Y same k.walks }

end ExtraSites
