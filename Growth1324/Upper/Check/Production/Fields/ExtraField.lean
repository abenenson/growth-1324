import Growth1324.Upper.Check.Production.Join.PacketReads
import Growth1324.Upper.Check.Basis.Extra.AllSites

/-! The field `extra` of the one common packet, from the test of all sites and tiers.

`ExtraSites.extra_field` asks for the stored walks and for the field `walks`. The first holds for
the common packet by `walk_at`, so only the field `walks` is left as an argument. -/

namespace RealTables
open PacketJoin (real input cache basis)
open Sharded (window)

theorem extra_from_inputs
    (same : ExtraSites.SameWalks (real Y))
    (walks : ∀ j : Fin 5, window (PayTab.walkOK (input (real Y)) (cache (real Y))) j.val = true) :
    ∀ t, ∀ j : Fin 5, window (ExtraZ.siteOK SiteIndex.numbering (PacketJoin.q (real Y))
      (basis (real Y) t) 40) j.val = true :=
  ExtraSites.extra_field RealTables.Y same walks

theorem extra_of_walks
    (walks : ∀ j : Fin 5, window (PayTab.walkOK (input (real Y)) (cache (real Y))) j.val = true) :
    ∀ t, ∀ j : Fin 5, window (ExtraZ.siteOK SiteIndex.numbering (PacketJoin.q (real Y))
      (basis (real Y) t) 40) j.val = true :=
  extra_from_inputs RealTables.walk_at walks

end RealTables
