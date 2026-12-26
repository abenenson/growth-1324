import Growth1324.Upper.Data.Facts.Sites.Residual.Part000
import Growth1324.Upper.Data.Facts.Sites.Residual.Part001
import Growth1324.Upper.Data.Facts.Sites.Residual.Part002
import Growth1324.Upper.Data.Facts.Sites.Residual.Part003
import Growth1324.Upper.Data.Facts.Sites.Residual.Part004

/-! The field `sites` of `PacketJoin.Checks`, its refusals and the presence of what it reads. -/
namespace PacketFields
open Word22
open PacketJoin (Tables Checks real bank mapsFile)
open _root_.Tables (phi)

/-- **The field `sites` of `Checks (real Y) c`:** all 16796 sites. No premise on `Y`. -/
theorem sites (Y : Tables) : ∀ j : Fin 5, Sharded.window (bank (real Y)).siteOK j.val = true
  | ⟨0,_⟩ => sites0 Y
  | ⟨1,_⟩ => sites1 Y
  | ⟨2,_⟩ => sites2 Y
  | ⟨3,_⟩ => sites3 Y
  | ⟨4,_⟩ => sites4 Y

/-- The statement is that of the field, word for word. -/
example {Y : Tables} {c : Bool → ℕ → TierWalk.Cursor} (k : Checks (real Y) c) :
    type_of% k.sites := sites Y

/-! ### Presence -/

/-- All 436696 features are stored: the statement of `Present.features`. -/
theorem features_here (Y : Tables) : PacketJoin.featuresHere (real Y).φ = true :=
  PacketJoin.real_features Y

/-- All 43 chunks of the coefficient file are stored. -/
theorem chunks_here : PacketJoin.fileHere 43196 1024 6 PacketJoin.mapsTree = true :=
  PacketJoin.maps_here

/-- The copy vector is not a default: its first coordinate is the stored number. -/
theorem vector_head : copyVector 0 = 302204573 ∧ copyVector 0 ≠ 0 := by
  constructor <;> decide +kernel

/-! ### Refusals -/

/-- At the two sites that lie across two parts, one part alone lacks a feature and is refused. -/
theorem cross_refused : siteTest copies (block phi 0 7332 1) 0 = false ∧
    siteTest copies (block phi 1 14665 1) 0 = false := by
  constructor <;> decide +kernel

/-- Feature 0 raised by one, and feature 13 raised by `2^30`, are refused at site 7332. -/
theorem feature_refused : siteTest copies (single phi 7332 + 1) 0 = false ∧
    copyOK copies (single phi 7332 + 2^(44*13+30)) 0 = false := by
  constructor <;> decide +kernel

/-- The copy vector with first coordinate 0 instead of 302204573 is refused at site 16385. -/
theorem vector_refused : copyOK { copies with W := { copies.W with
    parts := .leaf (slice mapsFile.chunk 32112 7 1 3 - 302204573) } } (single phi 16385) 0 =
      false := by decide +kernel

/-- Index 25 defaults to zero in a length-25 row. The sign test rejects site 16384 truncated to 25 fields. -/
theorem short_refused : (TableCodec.natRow phi 25 16384).length = 25 ∧
    ((TableCodec.natRow phi 25 16384)[25]?.getD 0) = 0 ∧
      signsOK (single phi 16384 % 2^(44*25)) 0 = false := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

end PacketFields
