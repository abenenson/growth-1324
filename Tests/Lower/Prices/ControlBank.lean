module

public import Growth1324.Lower.Finite.Pages.Tiers.LiteralPanel
public import Growth1324.Lower.Finite.Pages.ExponentialWords

/-! # A small certified bank for the controls

The entries are powers of two dyadic numbers, so that every step of the chain is an equation.
Nothing here is trusted: `bank_ok` and `short_ok` are the two checks that a reader must pay.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Shard.Cut.Bank
open Domino.Tier

/-- The zero short bank fails its check against `wide`. See `Tests.Lower.Prices.Limits` for a false lane it accepts. -/
theorem zeros_refused : (Cost.shortBank 0 0).check wide = false := by decide +kernel

end Domino.Shard.Cut.Bank
