module

public import Tests.Lower.Prices.StoredPositions
public import Tests.Lower.Prices.RefusedRows

/-! # The checks of the guard, kept by the list of packs

`packsOk` must refuse what `guardShard` refuses, also when the bad shard stands beside a good
one. Each refused pack differs from an accepted one in the named place.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Shard.Cut.KeptHand
open Domino.Matched Domino.Tier Rows Accept CoverHand
noncomputable section

/-- The accepted table with one more pack behind it. -/
def beside (k : Pack) : Bool :=
  packsOk Bank.shortC Bank.shortF [⟨[4,1],table,Accept.rows⟩,k]

/-- Four equal columns with one page of one lane, at denominator one. -/
def unitPack (p : Page) (d : Cost.Cells) : Pack :=
  ⟨[1],⟨1,List.replicate 4 {plain with pages := [p]}⟩,List.replicate 4 [d]⟩

/-- Width: the rate `2^239-1`, then `2^239`. -/
theorem width_kept : beside (unitPack edgePage (edgeRow (2^239-1))) = true ∧
    beside (unitPack edgePage (edgeRow (2^239))) = false := by decide +kernel

/-- Score: −32 units, then one tick below. The second pack is refused. -/
def lowPack (z : ℕ) : Pack := unitPack (seatPage (o-z)) (honest 1 plain (seatPage (o-z)) [])
theorem score_kept : beside (lowPack 320000000000000000) = true ∧
    beside (lowPack 320000000000000001) = false := by decide +kernel

/-- Length: the page split `[3,1]`, then five others. -/
theorem length_kept : ([[3,1],[4],[1,3],[3],[3,1,1],[3,2]].map fun m ↦
    beside {packOf [3,1] pairs [] with lens := m}) = [true,false,false,false,false,false] := by
  decide +kernel

/-- Denominator: zero with pages, then zero without pages, beside the accepted table. -/
theorem den_kept : beside (packOf [3,1] {pairs with den := 0} []) = false ∧
    beside (packOf [] ⟨0,List.replicate 4 ⟨0,0,0,0,[]⟩⟩ []) = false :=
  ⟨packsOk_den (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)) rfl,
    packsOk_den (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)) rfl⟩

/-- Fallback: a lane whose tie fails passes when it is listed and is refused when it is not,
although the present test accepts it in both cases. -/
theorem fallback_kept : beside (unitPack Reject.backPage (Reject.backRow [0])) = true ∧
    beside (unitPack Reject.backPage (Reject.backRow [])) = false := by decide +kernel

/-- Excess index: a list that names a lane beyond the row is refused in the list of packs. -/
theorem excess_kept : beside (unitPack Reject.backPage (Reject.backRow [0,1])) = false := by
  decide +kernel

end
end Domino.Shard.Cut.KeptHand
