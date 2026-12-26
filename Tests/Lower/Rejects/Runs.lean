import Tests.Lower.Runs.TwoSidedBounds

/-! Each marked item must give exactly one error containing its marker's diagnostic text. The item
above the first marker is the accepted twin of U6. An error there is a failure. The other accepted
twins are in `Tests/Lower/Runs/TwoSidedBounds.lean`: `shelf_ok`, `cut_controls`, `cover`, `root_ok`,
`twin_ends`, `rows_twin`, `box_one`, `twin_first` and `twin_start`. -/

open Domino.Motif Domino.Motif.Bind Domino.Checker.Direct Domino.Checker.Direct.Cuts
open Domino.Checker.Direct.Cuts.Jump Clients.RunTests

example : 2 ∈ priorN paidCodes [1,2,3] := by decide +kernel

-- U1 | proved that the proposition | the upper end of one row is one unit too small
example : (put [1] ⟨11267831542479284,11267831542479284⟩ shelf).ok params = true := by
  decide +kernel

-- U2 | proved that the proposition | a negative upper entry
example : cutOK shelf.read (one 0 (-1)) [1,2] 1 = true := by decide +kernel

-- U3 | proved that the proposition | a zero upper entry
example : cutOK shelf.read (one 0 0) [1,2] 1 = true := by decide +kernel

-- U4 | proved that the proposition | an interval that the store does not contain
example : CoverLaw (without [0,2] shelf).read paidCodes := by decide +kernel

-- U5 | proved that the proposition | a root box one unit too low
example : rootOK ⟨grid,⟨1112517793481346381433349,1112517793481346381433349⟩⟩ 48 = true := by
  decide +kernel

-- U6 | proved that the proposition | cut two is not a prior cut of [0,2,3], because [0,2] is unpaid
example : 2 ∈ priorN paidCodes [0,2,3] := by decide +kernel

-- U7 | Type mismatch | the upper inequality reversed
example : ∀ p i, paid.pick p = some i → ∀ k ∈ paid.prior p,
    tick (written.right p k) ≤
      run (Cuts.rate grid) (den grid r8) (Jump.suffix p (max 1 k)) := by
  with_reducible exact fun p i hp k hk ↦ (written_facts.paths p i hp k hk).2

-- U8 | SmallRoot (grid + 1) r | rows checked at one grid used at another
example {r : ℝ} (hr : SmallRoot (grid+1) r) (valid : params.Valid r) {e : Box}
    (he : shelf.read [1] = some e) :
    e.Holds (grain*run (Cuts.rate params.g) (den params.g r) [1]) :=
  enclosed (h := params) hr valid rows (show Normal [1] from rfl) he

-- U9 | S.ok Clients.RunTests.params = false | a table whose check returned false
example {S : Shelf} (bad : S.ok params = false) {e : Box} (he : S.read [1] = some e) :
    e.Holds (grain*run (Cuts.rate grid) (den grid r8) [1]) :=
  Shelf.sound small_root (root_valid root_ok small_root) bad (show Normal [1] from rfl) he

-- U10 | Type mismatch | the strict upper inequality
example (hp : paid.pick [1] = some ()) (hk : 0 ∈ paid.prior [1]) :
    run (Cuts.rate grid) (den grid r8) (Jump.suffix [1] (max 1 0)) < tick (written.right [1] 0) := by
  with_reducible exact (written_facts.paths [1] () hp 0 hk).2

-- U11 | Type mismatch | cut zero read from position zero
example (hp : paid.pick [1,2] = some ()) (hk : 0 ∈ paid.prior [1,2]) :
    run (Cuts.rate grid) (den grid r8) (Jump.suffix [1,2] 0) ≤ tick (written.right [1,2] 0) := by
  with_reducible exact (written_facts.paths [1,2] () hp 0 hk).2
