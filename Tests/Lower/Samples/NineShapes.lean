module

public import Tests.Lower.Samples.NineShapesTable

/-! # Matched price slice for a second menu

All profiles of sizes zero through three, in profile order. The
target and intervals are identical to the earlier nine-row slice.
-/
@[expose] public section
namespace Domino.Pruned
open Checker Checker.Direct ShortEleven

def marks : List (Code × Mark) := [
  ([],⟨2891030976753520,-63343548,-5180750⟩),
  ([1],⟨4041369386761321,-28962241,-9056715⟩),
  ([0, 2],⟨4748809581388580,-21328541,-15608⟩),
  ([1, 2],⟨6357422182203405,4968553,-10591426⟩),
  ([0, 0, 3],⟨5577833415064044,-13639275,9076979⟩),
  ([0, 1, 3],⟨5710995691338130,-11004902,10065067⟩),
  ([0, 2, 3],⟨7764721313091345,16489383,2833137⟩),
  ([1, 0, 3],⟨7433989087370044,11275539,-1339975⟩),
  ([1, 2, 3],⟨10079184118584572,37701934,-6363596⟩)]

def checks (ps : List (Code × Mark)) :=
  ps.zipIdx.all fun (a,i) ↦ (ps.take (i+1)).all (test config (lookup config bands) a)

set_option maxRecDepth 8000

theorem same_keys : marks.map Prod.fst = sample.map Prod.fst := by rfl

theorem complete : marks.all valid = true := by decide +kernel

theorem pair_checks : checks marks = true := by decide +kernel

theorem reject_price :
    checks (marks.set 0 ([],⟨2891030976753523,-63343548,-5180750⟩)) = false := by
  decide +kernel

end Domino.Pruned
