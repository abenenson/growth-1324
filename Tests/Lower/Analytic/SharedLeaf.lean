module

public import Growth1324.Lower.Analytic.Turn.Leaf.LeafTwelvePlaces
public import Growth1324.Lower.Analytic.Turn.Leaf.LeafThirtyOnePlaces

/-! # Adverse wiring and rounding checks for the shared leaf -/
@[expose] public section
namespace Domino.Motif.Eight.LeafTop
open Station SourceBox Spatial
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

theorem wrongDivisor :
    (base row12 {solve12 with dz := flat solve12.du} prior12).leaf.v ≠ baseRow12.leaf.v ∧
    (base row31 {solve31 with dz := flat solve31.du} prior31).leaf.v ≠ baseRow31.leaf.v ∧
    (base row12 {solve12 with dz := {solve12.dz with v := O}} prior12).leaf.v.ok = false := by
  decide +kernel

/-- A scalar example distinguishes the two orders, and the resulting jets differ at both precisions. -/
theorem quotientOrder :
    let t : Compact.Cell 1 := .constant 2
    let q : Compact.Cell 1 := .constant 1
    let d : Compact.Cell 1 := .constant 5
    t*q/d = ⟨0,2,true⟩ ∧ t/d*q = ⟨0,1,true⟩ ∧
    row12.time*topRow12/solve12.dz ≠ row12.time/solve12.dz*topRow12 ∧
    row31.time*topRow31/solve31.dz ≠ row31.time/solve31.dz*topRow31 := by
  decide +kernel

theorem mixedGuard :
    (base row12 {solve12 with dz := {solve12.dz with z := O}} prior12).leaf.sz ≠
      baseRow12.leaf.sz ∧
    (base row31 {solve31 with dz := {solve31.dz with z := O}} prior31).leaf.sz ≠
      baseRow31.leaf.sz ∧
    let s := coordinate (Compact.Cell.zero (p := 1)) true
    let z := coordinate (Compact.Cell.zero (p := 1)) false
    (s/(one-z)).dd true false = Compact.Cell.one ∧
    (s/(one-z)).dd false true = Compact.Cell.one := by
  decide +kernel

theorem invalidFlag :
    let v := {prior12 with last := {prior12.last with sz := {prior12.last.sz with ok := false}}}
    let a := {prior31 with value := {prior31.value with v := {prior31.value.v with ok := false}}}
    valid v.last = false ∧ (base row12 solve12 v).leaf.sz.ok = false ∧
    valid a.value = false ∧ (base row31 solve31 a).freeQ.v.ok = false := by
  decide +kernel

end Domino.Motif.Eight.LeafTop
