module

public import Tests.Support.Lower.DamagedWords
public import Growth1324.Lower.Finite.Sites.Walks.Charges

/-! # Refusals at the zero margin and at the charges

**The zero margin.** At site 0 the masked payment of place 18044 holds with equality, so nothing there may be rounded.
The label stands four levels below the cut 240. One unit more in its slack is refused, and so is a charge that falls by
64 units. A decrease of 63 units still passes the branch test.

**The charges.** At the unused places 44680 and 47031 two nearby bills are refused per place.
At 18044 and 44681 the tests reject both neighboring bill rows. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open Domino.Motif.Bind.Rule.Real
open BillTest.Store (bills)

/-! ## The zero margin -/

/-- The state of place 18044, by its four steps below the cut 240. -/
noncomputable def last (mode : Bool) : NatState := [802,2658,7726,18044].foldl
  (fun x p ↦ growS (tableOf (read sites)) mode x (Nat.beq (pointer 1 p) 0) (gapPlace p)) (entry (read sites) mode 240)
/-- What place 18044 needs, in lane `i`: the slack and one, times the rate. -/
noncomputable def needs (mode : Bool) (i : ℕ) : ℕ := lane 192 (Nat.mul (Nat.add units ((tableOf (read sites)).slack mode 18044 0))
  ((tableOf (read sites)).rate mode 18044 0)) i
/-- What it has, in lane `i`. -/
noncomputable def pays (mode : Bool) (i : ℕ) : ℕ :=
  lane 192 (Nat.mul (runP ((tableOf (read sites)).charge 18044) (last mode).2) unit) i

/-- Site 0 has zero masked margin and positive unmasked margin. Sites 1 and 79 have positive masked margins. -/
theorem margin : needs true 0 = pays true 0 ∧ needs false 0+9200000000000000 = pays false 0 ∧
    needs true 1+15800000000000000 = pays true 1 ∧ needs true 79+5900000000000000 = pays true 79 := by decide +kernel

theorem branch_real : branchAt (read sites) false 240 = true ∧ branchAt (read sites) true 240 = true := by decide +kernel

/-- **One unit more in the slack is refused**, at site 0 and at others. -/
theorem slack_0 : branchAt (more (read sites) 18044 0 64 1) true 240 = false := by decide +kernel
theorem slack_1 : branchAt (more (read sites) 18044 1 64 1) true 240 = false := by decide +kernel
theorem slack_79 : branchAt (more (read sites) 18044 79 64 1) true 240 = false := by decide +kernel
theorem slack_exact : branchAt (more (read sites) 18044 0 0 1) false 240 = false := by decide +kernel
/-- Each mode reads its own slack. -/
theorem slack_other : branchAt (more (read sites) 18044 0 0 1) true 240 = true ∧
    branchAt (more (read sites) 18044 0 64 1) false 240 = true := by decide +kernel

/-- **A charge that is too small by 64 units is refused**, and one that is too small by 63 passes this test. In lane 1 it
takes 309 units. -/
theorem charge_0 : branchAt (less (read sites) 18044 0 128 64) true 240 = false ∧
    branchAt (less (read sites) 18044 0 128 63) true 240 = true := by decide +kernel
theorem charge_1 : branchAt (less (read sites) 18044 1 128 309) true 240 = false ∧
    branchAt (less (read sites) 18044 1 128 308) true 240 = true := by decide +kernel

/-! ## The charges -/

/-- At place 18044 the charge test refuses a change of one unit either way in lanes 0, 27, 40 and 79. -/
theorem due_unit : paidAt (read sites) 18044 18043 = true ∧
    (∀ i ∈ [0,27,40,79], paidAt (more (read sites) 18044 i 128 1) 18044 18043 = false ∧
      paidAt (less (read sites) 18044 i 128 1) 18044 18043 = false) := by decide +kernel

/-- **The charge of the neighboring place**, on both sides and across a label without a bill. -/
theorem due_neighbor : paidAt (read sites) 18044 18042 = false ∧ paidAt (read sites) 18044 18044 = false ∧
    paidAt (read sites) 44681 44679 = true ∧ paidAt (read sites) 44681 44678 = false ∧
    paidAt (read sites) 44681 44680 = false := by decide +kernel

/-- At two unused labels `keep` alone passes. Adding one unit in lanes 0, 27, 40 or 79 fails. -/
theorem due_skipped : bareAt (read sites) 44680 = true ∧ bareAt (read sites) 47031 = true ∧
    (∀ i ∈ [0,27,40,79], bareAt (more (read sites) 44680 i 128 1) 44680 = false ∧
      bareAt (more (read sites) 47031 i 128 1) 47031 = false) ∧
    paidAt (read sites) 44680 44678 = false ∧ paidAt (read sites) 44680 44679 = false ∧
    paidAt (read sites) 47031 47029 = false ∧ paidAt (read sites) 47031 47030 = false := by decide +kernel

/-- A paid label without its bill, and a row that is not there. -/
theorem due_absent : bareAt (read sites) 18044 = false ∧ bareAt (read sites) 1 = false ∧ bareAt (read sites) 0 = true ∧
    paidAt (read sites) 18044 59649 = false ∧ bills.find 59649 = none := by decide +kernel

/-- **The scan around the first skipped label.** It refuses a bill there, a charge from the next place, a row that is
offset at the start, and a wrong end index. -/
theorem due_scan : dueOk (read sites) 64 44672 44671 44734 = true ∧
    dueOk (more (read sites) 44680 40 128 1) 64 44672 44671 44734 = false ∧
    dueOk (fun q ↦ read sites (bif Nat.beq q 44690 then 44691 else q)) 64 44672 44671 44734 = false ∧
    dueOk (read sites) 64 44672 44670 44734 = false ∧ dueOk (read sites) 64 44672 44672 44734 = false ∧
    dueOk (read sites) 64 44672 44671 44735 = false ∧ dueOk (read sites) 64 44672 44671 44733 = false := by decide +kernel

/-- `siteOk` accepts 59999 and fails at 60000, where `floorAt` also fails. -/
theorem no_word : siteOk (read sites 59999) = true ∧ siteOk (read sites 60000) = false ∧ floorAt (read sites) 60000 = false := by
  decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
