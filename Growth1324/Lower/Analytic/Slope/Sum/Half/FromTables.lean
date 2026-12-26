module

public import Growth1324.Lower.Analytic.Slope.Sum.Pages.FourteenCells
public import Growth1324.Lower.Analytic.Slope.Sum.Chunks.PinnedLength
public import Growth1324.Lower.Analytic.Slope.Packed.PromotedLine.RecordTables
public import Growth1324.Lower.Analytic.Slope.Packed.Arithmetic.SeriesLawsHold
public import Growth1324.Lower.Analytic.Slope.Packed.Line.ConstantTests
public import Growth1324.Lower.Analytic.Slope.Rows.LineResponse
public import Growth1324.Lower.Analytic.Slope.Turn.HeadInteger

/-! # The slope half from tables

`rising_of_tables` ends in `Join.Rising P.law`. Its premises are

* `OpenEnv`: the literal constants of the red root and of the zero of the divisor belong to the actual turn. This is
  a statement about reals. `open_env` in `Growth1324.Lower.Analytic.Slope.Sum.Chunks.TurnConstants` proves it.
* `cover`: the pages list the menu except the empty label, once. The menu is a variable here.
* Tests over literals include one `fullOk` per entry, three checks per chunk (`keysOk`, `ratesOk`, `chunkOk`), one leaf rate equation and one
  accepted test.

Everything else is discharged: the packed laws, the constants of the line, the fixed line and the head. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack.Stored
open Det Forest
open Checker.Direct.Cuts (nodes)
noncomputable section

/-- WHAT IS ASKED OF THE CONSTANTS: the red root, the ready anchors, and the promoted block at the zero of the undepthed
divisor, all at length 19. -/
def OpenEnv : Prop := ∃ S : Sites, S.n = 19 ∧ S.nf = 19 ∧ siteDiv none τ S.f = 0 ∧ EnvRel S env ∧ NilsRel S env ∧
  BlkRel 19 S.f env.f.none

/-- The constants of the line need no premise but the packed laws. -/
theorem line_ready (P : PackLaws) : LineEnv env := by
  have t := Bool.and_eq_true_iff.mp line_tests
  have r := Bool.and_eq_true_iff.mp line_rest
  exact line_env P line_safe line_len line_base t.1 t.2 r.1 r.2

/-- The Boolean of a label gives all its rows, from the facts about the constants alone. -/
theorem label_sound (C : OpenEnv) {u : Forest} {r : Rec} (ok : fullOk u r = true) : RecFacts u r := by
  obtain ⟨le,ok⟩ := Bool.and_eq_true_iff.mp ok
  exact (env_sound packLaws C (Nat.le_of_ble_eq_true le) ok).2

end
end Domino.Motif.Eight.Arith.Pack.Stored

namespace Domino.Motif.Bind
open Finset Forest Eight Eight.Arith Eight.Trajectory Eight.Trajectory.SlopePage Eight.Spatial
open Eight.Arith.Pack.Stored (OpenEnv fullOk label_sound)
noncomputable section

variable {m : Menu} {P : LawPacket m} {ι : Type} {I : Finset ι} {E : ι → List Entry} {c : ι → Wide}

/-- THE SLOPE HALF FROM TABLES. -/
theorem rising_of_tables (constants : OpenEnv) (cover : Pages (m.labels.erase .nil) I fun k ↦ labelsOf (E k))
    (labels : ∀ k ∈ I, ∀ e ∈ E k, fullOk e.u e.r = true) (keys : ∀ k ∈ I, keysOk (E k) = true)
    (rates : ∀ k ∈ I, ratesOk P.rates.rate (E k) = true) (sums : ∀ k ∈ I, chunkOk (E k) (c k) = true)
    (leaf : P.rates.rate false Eight.leaf 0 = leafRate)
    (accepted : passes (tested (totalBox (wideSum I c).mass) (closeWide (wideSum I c)) lineCells headCell) = true) :
    Join.Rising P.law :=
  rising_of_chunks cover keys rates (fun k hk e he ↦ label_sound constants (labels k hk e he)) sums line_facts
    (head_cell_facts leaf) accepted

end
end Domino.Motif.Bind
