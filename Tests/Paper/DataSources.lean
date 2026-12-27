import Tests.Paper.DataDefinitions

/-! # Reading the representative forests from the source word -/

namespace PaperLower
open Domino Domino.Motif Domino.Motif.Bind
open Domino.Checker Domino.Checker.Direct Domino.Checker.Direct.Cuts
open Domino.Motif.Bind.Ticks.Real (ps seed)
open Domino.Motif.Bind.Ticks.Full (sheet)
noncomputable section

/-- The first gap that closes the leading tree ends its child block. -/
private def childCount : ℕ → Code → ℕ
  | _, [] => 0
  | n, x :: xs => bif Nat.ble n x then 0 else childCount (n+1) xs + 1

/-- Decode the children after the entrance gap and the remaining trees.
Only the forward traversal of the result is trusted below. -/
private def decode : ℕ → Code → Forest
  | 0, _ => .nil
  | _+1, [] => .nil
  | n+1, x :: xs =>
    let k := childCount 1 (x :: xs)
    .node (decode n (xs.take k)) (decode n (xs.drop k))

private def checkMark (i : ℕ) : Bool :=
  let a := Ticks.markCell Ticks.Real.marksWord i
  Nat.blt 0 a.2.budget && decide (digits (decode 19 a.1) = a.1)

private def checkBlock (k : ℕ) : Bool :=
  (List.range 50).all fun i => checkMark (50*k+i)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked : (List.range 48).all checkBlock = true := by decide +kernel

private theorem mark_get (w n : ℕ) (i : Fin (Ticks.marksOf w n).length) (hi : i.val < n) :
    (Ticks.marksOf w n).get i = Ticks.markCell w i.val := by
  have e : (Ticks.marksOf w n)[i.val]? = some (Ticks.markCell w i.val) := by
    change ((List.range n).map (Ticks.markCell w))[i.val]? = some (Ticks.markCell w i.val)
    rw [List.getElem?_map,List.getElem?_range hi]
    rfl
  rw [List.getElem?_eq_getElem i.isLt] at e
  exact Option.some.inj e

theorem source_forest (i : Rep) : (∃ F : Forest, Context.code F = rep i) ∧ 0 < B i := by
  have hi := i.isLt.trans_eq SourceLink.ps_length
  have h := List.all_eq_true.mp checked (i.val / 50) (List.mem_range.mpr (by omega))
  have t := List.all_eq_true.mp h (i.val % 50) (List.mem_range.mpr (by omega))
  rw [Nat.div_add_mod] at t
  have get : ps.get i = Ticks.markCell Ticks.Real.marksWord i.val :=
    mark_get Ticks.Real.marksWord 2400 i hi
  change (∃ F : Forest, Context.code F = (ps.get i).1) ∧
    0 < ((ps.get i).2.budget : ℝ) / 10^16
  rw [get]
  obtain ⟨pos,eq⟩ := Bool.and_eq_true_iff.mp t
  refine ⟨⟨_,(code_digits _).trans (of_decide_eq_true eq)⟩,?_⟩
  exact div_pos (Nat.cast_pos.mpr (Nat.blt_eq.mp pos)) (by norm_num)

end
end PaperLower
