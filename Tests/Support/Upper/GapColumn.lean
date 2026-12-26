import Tests.Support.Upper.GapRowsJoin

/-! States 0 to 255 of free-gap column 1, from the stored rows, against the stored word of the
column over all 16,796 states. -/
set_option Elab.async false
namespace GapReal
open GapRow PayPack PayBlocks

/-- The stored word and size of column 1. The other columns are not loaded. -/
noncomputable def column : PayPack.Row :=
  fun j => if j.val = 1 then (Int.ofNat psi01,Int.ofNat size01) else (0,0)

/-- The low 256 fields of the same word, for the column of these states alone. -/
noncomputable def start : PayPack.Row := fun j =>
  if j.val = 1 then (cut 480 (Int.ofNat psi01) 0 256,Int.ofNat peak01) else (0,0)

theorem block1 : part 480 gapOffset (gap first (1 : Fin 26).val) (column 1).1 0 256
    (Int.ofNat peak01) = true := by decide +kernel

theorem start1 : part 480 gapOffset (gap first (1 : Fin 26).val) (start 1).1 0 256
    (Int.ofNat peak01) = true := by decide +kernel

theorem join1 : joinOK 480 256 gapOffset (start 1) [(256,Int.ofNat peak01)] = true := by
  decide +kernel

/-- The block of the real column, for the unchanged free gap of the real rows and walks. -/
theorem real1 : part 480 gapOffset (fun i => extend (psi row path) i 1) (column 1).1 0 256
    (Int.ofNat peak01) = true :=
  part_of_rows 1 (by decide) rows256 block1

/-- Through `column_of_blocks` with nothing left open: the column of the first 256 states alone. -/
theorem column256 : PayShift.column 480 gapOffset
    (fun i : Fin 256 => psi row path (i.castLE (by decide))) start 1 = true :=
  column_of_start start 1 (by decide) rows256 start1 join1

/-- Through `column_of_blocks` for all 16,796 states. The blocks from state 256 on and the join are
premises and are not checked here. -/
theorem column1_of_rest (l : Plan)
    (rest : Parts 480 gapOffset (fun i => extend (psi row path) i 1) (column 1).1 256 l)
    (join : joinOK 480 16796 gapOffset (column 1) ((256,Int.ofNat peak01)::l) = true) :
    PayShift.column 480 gapOffset (psi row path) column 1 = true :=
  column_of_first column 1 l (by decide) rows256 block1 rest join

end GapReal
