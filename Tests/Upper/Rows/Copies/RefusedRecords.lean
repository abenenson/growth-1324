import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.LabelWindowFiles

/-! Altered real records are refused. Block 8821 of copy window 2 has eight copies. -/
namespace SharedRefusals
open SharedRead P9Leaf Decode
noncomputable section

/-- Output `s` of block 8821 against the record `f`, with the word `u` of the copy vector. -/
def slot (s : Nat) (f : Nat) (more : Nat) : Bool :=
  withConstants records fun c o l top k u =>
    light c o l top k (Nat.add u more) (outW records 8821 s) f

def record (s : Nat) : Nat := copyR records 8821 s

/-- The real slots pass. -/
theorem real_first : slot 0 (record 0) 0 = true := by decide +kernel
theorem real_second : slot 1 (record 1) 0 = true := by decide +kernel

/-- Field 0 of the copy one higher and one lower. -/
theorem higher : slot 0 (Nat.add (record 0) (Nat.pow 2 64)) 0 = false := by decide +kernel
theorem lower : slot 0 (Nat.sub (record 0) (Nat.pow 2 64)) 0 = false := by decide +kernel

/-- Field 5, which must be equal. -/
theorem copied_field : slot 0 (Nat.add (record 0) (Nat.pow 2 384)) 0 = false := by decide +kernel

/-- Field 12, which must be zero. -/
theorem dropped_field : slot 0 (Nat.add (record 0) (Nat.pow 2 832)) 0 = false := by decide +kernel

/-- No gauge. -/
theorem no_gauge : slot 0 (Nat.sub (record 0) (field 64 (record 0) 0)) 0 = false := by
  decide +kernel

/-- Two slots exchanged. -/
theorem exchanged : and (Bool.not (slot 0 (record 1) 0)) (Bool.not (slot 1 (record 0) 0)) =
    true := by decide +kernel

/-- The first copy of the next block that has one. -/
theorem next_block : slot 0 (records.copy.get 216 (Nat.add (cstartAt records 8821) 8)) 0 =
    false := by decide +kernel

/-- Field 20 of the copy vector one higher. -/
theorem vector_entry : slot 0 (record 0) (Nat.pow 2 1280) = false := by decide +kernel

/-- An absent record. The first list has no copy chunk, the second no edge chunk. -/
def without (n i : Nat) : List Nat := cond (Nat.beq n i) [] (copyParts i)

theorem no_copy : run records (without 5) 8821 1 = false := by decide +kernel
theorem no_output : run records (without 3) 8821 1 = false := by decide +kernel
theorem no_edge : run records (without 0) 8821 1 = false := by decide +kernel
theorem with_all : run records (without 9) 8821 1 = true := by decide +kernel

/-- One label marked. -/
def onceMarked : Files :=
  { records with labc := ⟨6919,2048,fun k => Nat.add (records.labc.chunk k)
      (cond (Nat.beq k 0) (Nat.pow 2 160) 0)⟩ }

theorem marked_label : quiet onceMarked markParts 5 1 = false := by decide +kernel
theorem other_label : quiet onceMarked markParts 4 1 = true := by decide +kernel

/-- One coefficient of the fine table moved by `2^50`. -/
theorem large_entry : small (raw (Nat.add (PacketJoin.mapsFile.chunk 3) (Nat.pow 2 498)) 7) =
    false := by decide +kernel
theorem real_entry : small (raw (PacketJoin.mapsFile.chunk 3) 7) = true := by decide +kernel

end
end SharedRefusals
