import Growth1324.Upper.Check.Rows.Copies.Shared.PacketFields
import Growth1324.Upper.Data.Records

/-! The record files of the packet and the records that the copy and label checks read.

`agree` compares the sizes of all nine files and every listed chunk as a number, so a chunk under a
wrong name would be found. The premises `CopyFiles` and `LabelFiles` follow for every packet whose
files are the shared record trees. -/

namespace RealTables
open Growth1324.Upper.Data.Decode (recordTrees)
open SharedRead SharedRead.Family
open Word22 (each)

/-- Sizes and listed chunks of each of the nine files. -/
def agree (F G : Decode.Files) (ks : ℕ → List ℕ) : Bool :=
  each (fun i => and (and (Nat.beq (Decode.part F i).n (Decode.part G i).n)
      (Nat.beq (Decode.part F i).per (Decode.part G i).per))
    ((ks i).all fun k => Nat.beq ((Decode.part F i).chunk k) ((Decode.part G i).chunk k))) 9

theorem agree_sound {F G : Decode.Files} {ks : ℕ → List ℕ} (rest : ∀ i, ks (i+8) = [])
    (ok : agree F G ks = true) : Decode.Shares F G ks := by
  have at_ (i : ℕ) (hi : i < 9) := Word22.each_iff.mp ok i hi
  simp only [Bool.and_eq_true,Nat.beq_eq,List.all_eq_true] at at_
  have last (i : ℕ) (h : 8 ≤ i) (H : Decode.Files) : Decode.part H i = Decode.part H 8 := by
    obtain ⟨j,rfl⟩ : ∃ j, i = j+8 := ⟨i-8,by omega⟩
    rfl
  refine ⟨fun i => ?_,fun i => ?_,fun i k m => ?_⟩
  · rcases Nat.lt_or_ge i 9 with h | h
    · exact (at_ i h).1.1
    · rw [last i (by omega) F,last i (by omega) G]
      exact (at_ 8 (by decide)).1.1
  · rcases Nat.lt_or_ge i 9 with h | h
    · exact (at_ i h).1.2
    · rw [last i (by omega) F,last i (by omega) G]
      exact (at_ 8 (by decide)).1.2
  · rcases Nat.lt_or_ge i 8 with h | h
    · exact (at_ i (by omega)).2 k m
    · obtain ⟨j,rfl⟩ : ∃ j, i = j+8 := ⟨i-8,by omega⟩
      rw [rest j] at m
      exact absurd m List.not_mem_nil

/-! ### All windows -/

/-- Eight windows, from window `8q`. One theorem for each block keeps the memory of the kernel small. -/
noncomputable def windowBlock (q : ℕ) : Bool :=
  each (fun r => agree recordTrees.files (fileAt (Nat.add (Nat.mul 8 q) r))
    (partAt (Nat.add (Nat.mul 8 q) r))) 8

theorem block00 : windowBlock 0 = true := by decide +kernel
theorem block01 : windowBlock 1 = true := by decide +kernel
theorem block02 : windowBlock 2 = true := by decide +kernel
theorem block03 : windowBlock 3 = true := by decide +kernel
theorem block04 : windowBlock 4 = true := by decide +kernel
theorem block05 : windowBlock 5 = true := by decide +kernel
theorem block06 : windowBlock 6 = true := by decide +kernel
theorem block07 : windowBlock 7 = true := by decide +kernel
theorem block08 : windowBlock 8 = true := by decide +kernel
theorem block09 : windowBlock 9 = true := by decide +kernel
theorem block10 : windowBlock 10 = true := by decide +kernel
theorem block11 : windowBlock 11 = true := by decide +kernel

theorem blocks (q : ℕ) (h : q < 12) : windowBlock q = true := by
  match q, h with
  | 0, _ => exact block00
  | 1, _ => exact block01
  | 2, _ => exact block02
  | 3, _ => exact block03
  | 4, _ => exact block04
  | 5, _ => exact block05
  | 6, _ => exact block06
  | 7, _ => exact block07
  | 8, _ => exact block08
  | 9, _ => exact block09
  | 10, _ => exact block10
  | 11, _ => exact block11
  | q+12, h => omega

theorem windows (j : ℕ) (h : j < 96) : agree recordTrees.files (fileAt j) (partAt j) = true := by
  have b := blocks (j/8) (by omega)
  unfold windowBlock at b
  have e : agree recordTrees.files (fileAt (Nat.add (Nat.mul 8 (j/8)) (j%8)))
      (partAt (Nat.add (Nat.mul 8 (j/8)) (j%8))) = true :=
    Word22.each_iff.mp b (j%8) (Nat.mod_lt _ (by decide))
  have s : Nat.add (Nat.mul 8 (j/8)) (j%8) = j := Nat.div_add_mod j 8
  rwa [s] at e

theorem marks : agree recordTrees.files records markParts = true := by decide +kernel

/-- No window lists a chunk of the coefficient file. -/
theorem part_rest (j : ℕ) (_ : j < 96) (i : ℕ) : partAt j (i+8) = [] := by
  unfold partAt
  split <;> rfl

theorem marks_rest (i : ℕ) : markParts (i+8) = [] := rfl

variable {X : PacketJoin.Tables}

/-- **`CopyFiles`** for the shared record files. -/
theorem copy_files (e : X.files = recordTrees.files) : CopyFiles X :=
  ⟨fun j h => e ▸ agree_sound (part_rest j h) (windows j h)⟩

/-- **`LabelFiles`** for the shared record files. -/
theorem label_files (e : X.files = recordTrees.files) : LabelFiles X := by
  unfold LabelFiles
  rw [e]
  exact agree_sound marks_rest marks

/-- The edge file in the place of the output file is refused, since its sizes differ. -/
theorem swapped_refused : agree { recordTrees.files with out := recordTrees.files.edge }
    (fileAt 0) (partAt 0) = false := by decide +kernel

end RealTables
