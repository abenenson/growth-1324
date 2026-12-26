import Growth1324.Upper.Check.Production.Join.PacketTables

/-! Presence of the ten record files of the packet, apart from every check.

A record that is not stored reads as 0, and a test may accept that 0. So no check stands for
presence. The counts are the ones that `PacketJoin.Present` asks for. One walk over each tree
proves them. No chunk is opened. -/

namespace RealTables
open PacketJoin (fileHere real)
open PayTab (Tab)

/-- The first `n` places of a tree of height `h` hold a leaf. -/
def filled {α : Type} : Tab α → ℕ → ℕ → Bool
  | .leaf _, 0, n => decide (n ≤ 1)
  | .node l r, h+1, n =>
    if n ≤ 2^h then filled l h n else filled l h (2^h) && filled r h (n-2^h)
  | _, _, _ => false

theorem filled_here {α : Type} (t : Tab α) (h n : ℕ) (ok : filled t h n = true) {i : ℕ}
    (hi : i < n) : Base.here t h i = true := by
  induction t generalizing h n i with
  | leaf a =>
    cases h with
    | zero =>
      have := of_decide_eq_true ok
      obtain rfl : i = 0 := by omega
      rfl
    | succ h => exact absurd ok Bool.false_ne_true
  | node l r hl hr =>
    cases h with
    | zero => exact absurd ok Bool.false_ne_true
    | succ h =>
      rw [filled] at ok
      rw [Base.here]
      split_ifs at ok with le
      · rw [ite_eq_left (by omega)]
        exact hl h n ok hi
      · rw [Bool.and_eq_true] at ok
        split_ifs with lt
        · exact hl h _ ok.1 lt
        · exact hr h _ ok.2 (by omega)

/-- **Presence of a file** of `n` records from one walk over its `c` chunks. -/
theorem file_here {n per d c : ℕ} {t : Tab ℕ} (live : 0 < per) (count : (n-1)/per+1 = c)
    (ok : filled t d c = true) : fileHere n per d t = true := by
  subst count
  rw [fileHere,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact ⟨live,fun p hp => filled_here _ _ _ ok (List.mem_range.mp hp)⟩

theorem edge_here : fileHere 392348 256 11 T.edge = true :=
  file_here (c := 1533) (by decide) (by decide) (by decide +kernel)
theorem gauge_here : fileHere 392348 1024 9 T.gauge = true :=
  file_here (c := 384) (by decide) (by decide) (by decide +kernel)
theorem start_here : fileHere 392349 2048 8 T.start = true :=
  file_here (c := 192) (by decide) (by decide) (by decide +kernel)
theorem out_here : fileHere 1043642 64 14 T.out = true :=
  file_here (c := 16307) (by decide) (by decide) (by decide +kernel)
theorem cstart_here : fileHere 392349 2048 8 T.cstart = true :=
  file_here (c := 192) (by decide) (by decide) (by decide +kernel)
theorem copy_here : fileHere 74685 64 11 T.copy = true :=
  file_here (c := 1167) (by decide) (by decide) (by decide +kernel)
theorem label_here : fileHere 6918 64 7 T.label = true :=
  file_here (c := 109) (by decide) (by decide) (by decide +kernel)
theorem labc_here : fileHere 6919 2048 2 T.labc = true :=
  file_here (c := 4) (by decide) (by decide) (by decide +kernel)
theorem maps_here : fileHere 43196 1024 6 T.maps = true :=
  file_here (c := 43) (by decide) (by decide) (by decide +kernel)
theorem owner_here : fileHere 392348 2048 8 T.owner = true :=
  file_here (c := 192) (by decide) (by decide) (by decide +kernel)

/-- A tree without its last two chunks is refused. -/
theorem cut_here : filled (.node T.labc (.node (.node (.leaf 0) (.leaf 0)) (.leaf 0))) 3 6 = true ∧
    filled (.node T.labc (.leaf 0)) 3 6 = false := by
  constructor <;> decide +kernel

/-- The ten files as one conjunction. -/
theorem each_here :
    fileHere 392348 256 11 T.edge = true ∧ fileHere 392348 1024 9 T.gauge = true ∧
      fileHere 392349 2048 8 T.start = true ∧ fileHere 1043642 64 14 T.out = true ∧
      fileHere 392349 2048 8 T.cstart = true ∧ fileHere 74685 64 11 T.copy = true ∧
      fileHere 6918 64 7 T.label = true ∧ fileHere 6919 2048 2 T.labc = true ∧
      fileHere 43196 1024 6 T.maps = true ∧ fileHere 392348 2048 8 T.owner = true :=
  ⟨edge_here,gauge_here,start_here,out_here,cstart_here,copy_here,label_here,labc_here,maps_here,
    owner_here⟩

/-- **Every chunk of the ten files is stored.** -/
theorem files_here : T.here = true := by
  unfold PacketJoin.Trees.here
  simp only [Bool.and_eq_true]
  exact each_here

/-- The same for the record trees under their own name, put together from the ten files. -/
theorem records_here : Growth1324.Upper.Data.Decode.recordTrees.here = true := files_here

/-- **The field `files` of `PacketJoin.Present`** for the packet. -/
theorem present_files : ∃ S : PacketJoin.Trees, (real Y).files = S.files ∧
    Y.owner = S.owners ∧ S.here = true :=
  ⟨T,real_files,owner_eq,files_here⟩

end RealTables
