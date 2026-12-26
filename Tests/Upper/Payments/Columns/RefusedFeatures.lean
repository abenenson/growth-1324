import Growth1324.Upper.Check.Payments.Columns.Features.AllColumns

/-! Changed inputs that the checks of `PayBlocks` refuse, at both strides.
The statements are about `part` and `joinOK` themselves: `quick_eq` carries a
refusal over. The theorems that say `true` show that the joining check alone does not see a changed
field, and that a short last block fails only at the join. -/
namespace FeatureColumns
open PayPack PayBlocks

/-- Feature column 1 of the packet. -/
noncomputable def one (i : ℕ) : ℤ := TableCodec.phi _root_.Tables.phi i 1

/-- Change bit `k` of a word. -/
def flip (w : ℤ) (k : ℕ) : ℤ := Int.ofNat (Nat.xor w.toNat (Nat.pow 2 k))

/-- Exchange the fields of blocks 1 and 2. -/
def swap (s : ℕ) (w : ℤ) : ℤ :=
  let d := Nat.xor (cut s w 1024 1024).toNat (cut s w 2048 1024).toNat
  Int.ofNat (Nat.xor (Nat.xor w.toNat (Nat.shiftLeft d (s*1024))) (Nat.shiftLeft d (s*2048)))

theorem exactly {s a m b : ℕ} {w : ℤ} {r : Bool} (lo : 44 ≤ s) (hi : s ≤ 1144) (short : m ≤ 1024)
    (here : a+m ≤ 16796) (h : quick _root_.Tables.phi s 10 w a m 1 b = r) :
    part s offset one w a m (b : ℤ) = r :=
  (quick_eq shape lo hi (short.trans (by norm_num)) short here (by norm_num)).symm.trans h

theorem short_sum : size ((plan 1).dropLast ++ [(411,((400293870849 : ℕ) : ℤ))]) = 16795 := by
  decide +kernel

/-! ### Column 1 at stride 152 -/

theorem thin_bit_first : part 152 offset one (flip (PayOrig.columns.phiThin 1).1 (152*5+7)) 0
    1024 (537648722936 : ℕ) = false := exactly (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
theorem thin_bit_middle : part 152 offset one (flip (PayOrig.columns.phiThin 1).1 (152*8197+7))
    8192 1024 (536827514098 : ℕ) = false := exactly (by decide) (by decide) (by decide) (by
    decide) (by decide +kernel)
theorem thin_bit_last : part 152 offset one (flip (PayOrig.columns.phiThin 1).1 (152*16389+7))
    16384 412 (400293870849 : ℕ) = false := exactly (by decide) (by decide) (by decide) (by
    decide) (by decide +kernel)
theorem thin_bit_join : joinOK 152 16796 offset (flip (PayOrig.columns.phiThin 1).1
    (152*5+7),(PayOrig.columns.phiThin 1).2) (plan 1) = true := by decide +kernel
theorem thin_swap_word_1 : part 152 offset one (swap 152 (PayOrig.columns.phiThin 1).1) 1024
    1024 (549515140469 : ℕ) = false := exactly (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
theorem thin_swap_word_2 : part 152 offset one (swap 152 (PayOrig.columns.phiThin 1).1) 2048
    1024 (537530235352 : ℕ) = false := exactly (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
theorem thin_swap_word_join : joinOK 152 16796 offset (swap 152 (PayOrig.columns.phiThin
    1).1,(PayOrig.columns.phiThin 1).2) (plan 1) = true := by decide +kernel
theorem thin_swap_list_1 : part 152 offset one ((PayOrig.columns.phiThin 1).1) 1024 1024
    (537530235352 : ℕ) = false := exactly (by decide) (by decide) (by decide) (by decide) (by
    decide +kernel)
theorem thin_swap_list_2 : part 152 offset one ((PayOrig.columns.phiThin 1).1) 2048 1024
    (549515140469 : ℕ) = false := exactly (by decide) (by decide) (by decide) (by decide) (by
    decide +kernel)
theorem thin_left_out_join : joinOK 152 16796 offset (PayOrig.columns.phiThin 1) ((plan
    1).eraseIdx 8) = false := by decide +kernel
theorem thin_left_out_next : part 152 offset one ((PayOrig.columns.phiThin 1).1) 8192 1024
    (537168767779 : ℕ) = false := exactly (by decide) (by decide) (by decide) (by decide) (by
    decide +kernel)
theorem thin_short_part : part 152 offset one ((PayOrig.columns.phiThin 1).1) 16384 411
    (400293870849 : ℕ) = true := exactly (by decide) (by decide) (by decide) (by decide) (by
    decide +kernel)
theorem thin_short_join : joinOK 152 16796 offset (PayOrig.columns.phiThin 1) ((plan 1).dropLast
    ++ [(411,((400293870849 : ℕ) : ℤ))]) = false := by decide +kernel
theorem thin_size_low : joinOK 152 16796 offset ((PayOrig.columns.phiThin
    1).1,(PayOrig.columns.phiThin 1).2-1) (plan 1) = false := by decide +kernel
theorem thin_size_high : joinOK 152 16796 offset ((PayOrig.columns.phiThin
    1).1,(PayOrig.columns.phiThin 1).2+1) (plan 1) = false := by decide +kernel
theorem thin_block_low : part 152 offset one ((PayOrig.columns.phiThin 1).1) 4096 1024
    (556410450712 : ℕ) = false := exactly (by decide) (by decide) (by decide) (by decide) (by
    decide +kernel)
theorem thin_block_high : part 152 offset one ((PayOrig.columns.phiThin 1).1) 4096 1024
    (556410450714 : ℕ) = false := exactly (by decide) (by decide) (by decide) (by decide) (by
    decide +kernel)
theorem thin_other_word : part 152 offset one ((PayOrig.columns.phiThin 2).1) 0 1024
    (537648722936 : ℕ) = false := exactly (by decide) (by decide) (by decide) (by decide) (by
    decide +kernel)

/-! ### Column 1 at stride 480 -/

theorem wide_bit_first : part 480 offset one (flip (PayOrig.columns.phiWide 1).1 (480*5+7)) 0
    1024 (537648722936 : ℕ) = false := exactly (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
theorem wide_bit_middle : part 480 offset one (flip (PayOrig.columns.phiWide 1).1 (480*8197+7))
    8192 1024 (536827514098 : ℕ) = false := exactly (by decide) (by decide) (by decide) (by
    decide) (by decide +kernel)
theorem wide_bit_last : part 480 offset one (flip (PayOrig.columns.phiWide 1).1 (480*16389+7))
    16384 412 (400293870849 : ℕ) = false := exactly (by decide) (by decide) (by decide) (by
    decide) (by decide +kernel)
theorem wide_bit_join : joinOK 480 16796 offset (flip (PayOrig.columns.phiWide 1).1
    (480*5+7),(PayOrig.columns.phiWide 1).2) (plan 1) = true := by decide +kernel
theorem wide_swap_word_1 : part 480 offset one (swap 480 (PayOrig.columns.phiWide 1).1) 1024
    1024 (549515140469 : ℕ) = false := exactly (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
theorem wide_swap_word_2 : part 480 offset one (swap 480 (PayOrig.columns.phiWide 1).1) 2048
    1024 (537530235352 : ℕ) = false := exactly (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
theorem wide_swap_word_join : joinOK 480 16796 offset (swap 480 (PayOrig.columns.phiWide
    1).1,(PayOrig.columns.phiWide 1).2) (plan 1) = true := by decide +kernel
theorem wide_swap_list_1 : part 480 offset one ((PayOrig.columns.phiWide 1).1) 1024 1024
    (537530235352 : ℕ) = false := exactly (by decide) (by decide) (by decide) (by decide) (by
    decide +kernel)
theorem wide_swap_list_2 : part 480 offset one ((PayOrig.columns.phiWide 1).1) 2048 1024
    (549515140469 : ℕ) = false := exactly (by decide) (by decide) (by decide) (by decide) (by
    decide +kernel)
theorem wide_left_out_join : joinOK 480 16796 offset (PayOrig.columns.phiWide 1) ((plan
    1).eraseIdx 8) = false := by decide +kernel
theorem wide_left_out_next : part 480 offset one ((PayOrig.columns.phiWide 1).1) 8192 1024
    (537168767779 : ℕ) = false := exactly (by decide) (by decide) (by decide) (by decide) (by
    decide +kernel)
theorem wide_short_part : part 480 offset one ((PayOrig.columns.phiWide 1).1) 16384 411
    (400293870849 : ℕ) = true := exactly (by decide) (by decide) (by decide) (by decide) (by
    decide +kernel)
theorem wide_short_join : joinOK 480 16796 offset (PayOrig.columns.phiWide 1) ((plan 1).dropLast
    ++ [(411,((400293870849 : ℕ) : ℤ))]) = false := by decide +kernel
theorem wide_size_low : joinOK 480 16796 offset ((PayOrig.columns.phiWide
    1).1,(PayOrig.columns.phiWide 1).2-1) (plan 1) = false := by decide +kernel
theorem wide_size_high : joinOK 480 16796 offset ((PayOrig.columns.phiWide
    1).1,(PayOrig.columns.phiWide 1).2+1) (plan 1) = false := by decide +kernel
theorem wide_block_low : part 480 offset one ((PayOrig.columns.phiWide 1).1) 4096 1024
    (556410450712 : ℕ) = false := exactly (by decide) (by decide) (by decide) (by decide) (by
    decide +kernel)
theorem wide_block_high : part 480 offset one ((PayOrig.columns.phiWide 1).1) 4096 1024
    (556410450714 : ℕ) = false := exactly (by decide) (by decide) (by decide) (by decide) (by
    decide +kernel)
theorem wide_other_word : part 480 offset one ((PayOrig.columns.phiWide 2).1) 0 1024
    (537648722936 : ℕ) = false := exactly (by decide) (by decide) (by decide) (by decide) (by
    decide +kernel)

/-! ### Every column at both strides -/

/-- One changed bit in the field of the last state, the word of the next column, and a size that
is one too large. -/
noncomputable def refused (s : ℕ) (w : ℕ → ℤ) (j : ℕ) : Bool :=
  !quick _root_.Tables.phi s 10 (flip (w j) (s*16795+7)) 16384 412 j (sizeAt 16 j) &&
    (!quick _root_.Tables.phi s 10 (w ((j+1)%26)) 0 1024 j (sizeAt 0 j) &&
      !quick _root_.Tables.phi s 10 (w j) 16384 412 j (sizeAt 16 j+1))

theorem refused_thin : ∀ j : Fin 26, refused 152 thinWord j.val = true := by decide +kernel
theorem refused_wide : ∀ j : Fin 26, refused 480 wideWord j.val = true := by decide +kernel

theorem refused_parts {s : ℕ} {w : ℕ → ℤ} (lo : 44 ≤ s) (hi : s ≤ 1144) {j : Fin 26}
    (h : refused s w j.val = true) :
    let f := fun i => TableCodec.phi _root_.Tables.phi i j.val
    part s offset f (flip (w j.val) (s*16795+7)) 16384 412 (sizeAt 16 j.val : ℤ) = false ∧
      part s offset f (w ((j.val+1)%26)) 0 1024 (sizeAt 0 j.val : ℤ) = false ∧
      part s offset f (w j.val) 16384 412 ((sizeAt 16 j.val+1 : ℕ) : ℤ) = false := by
  unfold refused at h
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true',Bool.not_eq_true',
    quick_eq shape lo hi (by norm_num) (by norm_num) (by norm_num) j.isLt,
    quick_eq shape lo hi (by norm_num) (by norm_num) (by norm_num) j.isLt,
    quick_eq shape lo hi (by norm_num) (by norm_num) (by norm_num) j.isLt] at h
  exact h

end FeatureColumns
