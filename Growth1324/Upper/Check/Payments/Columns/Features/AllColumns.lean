import Growth1324.Upper.Data.Facts.Payments.FeatureBlocks.Part000
import Growth1324.Upper.Data.Facts.Payments.FeatureBlocks.Part001

/-! All 52 feature columns over the 16,796 sites, 26 at stride 152 and 26 at stride 480.

Each of the 17 block theorems checks one block of all 52 columns. They are in `Growth1324.Upper.Check.Payments.Columns.Features.FirstBlock`
and in the folder `Growth1324.Upper.Data.Facts.Payments.FeatureBlocks`. The joining check is separate. -/
namespace FeatureColumns
open PayPack PayBlocks

theorem join_thin : ∀ j : Fin 26,
    joinOK 152 16796 offset (PayOrig.columns.phiThin j) (plan j.val) = true := by decide +kernel
theorem join_wide : ∀ j : Fin 26,
    joinOK 480 16796 offset (PayOrig.columns.phiWide j) (plan j.val) = true := by decide +kernel

/-- Feature `j` of the packet as a function of the state. -/
noncomputable def feature (j i : ℕ) : ℤ := TableCodec.phi _root_.Tables.phi i j

/-- The original block check of `PayBlocks` for one block of both words of column `j`. -/
theorem both {a m k : ℕ} (short : m ≤ 1024) (here : a+m ≤ 16796) (ok : block a m k = true)
    (j : Fin 26) :
    part 152 offset (feature j.val) (PayOrig.columns.phiThin j).1 a m (sizeAt k j.val : ℤ) = true ∧
      part 480 offset (feature j.val) (PayOrig.columns.phiWide j).1 a m (sizeAt k j.val : ℤ) =
        true :=
  row_parts shape (short.trans (by norm_num)) short here ok j

/-- One block before the others. The next block starts at a numeral, so the kernel adds closed
numbers only. -/
theorem link {s a m a' : ℕ} {β b w : ℤ} {f : Packed.Vec} {l : Plan}
    (h : part s β f w a m b = true) (e : a+m = a') (t : Parts s β f w a' l) :
    Parts s β f w a ((m,b)::l) := by
  subst e
  exact ⟨h,t⟩

/-- **All 17 blocks of column `j`, at both strides.** -/
theorem parts (j : Fin 26) :
    Parts 152 offset (feature j.val) (PayOrig.columns.phiThin j).1 0 (plan j.val) ∧
      Parts 480 offset (feature j.val) (PayOrig.columns.phiWide j).1 0 (plan j.val) := by
  have b00 := both (by norm_num) (by norm_num) block00 j
  have b01 := both (by norm_num) (by norm_num) block01 j
  have b02 := both (by norm_num) (by norm_num) block02 j
  have b03 := both (by norm_num) (by norm_num) block03 j
  have b04 := both (by norm_num) (by norm_num) block04 j
  have b05 := both (by norm_num) (by norm_num) block05 j
  have b06 := both (by norm_num) (by norm_num) block06 j
  have b07 := both (by norm_num) (by norm_num) block07 j
  have b08 := both (by norm_num) (by norm_num) block08 j
  have b09 := both (by norm_num) (by norm_num) block09 j
  have b10 := both (by norm_num) (by norm_num) block10 j
  have b11 := both (by norm_num) (by norm_num) block11 j
  have b12 := both (by norm_num) (by norm_num) block12 j
  have b13 := both (by norm_num) (by norm_num) block13 j
  have b14 := both (by norm_num) (by norm_num) block14 j
  have b15 := both (by norm_num) (by norm_num) block15 j
  have b16 := both (by norm_num) (by norm_num) block16 j
  constructor
  · exact link b00.1 rfl <| link b01.1 rfl <| link b02.1 rfl <| link b03.1 rfl <|
      link b04.1 rfl <| link b05.1 rfl <| link b06.1 rfl <| link b07.1 rfl <|
      link b08.1 rfl <| link b09.1 rfl <| link b10.1 rfl <| link b11.1 rfl <|
      link b12.1 rfl <| link b13.1 rfl <| link b14.1 rfl <| link b15.1 rfl <|
      link (a' := 16796) b16.1 rfl trivial
  · exact link b00.2 rfl <| link b01.2 rfl <| link b02.2 rfl <| link b03.2 rfl <|
      link b04.2 rfl <| link b05.2 rfl <| link b06.2 rfl <| link b07.2 rfl <|
      link b08.2 rfl <| link b09.2 rfl <| link b10.2 rfl <| link b11.2 rfl <|
      link b12.2 rfl <| link b13.2 rfl <| link b14.2 rfl <| link b15.2 rfl <|
      link (a' := 16796) b16.2 rfl trivial

/-- The blocks of a column cover all 16,796 sites. -/
theorem plan_size (j : Fin 26) : size (plan j.val) = 16796 := by
  have ok := join_thin j
  rw [joinOK,Bool.and_eq_true] at ok
  exact (of_decide_eq_true ok.1).1

/-- **The 52 column checks of `PayShare.group`,** for any feature function that agrees with the
packet's table at the 16,796 sites. -/
theorem columns {a : Fin 16796 → FreeRound.Vec}
    (ha : ∀ (i : Fin 16796) (j : Fin 26), a i j = feature j.val i.val) (j : Fin 26) :
    PayShift.column 152 offset a PayOrig.columns.phiThin j = true ∧
      PayShift.column 480 offset a PayOrig.columns.phiWide j = true := by
  have same : ∀ i, 0 ≤ i → i < 0+size (plan j.val) → feature j.val i = extend a i j := by
    intro i _ hi
    have lt : i < 16796 := by
      rw [Nat.zero_add,plan_size j] at hi
      exact hi
    rw [extend,dite_eq_left lt,ha]
  exact ⟨column_of_blocks 152 offset a _ j (plan j.val)
      (GapRow.parts_congr (plan j.val) 0 same (parts j).1) (join_thin j),
    column_of_blocks 480 offset a _ j (plan j.val)
      (GapRow.parts_congr (plan j.val) 0 same (parts j).2) (join_wide j)⟩

/-- The recorded sizes are the largest absolute features, exactly. -/
theorem sizes_eq (j : Fin 26) :
    (PayOrig.columns.phiThin j).2 = peak 16796 (feature j.val) ∧
      (PayOrig.columns.phiWide j).2 = peak 16796 (feature j.val) := by
  have cell : ∀ {s : ℕ} {c : Cell}, Parts s offset (feature j.val) c.1 0 (plan j.val) →
      joinOK s 16796 offset c (plan j.val) = true → c.2 = peak 16796 (feature j.val) := by
    intro s c h ok
    rw [joinOK,Bool.and_eq_true] at ok
    have e := congrArg Prod.snd (cell_of_blocks h ok.1)
    rw [PayShift.balanced,build_spec] at e
    simp only [Nat.zero_add] at e
    exact e
  exact ⟨cell (parts j).1 (join_thin j),cell (parts j).2 (join_wide j)⟩

end FeatureColumns
