import Growth1324.Upper.Check.Rows.Copies.Shared.PacketTest
import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Check.Rows.Dense.SecondHalf
import Growth1324.Upper.Check.Production.Premises.Lookups

/-! One copy window. If a run of `sure` over the blocks of a window succeeds on records `F`, every
packet that agrees with `F` on the chunks read passes that window of the bank. The agreement
`Shares` is a premise. -/
namespace SharedRead
open Assembly Packed P9Leaf PacketJoin Graph.Binding Graph.Binding.KeyPack Word22

variable {X : PacketJoin.Tables}

/-! ### The constants -/

theorem bias_fact : ((join 320 (fun _ => Nat.pow 2 319) 79 : ℕ) : ℤ) = BlockZ.bias 319 79 := by
  decide +kernel
theorem mask_fact : BlockZ.mask 319 79 (BlockZ.middle 20) (fun _ => 319) = Nat.pow 2 12799 := by
  decide +kernel
theorem target_fact : BlockZ.target 319 79 (BlockZ.middle 20) = Nat.pow 2 12799 := by
  decide +kernel
theorem scale_fact : ((Nat.pow 2 12561 : ℕ) : ℤ) =
    base ((319+1)*(2*20-1))*(2*(base 40*base 40)) := by decide +kernel

theorem field_shift (w n a : ℕ) :
    field 64 (Nat.shiftRight w (64*n)) a = field 64 w (n+a) := by
  rw [field_eq, field_eq]
  change (w >>> (64*n)) / 2^(64*a) % 2^64 = _
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add, ← Nat.mul_add]

theorem cut_bits : 9728 = 64*152 := by decide

/-- A record of the copy block, read from the cut word. -/
theorem cut_record (h : X.files.maps = mapsFile) {a : ℕ} (ha : a < 110) :
    (raw (Nat.shiftRight (mapsFile.chunk 41) 9728) a : ℤ) - mid =
      Decode.mapZ X.files (42136+a) := by
  rw [mapZ_chunk h (q := 41) (i := 152+a) (by omega) (by omega) (by omega)]
  have e : field 64 (Nat.shiftRight (mapsFile.chunk 41) 9728) a =
      field 64 (mapsFile.chunk 41) (152+a) := by
    rw [cut_bits]
    exact field_shift _ 152 a
  unfold raw
  rw [e]

theorem lane_eq (h : X.files.maps = mapsFile) {i j : ℕ} (hi : i < 20) (hj : j < 10) :
    (laneM (Nat.shiftRight (mapsFile.chunk 41) 9728) i j : ℤ) - mid = copyRow X i j := by
  unfold laneM copyRow
  by_cases a : i < 10
  · rw [show Nat.blt i 10 = true from Nat.blt_eq.mpr a, Bool.cond_true, ite_eq_left a]
    exact (cut_record h (a := 10*i+j) (by omega)).trans
      (congrArg (Decode.mapZ X.files) (by omega))
  · rw [show Nat.blt i 10 = false from Bool.eq_false_iff.mpr fun z => a (Nat.blt_eq.mp z),
      Bool.cond_false, ite_eq_right a]
    by_cases b : i-10 = j
    · rw [show Nat.beq (Nat.sub i 10) j = true from Nat.beq_eq.mpr b, Bool.cond_true, ite_eq_left b]
      exact (cut_record h (a := 100+j) (by omega)).trans
        (congrArg (Decode.mapZ X.files) (by omega))
    · rw [show Nat.beq (Nat.sub i 10) j = false from
        Bool.eq_false_iff.mpr fun z => b (Nat.beq_eq.mp z), Bool.cond_false, ite_eq_right b, sub_self]

theorem column_eq (h : X.files.maps = mapsFile) (j : Fin 10) :
    Int.subNatNat (columnM (Nat.shiftRight (mapsFile.chunk 41) 9728) j.val)
      (join 320 (fun _ => mid) 40) = (copyLayout X).C j := by
  unfold columnM
  rw [signed_join]
  refine pack_eq fun i hi => ?_
  unfold mirror fold
  by_cases l : i < 20
  · rw [show Nat.blt i 20 = true from Nat.blt_eq.mpr l, Bool.cond_true, ite_eq_left l]
    exact lane_eq h l j.isLt
  · rw [show Nat.blt i 20 = false from Bool.eq_false_iff.mpr fun z => l (Nat.blt_eq.mp z),
      Bool.cond_false, ite_eq_right l]
    exact lane_eq h (i := 2*20-1-i) (by omega) j.isLt

/-- The constants of a run are those of the packet. -/
theorem fixed (h : X.files.maps = mapsFile) :
    Fixed X columnsW offset lifted (Nat.pow 2 12799) (Nat.pow 2 12561) vectorW where
  bias := bias_fact
  mask := mask_fact
  target := target_fact
  scale := scale_fact
  column := fun j => by
    unfold columnsW
    rw [nth_map j.isLt]
    exact column_eq h j
  vector := fun j => by
    change Decode.two 64 (field 64 vectorW j.val) = Decode.two 64 (Decode.embed X.files 32112 j.val)
    unfold vectorW
    rw [Decode.field_join (fun i _ => Decode.embed_lt _ _) j.isLt]
    exact congrArg (fun f => Decode.two 64 (f j.val))
      (embed_same (show onlyMaps.maps = X.files.maps from h.symm) 32112)

/-! ### Which slots are asked for -/

/-- Bit arithmetic of the tag, without the rest of a header. -/
theorem tag_bytes {b : ℕ} (u : Decode.useE (Decode.edge X.files b) < 256)
    (v : Decode.uscE (Decode.edge X.files b) < 256) :
    tagBits ((joint X).row b) 0 % 2^8 = Decode.useE (Decode.edge X.files b) ∧
      (tagBits ((joint X).row b) 0 >>> 8) % 2^8 = Decode.uscE (Decode.edge X.files b) ∧
      (tagBits ((joint X).row b) 0).testBit 16 = Decode.tierE (Decode.edge X.files b) := by
  have s := tag_split X b
  dsimp only at s
  rw [tag_bits, s, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  generalize P9Leaf.field 32 (X.owner.get 4 b) 0 = o
  generalize Decode.useE (Decode.edge X.files b) = a at u ⊢
  generalize Decode.uscE (Decode.edge X.files b) = c at v ⊢
  cases Decode.tierE (Decode.edge X.files b) with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact ⟨by omega, by omega, decide_eq_false (by omega)⟩
  | true =>
    simp only [ite_true]
    exact ⟨by omega, by omega, decide_eq_true (by omega)⟩

/-- **A slot is asked for exactly if its copy bit is set.** -/
theorem requested_iff {i : Fin 392348} (u : Decode.useE (Decode.edge X.files i.val) < 256)
    (v : Decode.uscE (Decode.edge X.files i.val) < 256) (s : Fin 8) :
    CopyZ.requested (bank X).plan i s ↔
      used (Decode.copyE (Decode.edge X.files i.val)) s.val = true := by
  obtain ⟨a, c, t⟩ := tag_bytes (X := X) u v
  have ua : (bank X).plan.use i.val = Decode.useE (Decode.edge X.files i.val) := a
  have uc : (bank X).plan.usc i.val = Decode.uscE (Decode.edge X.files i.val) := c
  have ut : (bank X).plan.coarse i.val = Decode.tierE (Decode.edge X.files i.val) := t
  unfold CopyZ.requested Mask.Used Decode.copyE
  rw [ua, uc, ut, RowLeaf.used_eq]
  cases Decode.tierE (Decode.edge X.files i.val) with
  | true =>
    refine iff_of_false (fun h => Bool.false_ne_true h.2.1.symm) ?_
    rw [Bool.cond_true, Nat.zero_testBit]
    exact Bool.false_ne_true
  | false =>
    rw [Bool.cond_false]
    change _ ↔ (Decode.useE _ &&& Decode.uscE _).testBit s.val = true
    rw [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨fun h => ⟨h.1.2.2.2,h.2.2.2⟩,fun h => ⟨⟨i.isLt,s.isLt,u,h.1⟩,rfl,v,h.2⟩⟩

/-- **A window with no copy asked for passes,** whatever its copy records are. -/
theorem empty_window {j : ℕ} (hj : j < 96)
    (none : ∀ i : Fin 392348, i.val/4096 = j → Decode.useE (Decode.edge X.files i.val) < 256 ∧
      Decode.uscE (Decode.edge X.files i.val) < 256 ∧
      Decode.copyE (Decode.edge X.files i.val) = 0) :
    Sharded.window (bank X).destination j = true := by
  refine (Sharded.window_iff _).mpr ⟨by unfold Mask.start; omega, fun i hi => ?_⟩
  obtain ⟨u, v, z⟩ := none i hi
  refine PayCheck.all_sites.mpr fun s => ite_eq_right fun r => ?_
  have k := (requested_iff u v s).mp r
  rw [z, RowLeaf.used_eq, Nat.zero_testBit] at k
  exact Bool.false_ne_true k

/-! ### One block, one window -/

variable {F : Decode.Files} {ks : ℕ → List ℕ}

theorem block_ok (h : X.files.maps = mapsFile) (g : Decode.Shares X.files F ks)
    {i : Fin 392348} (a : sure F ks columnsW offset lifted (Nat.pow 2 12799) (Nat.pow 2 12561)
      vectorW i.val = true) : (bank X).destination i = true := by
  unfold sure at a
  rw [P9Leaf.force_eq, P9Leaf.force_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Nat.blt_eq, Nat.blt_eq] at a
  obtain ⟨p, ⟨u, v⟩, a⟩ := a
  have e : Decode.edge X.files i.val = Decode.edge F i.val := Decode.edge_same g p
  refine PayCheck.all_sites.mpr fun s => ?_
  split
  next r =>
    have k := (requested_iff (by rw [e]; exact u) (by rw [e]; exact v) s).mp r
    cases z : Nat.beq (Decode.copyE (Decode.edge F i.val)) 0 with
    | true =>
      rw [e, Nat.beq_eq.mp z, RowLeaf.used_eq, Nat.zero_testBit] at k
      exact absurd k Bool.false_ne_true
    | false =>
      rw [z, Bool.cond_false, P9Leaf.each_iff] at a
      have t := a s.val s.isLt
      rw [← e, k, Bool.cond_true, Bool.and_eq_true, Bool.and_eq_true] at t
      obtain ⟨⟨out, cop⟩, t⟩ := t
      rw [← Decode.out_same g out, ← Decode.copy_same g cop, light_eq (fixed h)] at t
      have some' : (bank X).copy.dest i.val s.val =
          some (Decode.vec (Decode.copyW X.files i.val s.val)) := ite_eq_left k
      rw [some']
      exact t
  next => rfl

/-- **One copy window.** The run covers all blocks of the window that exist. -/
theorem window_ok (h : X.files.maps = mapsFile) (g : Decode.Shares X.files F ks) {j : ℕ}
    (hj : j < 96) (r : Good F ks (4096*j) (min 4096 (392348-4096*j))) :
    Sharded.window (bank X).destination j = true := by
  refine (Sharded.window_iff _).mpr ⟨by unfold Mask.start; omega, fun i hi => ?_⟩
  have l := i.isLt
  have t := r (i.val-4096*j) (by omega)
  rw [show 4096*j+(i.val-4096*j) = i.val by omega] at t
  exact block_ok h g t

end SharedRead
