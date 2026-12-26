import Growth1324.Upper.Check.Payments.Sites.StoredBanks

/-! Windows from blocks of 512 sites. One theorem for each block keeps the kernel's cache small.

33 blocks cover all sites: eight for each of the first four windows, one for the last. The block
past the end of the table is never asked for, and window 4 has only block 32. -/

namespace PaySites
open PacketJoin
open P9Leaf (force)
open Decode (force_eq)

noncomputable section

/-- The blocks of window `j` that hold a site. -/
def Blocks (p : ℕ → Bool) (j : ℕ) : Prop :=
  ∀ m, 8*j ≤ m → m < 8*j+8 → 512*m < 16796 → p m = true

/-- Test walks at indices `512*m` to `512*m+511`, skipping indices at least 16796. -/
def walkBlock (B : Raw) (m : ℕ) : Bool :=
  force (Nat.mul 512 m) fun a => sweep (upto 16796 (siteOK B)) 9 a

/-- The basis test on the same sites. -/
def baseBlock (m : ℕ) : Bool := baseSweep labelRow whole 9 m

theorem within {n : ℕ} {p : ℕ → Bool} {i : ℕ} (lt : i < n) (h : upto n p i = true) :
    p i = true := by
  unfold upto at h
  have no : Nat.ble n i = false :=
    Bool.eq_false_iff.mpr fun c => absurd (Nat.le_of_ble_eq_true c) (Nat.not_le.mpr lt)
  rwa [no] at h

variable {B : Raw} {X Y : PacketJoin.Tables}

/-- `Checks.walks` at window `j`. -/
theorem walks_blocks (L : Loaded B X) {j : ℕ} (live : 4096*j < 16796)
    (ok : Blocks (walkBlock B) j) :
    Sharded.window (PayTab.walkOK (input X) (cache X)) j = true := by
  refine (Sharded.window_iff (n := 16796) _).mpr ⟨live,fun i hi => walk_ok L i ?_⟩
  have lt := i.isLt
  have b := ok (i.val/512) (by omega) (by omega) (by omega)
  unfold walkBlock at b
  rw [force_eq] at b
  have lo : Nat.mul 512 (i.val/512) ≤ i.val := by
    change 512*(i.val/512) ≤ i.val
    omega
  have hi : i.val < Nat.mul 512 (i.val/512) + 2^9 := by
    change i.val < 512*(i.val/512) + 2^9
    omega
  exact within lt (sweep_sound b lo hi)

/-- `Checks.base` at window `j`. -/
theorem base_blocks (lab : Y.files.label.get 208 0 = labelRow) {j : ℕ} (live : 4096*j < 16796)
    (ok : Blocks baseBlock j) : PayShard.foundation (input (real Y)) j = true := by
  refine (Sharded.window_iff (n := 16796) _).mpr ⟨live,fun i hi => base_site lab i ?_⟩
  have lt := i.isLt
  have b := ok (i.val/512) (by omega) (by omega) (by omega)
  exact sweep_row b lt (by omega) (by omega)

end

end PaySites
