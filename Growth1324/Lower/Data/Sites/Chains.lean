module

public import Growth1324.Lower.Finite.Sites.Packing.WordBanks
meta import Growth1324.Shared.TableCommands

/-! # What the eighty sites have in common, and the start of each chain

`keep` holds the shared number `keep` of each place. `chain` holds the words of `z` and `a`: number `d < 5` is `z` at
depth `d`, number 5 is `a`. `up` names the parents of the places below 626 and is not trusted. `z` is zero at some
sites, so its presence is proved by the number of the word only. No test here compares its values with a source. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)

private theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : Matched.force n f = f n := Shard.force_eq n f

noncomputable def pages : Bank := rawBank% "raw/lanes/keep.bin" 1 64 938 0 938
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def chain : Bank := rawBank% "raw/lanes/chain.bin" 1 240 6 0 6
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def ups : ℕ := rawNat% "raw/lanes/ups.bin" 79

/-- The shared number of a place. -/
noncomputable def keep : ℕ → ℕ := pageOf pages
noncomputable def up (p : ℕ) : ℕ := Matched.field ups 8 p
noncomputable def a : ℕ := read chain 5
noncomputable def z : ℕ → ℕ := read chain
abbrev b : ℕ := 11125177934813463

/-- Page `q` starts at place `64*q`. Its entries lie in `[1, 2^55]`. Page 937 ends at place 59999. -/
def pageFits (q w : ℕ) : Bool := Nat.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true) (fun _ ih j ↦
  Matched.force (Matched.field w 64 j) (fun v ↦ Nat.ble 1 v && Nat.ble v (2^55)) && Matched.force (Nat.succ j) ih)
    (bif Nat.beq q 937 then 32 else 64) 0

theorem pages_ok : holdsBy pageFits pages 0 938 = true := by decide +kernel

/-- Nothing past the last lane. Each lane is below `2^54` and must be positive for word 5. -/
def startOk (d w : ℕ) : Bool := Nat.blt w (2^15360) && (narrow 54 w && (bif Nat.beq d 5 then present 54 w else true))

theorem chain_ok : holdsBy startOk chain 0 6 = true := by decide +kernel

private theorem fits_of {w j n i : ℕ} (h : Nat.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true) (fun _ ih j ↦
    Matched.force (Matched.field w 64 j) (fun v ↦ Nat.ble 1 v && Nat.ble v (2^55)) && Matched.force (Nat.succ j) ih)
      n j = true) (lo : j ≤ i) (hi : i < j+n) : 0 < Matched.field w 64 i ∧ Matched.field w 64 i ≤ 2^55 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    change (Matched.force (Matched.field w 64 j) (fun v ↦ Nat.ble 1 v && Nat.ble v (2^55)) &&
      Matched.force (Nat.succ j) _) = true at h
    rw [force_eq,force_eq,Bool.and_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at h
    rcases Nat.eq_or_lt_of_le lo with rfl|lt
    · exact h.1
    exact ih h.2 lt (by omega)

/-- **Every place has its number.** -/
theorem keep_fits {p : ℕ} (hp : p < 60000) : 0 < keep p ∧ keep p ≤ 2^55 := by
  have h := (holdsBy_read pages_ok (Nat.zero_le (p/64)) (by omega)).2
  rw [keep,pageOf,force_eq]
  refine fits_of h (Nat.zero_le _) ?_
  cases e : Nat.beq (p/64) 937 with
  | false =>
    change p%64 < 0+64
    omega
  | true =>
    have e := Nat.beq_eq.mp e
    change p%64 < 0+32
    omega

theorem a_fits : Fits (2^54) a := by
  have h := (holdsBy_read chain_ok (i := 5) (by norm_num) (by norm_num)).2
  rw [startOk,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at h
  exact (((Fits.of_lt h.1).narrow (by norm_num) (by norm_num) h.2.1).fits (by norm_num)).mono (by norm_num)

theorem z_fits {d : ℕ} (hd : d ≤ 4) : Fits (2^56-1) (z d) := by
  have h := (holdsBy_read chain_ok (Nat.zero_le d) (by omega : d < 6)).2
  rw [startOk,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at h
  exact (((Fits.of_lt h.1).narrow (by norm_num) (by norm_num) h.2.1).fits (by norm_num)).mono (by norm_num)

end Domino.Motif.Bind.Rule.Lanes.Data
