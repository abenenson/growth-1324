module

public import Growth1324.Lower.Finite.Labels.Menu
public import Growth1324.Lower.Data.LabelTree.Children

/-! # The prefix of every label

The prefix of a label is the label without the last vertex of its trace. Labels stand in the order of their
codes, by length and then by digits, so the labels with one prefix are neighbors, and their prefixes do not go
back. One number for each place is enough: `kid i` is where the labels with prefix `label i` begin, and they
end before `kid (i+1)`.

`cutOk` tests one prefix from the pointers alone. If the last root is a leaf, the prefix is the first part of the
label. Otherwise it has the same first part, and the children of its last root are the prefix of the children of
the label. That is again a question about the two numbers of an earlier place. `kin_all` makes this test for all
labels, and no forest is read there.

A missing number would read as zero. The numbers begin with one and do not fall, so there is none (`kid_pos`). -/
set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real
open Forest Checker Checker.Direct Checker.Direct.Cuts

private theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : Matched.force n f = f n := Shard.force_eq n f

/-- The first place whose label has a prefix at place `i` or later. -/
noncomputable def kid : ℕ → ℕ := page kids

/-! ## The test, for any such column -/

/-- The label at `i` is the prefix of the label at `a`. -/
def cutOk (first : ℕ → ℕ) (i a : ℕ) : Bool :=
  Matched.force (pointer 0 a) fun p ↦ Matched.force (pointer 1 a) fun k ↦
    bif Nat.beq k 0 then Nat.beq p i else
      Nat.blt 0 i && Nat.beq (pointer 0 i) p && Matched.force (pointer 1 i) fun r ↦
        Nat.ble (first r) k && Nat.blt k (first (r+1))

/-- The same prefix for `m` neighbors. -/
def cutsOk (first : ℕ → ℕ) (i : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | m+1, a => cutOk first i a && Matched.force (a+1) fun b ↦ cutsOk first i m b

def kin (first : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | m+1, i, x => Matched.force (i+1) fun j ↦ Matched.force (first j) fun y ↦
      Nat.ble x y && (cutsOk first i (y-x) x && kin first m j y)

/-- All labels whose prefixes have places from `i` up to and without `i+m`. -/
def kinOk (first : ℕ → ℕ) (m i : ℕ) : Bool := Matched.force (first i) fun x ↦ kin first m i x

/-- The two bounds are ordered and every place in the half-open interval passes `cutOk` for prefix place `i`. -/
def Kin (first : ℕ → ℕ) (i : ℕ) : Prop :=
  first i ≤ first (i+1) ∧ ∀ a, first i ≤ a → a < first (i+1) → cutOk first i a = true

variable {first : ℕ → ℕ}

private theorem cutsOk_sound {i m a : ℕ} (h : cutsOk first i m a = true) :
    ∀ b, a ≤ b → b < a+m → cutOk first i b = true := by
  induction m generalizing a with
  | zero => intro b l r; omega
  | succ m ih =>
    rw [cutsOk,force_eq,Bool.and_eq_true] at h
    intro b l r
    rcases l.eq_or_lt with rfl|lt
    · exact h.1
    exact ih h.2 b lt (by omega)

private theorem kin_sound {m i : ℕ} (h : kin first m i (first i) = true) : Places (Kin first) i (i+m) := by
  induction m generalizing i with
  | zero => intro j l r; omega
  | succ m ih =>
    simp only [kin,force_eq,Bool.and_eq_true,Nat.ble_eq] at h
    intro j l r
    rcases l.eq_or_lt with rfl|lt
    · exact ⟨h.1,fun a x y ↦ cutsOk_sound h.2.1 a x (by omega)⟩
    exact ih h.2.2 j lt (by omega)

theorem kinOk_sound {m i : ℕ} (h : kinOk first m i = true) : Places (Kin first) i (i+m) := by
  rw [kinOk,force_eq] at h
  exact kin_sound h

/-! ## The walk over the real column, 4096 prefixes at a time -/

theorem kin0 : kinOk kid 4096 0 = true := by decide +kernel
theorem kin1 : kinOk kid 4096 4096 = true := by decide +kernel
theorem kin2 : kinOk kid 4096 8192 = true := by decide +kernel
theorem kin3 : kinOk kid 4096 12288 = true := by decide +kernel
theorem kin4 : kinOk kid 4096 16384 = true := by decide +kernel
theorem kin5 : kinOk kid 4096 20480 = true := by decide +kernel
theorem kin6 : kinOk kid 4096 24576 = true := by decide +kernel
theorem kin7 : kinOk kid 4096 28672 = true := by decide +kernel
theorem kin8 : kinOk kid 4096 32768 = true := by decide +kernel
theorem kin9 : kinOk kid 4096 36864 = true := by decide +kernel
theorem kin10 : kinOk kid 4096 40960 = true := by decide +kernel
theorem kin11 : kinOk kid 4096 45056 = true := by decide +kernel
theorem kin12 : kinOk kid 4096 49152 = true := by decide +kernel
theorem kin13 : kinOk kid 4096 53248 = true := by decide +kernel
theorem kin14 : kinOk kid 2656 57344 = true := by decide +kernel

/-- **Every place `a` with `kid i ≤ a < kid (i+1)` passes the prefix test for `label i`.** -/
theorem kin_all : Places (Kin kid) 0 60000 :=
  (kinOk_sound kin0).trans <| (kinOk_sound kin1).trans <| (kinOk_sound kin2).trans <|
  (kinOk_sound kin3).trans <| (kinOk_sound kin4).trans <| (kinOk_sound kin5).trans <|
  (kinOk_sound kin6).trans <| (kinOk_sound kin7).trans <| (kinOk_sound kin8).trans <|
  (kinOk_sound kin9).trans <| (kinOk_sound kin10).trans <| (kinOk_sound kin11).trans <|
  (kinOk_sound kin12).trans <| (kinOk_sound kin13).trans <| kinOk_sound kin14

/-! ## The two ends and the presence of every number -/

theorem kid_first : kid 0 = 1 := by decide +kernel

/-- No label is left out at the end. -/
theorem kid_last : kid 60000 = 60000 := by decide +kernel

theorem kids_length : kids.length = 118 := by decide +kernel

/-- **The word of each number is stored.** -/
theorem kids_present {i : ℕ} (hi : i ≤ 60000) :
    ∃ x, kids[i/512]? = some x ∧ kid i = Matched.field x 16 (i%512) := by
  have lt : i/512 < kids.length := by rw [kids_length]; omega
  have e := List.getElem?_eq_getElem lt
  refine ⟨_,e,?_⟩
  rw [kid,page,force_eq,List.getD_eq_getElem?_getD,e,Option.getD_some]

theorem kid_le {i j : ℕ} (ij : i ≤ j) (hj : j ≤ 60000) : kid i ≤ kid j := by
  induction j with
  | zero => rw [Nat.le_zero.mp ij]
  | succ j ih =>
    rcases ij.eq_or_lt with rfl|lt
    · exact le_rfl
    exact (ih (Nat.lt_succ_iff.mp lt) (by omega)).trans (kin_all j (Nat.zero_le _) hj).1

/-- **No number is a zero**, so a missing one would be refused. -/
theorem kid_pos {i : ℕ} (hi : i ≤ 60000) : 0 < kid i := by
  have h := kid_le (Nat.zero_le i) hi
  rwa [kid_first] at h

theorem kid_top {i : ℕ} (hi : i ≤ 60000) : kid i ≤ 60000 := by
  have h := kid_le hi le_rfl
  rwa [kid_last] at h

end Domino.Motif.Bind.Rule.Real
