module

public import Growth1324.Lower.Finite.Labels.WalkFacts

/-! # Controls on the real list

Each control makes one change to the real pointers, keys or rows, sometimes to whole blocks, and shows that a test or a law for the
real list refuses it. `Tests.Lower.Labels.PointerReads` has the same kinds of damage for nine synthetic labels.

The walk does not refuse every wrong pointer. A pointer that goes back to another label can leave the keys in
order, and then the list is another valid list. No test in this file shows that the labels are the
intended ones. -/
set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Damage
open Forest Checker Checker.Direct Checker.Direct.Cuts

private theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : Matched.force n f = f n := Shard.force_eq n f

/-- One value replaced. -/
def put (f : ℕ → ℕ) (at' new i : ℕ) : ℕ := bif Nat.beq i at' then new else f i

/-- Two values exchanged. -/
def swap (f : ℕ → ℕ) (a b i : ℕ) : ℕ := bif Nat.beq i a then f b else bif Nat.beq i b then f a else f i

/-- The 4096 values before `b` exchanged with the 4096 from `b` on. -/
def cross (f : ℕ → ℕ) (b i : ℕ) : ℕ :=
  bif Nat.ble b (i+4096) && Nat.blt i b then f (i+4096) else
    bif Nat.ble b i && Nat.blt i (b+4096) then f (i-4096) else f i

/-! ## A fall refuses the walk -/

/-- The key does not increase from `a` to `a+1`. -/
def low (K : ℕ → ℕ) (a : ℕ) : Bool := Nat.ble (K (a+1)) (K a)

theorem not_rising {K : ℕ → ℕ} {a i m : ℕ} (h : low K a = true) (l : i ≤ a) (r : a < m) : ¬Rising K i m :=
  fun up ↦ absurd (up a l r) (not_lt.mpr (Nat.le_of_ble_eq_true h))

/-- Every walk over that place fails. -/
theorem walk_refused {K : ℕ → ℕ} {a i m : ℕ} (h : low K a = true) (l : i ≤ a) (r : a < i+m) :
    climb K m i = false := Bool.eq_false_iff.mpr fun e ↦ not_rising h l r (climb_sound e)

/-- The real keys increase at the 14 boundaries that have a following part. -/
theorem real_steps : ((List.range 14).all fun k ↦ !low key (4096*k+4095)) = true := by decide +kernel

/-! ## Corrupt pointers -/

/-- Keys of the list with one children pointer replaced. -/
def bent (at' new : ℕ) : ℕ → ℕ := keyAt (pointer 0) (put (pointer 1) at' new)

/-- Keys of the list with one pointer to the first part of a label replaced. -/
def leant (at' new : ℕ) : ℕ → ℕ := keyAt (put (pointer 0) at' new) (pointer 1)

/-- Label 4096 as its own child, with a child in the next part, and as a second copy of label 4095. Then as
its own first part, and the last label as its own child. -/
theorem pointer_refused :
    (bent 4096 4096 4096 = 0 ∧ climb (bent 4096 4096) 2 4095 = false) ∧
    (bent 4096 8192 4096 = 0 ∧ climb (bent 4096 8192) 2 4095 = false) ∧
    (bent 4096 1717 4096 = key 4095 ∧ climb (bent 4096 1717) 2 4095 = false) ∧
    (leant 4096 4096 4096 = 0 ∧ climb (leant 4096 4096) 2 4095 = false) ∧
    (bent 59999 59999 59999 = 0 ∧ climb (bent 59999 59999) 1 59998 = false) := by decide +kernel

/-- One word of 32 labels is missing and reads as zero. -/
def blank (f : ℕ → ℕ) (q i : ℕ) : ℕ := bif Nat.beq (i/32) q then 0 else f i

/-- Keys of the list without that word. -/
def cut (q : ℕ) : ℕ → ℕ := keyAt (blank (pointer 0) q) (blank (pointer 1) q)

private theorem cut_steps : ((List.range 1875).all fun q ↦ low (cut q) (32*q+1)) = true := by decide +kernel

/-- **A missing word never passes as a zero**, whichever of the 1875 words it is. -/
theorem word_refused {q : ℕ} (hq : q < 1875) : ¬Rising (cut q) 0 59999 :=
  not_rising (List.all_eq_true.mp cut_steps q (List.mem_range.mpr hq)) (Nat.zero_le _) (by omega)

/-- The index with a wrong promotion pointer at label 8475. -/
def stray : KeptIndex := {index with drop := put (pointer 2) 8475 4104}

theorem promotion_refused : stray.links (pointer 0) (pointer 1) 1 8475 = false ∧
    index.links (pointer 0) (pointer 1) 1 8475 = true ∧ stray.drop 8475 = 4104 ∧ pointer 2 8475 = 4103 := by
  decide +kernel

/-- That pointer is wrong, so the refusal is needed. -/
theorem promotion_false : promote (label 8475) ≠ label (stray.drop 8475) := by
  rw [label_promotes (by decide) (by decide),promotion_refused.2.2.1,promotion_refused.2.2.2]
  exact fun e ↦ absurd (label_apart 4103 (by decide) 4104 (by decide) e) (by decide)

/-! ## Wrong order at the ends of the parts -/

/-- Keys of the list with the labels `a` and `a+1` exchanged. -/
def turned (a : ℕ) : ℕ → ℕ := keyAt (swap (pointer 0) a (a+1)) (swap (pointer 1) a (a+1))

private theorem turned_steps : ((List.range 14).all fun k ↦ Matched.force (4096*k+4095) fun a ↦
    (Nat.beq (turned a a) (key (a+1)) && Nat.beq (turned a (a+1)) (key a)) && low (turned a) a) = true := by
  decide +kernel

/-- **The last label of a part exchanged with the first of the next one, at each of the 14 ends.** Both are
still valid labels with their own keys. The walk of the part refuses the list. -/
theorem turned_refused {k : ℕ} (hk : k < 14) :
    turned (4096*k+4095) (4096*k+4095) = key (4096*k+4096) ∧
    turned (4096*k+4095) (4096*k+4096) = key (4096*k+4095) ∧
    climb (turned (4096*k+4095)) 4096 (4096*k) = false ∧ ¬Rising (turned (4096*k+4095)) 0 59999 := by
  have h := List.all_eq_true.mp turned_steps k (List.mem_range.mpr hk)
  simp only [force_eq,Bool.and_eq_true,Nat.beq_eq] at h
  exact ⟨h.1.1,h.1.2,walk_refused h.2 (by omega) (by omega),not_rising h.2 (Nat.zero_le _) (by omega)⟩

/-- Keys after exchanging the two 4096-place pointer blocks on either side of `b`. -/
def crossed (b : ℕ) : ℕ → ℕ := keyAt (cross (pointer 0) b) (cross (pointer 1) b)

/-- The start of each later part, with a place where the exchanged list falls. -/
def falls : List (ℕ × ℕ) := [(4096,8191),(8192,8191),(12288,12287),(16384,16383),(20480,20479),(24576,24575),
  (28672,28671),(32768,32767),(36864,36863),(40960,40959),(45056,45055),(49152,49151),(53248,53247),
  (57344,53247)]

theorem falls_all : falls.map Prod.fst = (List.range 14).map fun k ↦ 4096*(k+1) := by decide +kernel

private theorem crossed_steps : (falls.all fun p ↦ low (crossed p.1) p.2 && Nat.blt p.2 59999) = true := by
  decide +kernel

/-- At all 14 boundaries swapping fixed blocks breaks the order. The last block extends past the menu. -/
theorem crossed_refused : ∀ p ∈ falls, ¬Rising (crossed p.1) 0 59999 := fun p hp ↦ by
  have h := List.all_eq_true.mp crossed_steps p hp
  rw [Bool.and_eq_true,Nat.blt_eq] at h
  exact not_rising h.1 (Nat.zero_le _) h.2

/-! ## Exchanged keys -/

/-- The key table with the keys 4095 and 4096 exchanged. -/
def swapped : PickTable ℕ := ⟨60000,16,swap key 4095 4096,id⟩

/-- The walk refuses the table, and the table is wrong: one label is lost and the other one is found at a
place that is not its own. -/
theorem keys_refused : climb swapped.key 1 4095 = false ∧ placeBy swapped widths (label 4096) = none ∧
    placeBy swapped widths (label 4095) = some 4096 ∧
    codeKey (widths (label 4096)) ≠ some (swapped.key 4096) := by decide +kernel

/-! ## Missing kept rows -/

/-- The index without the row of one label. -/
def without (i : ℕ) : KeptIndex := {index with slot := put index.slot i 0}

/-- The second walk refuses the index at a label whose promotion has lost its row. -/
theorem target_refused : (without 59941).cover 1 59951 = false ∧ (without 4103).cover 1 8475 = false ∧
    index.cover 1 59951 = true ∧ index.cover 1 8475 = true ∧ (without 0).slot 0 = 0 := by decide +kernel

/-- No number of rows makes the law true without the last row. -/
theorem last_missing (n : ℕ) : ¬(without 59941).Law n := fun h ↦
  (h.exact 59941 (by decide +kernel)).mpr
    (.inr ⟨59951,by decide,by decide +kernel,by decide +kernel⟩) (by decide +kernel)

/-- The same without the row of the empty label. -/
theorem empty_missing (n : ℕ) : ¬(without 0).Law n := fun h ↦
  (h.exact 0 (by decide +kernel)).mpr (.inl rfl) (by decide +kernel)

/-- As forests: a label promotes to label 59941, and the damaged index has no row for it. -/
theorem target_lost : promote (label 59951) = label 59941 ∧ (without 59941).slot 59941 = 0 := by
  refine ⟨?_,by decide +kernel⟩
  rw [label_promotes (by decide) (by decide)]
  exact congrArg label (by decide +kernel)

end Domino.Motif.Bind.Rule.Real.Damage
