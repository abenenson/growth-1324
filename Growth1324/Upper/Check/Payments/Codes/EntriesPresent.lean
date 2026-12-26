import Growth1324.Upper.Check.Payments.Codes.CommonPacket

/-! Presence of the three entries of every code: the field `codes` of `PacketJoin.Missing`.

Presence is a statement of its own and no part of a run. The key word of a code is in `Passes.word`.
The chunks of the record files are in `PacketJoin.Trees.here`, which belongs to the packet. A run does
not show them: `Refuse.outputs_unseen` passes with no output chunk. -/

namespace PayCodes
open PayTab (Tab)

/-- Every address of a filled tree is stored. -/
theorem fill_here {α : Type} (f : ℕ → α) (h a i : ℕ) (lt : i < 2^h) :
    Base.here (Tab.fill f h a) h i = true := by
  induction h generalizing a i with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ h ih =>
    rw [Tab.fill,Base.here]
    split
    · next l => exact ih a i l
    · next g => exact ih (a+2^h) (i-2^h) (by rw [pow_succ] at lt; omega)

/-- Tags and gauge of code `i` are stored. -/
noncomputable def entry (i : ℕ) : Bool :=
  Base.here J7.tags 15 i && Base.here J7.freeGauge 15 i

/-- 256 codes from `256*j` on. An index past the last code is padding and passes. -/
noncomputable def group (j : ℕ) : Bool :=
  P9Leaf.each (fun k => cond (Nat.blt (256*j+k) 23714) (entry (256*j+k)) true) 256

/-- Eight groups. Twelve of these cover the 93 groups of all codes and three groups of padding. -/
noncomputable def eight (j : ℕ) : Bool := P9Leaf.each (fun k => group (8*j+k)) 8

theorem e0 : eight 0 = true := by decide +kernel
theorem e1 : eight 1 = true := by decide +kernel
theorem e2 : eight 2 = true := by decide +kernel
theorem e3 : eight 3 = true := by decide +kernel
theorem e4 : eight 4 = true := by decide +kernel
theorem e5 : eight 5 = true := by decide +kernel
theorem e6 : eight 6 = true := by decide +kernel
theorem e7 : eight 7 = true := by decide +kernel
theorem e8 : eight 8 = true := by decide +kernel
theorem e9 : eight 9 = true := by decide +kernel
theorem e10 : eight 10 = true := by decide +kernel
theorem e11 : eight 11 = true := by decide +kernel

theorem eights : ∀ j, j < 12 → eight j = true
  | 0, _ => e0
  | 1, _ => e1
  | 2, _ => e2
  | 3, _ => e3
  | 4, _ => e4
  | 5, _ => e5
  | 6, _ => e6
  | 7, _ => e7
  | 8, _ => e8
  | 9, _ => e9
  | 10, _ => e10
  | 11, _ => e11
  | j+12, h => absurd h (by omega)

theorem group_ok {j : ℕ} (h : j < 96) : group j = true := by
  have a : group (8*(j/8)+j%8) = true :=
    P9Leaf.each_iff.mp (eights (j/8) (by omega)) (j%8) (Nat.mod_lt _ (by decide))
  rwa [Nat.div_add_mod] at a

/-- 93 groups of 256 codes. The last group has 162. -/
noncomputable def entries : Bool :=
  P9Leaf.each (fun j => P9Leaf.each (fun k =>
    cond (Nat.blt (256*j+k) 23714) (entry (256*j+k)) true) 256) 93

theorem entries_ok : entries = true :=
  P9Leaf.each_iff.mpr fun j h => group_ok (h.trans (by decide))

theorem picked (x : Bool) : cond true x true = x := rfl

theorem entry_ok {i : ℕ} (hi : i < 23714) : entry i = true := by
  have a := P9Leaf.each_iff.mp entries_ok (i/256) (by omega)
  have b : cond (Nat.blt (256*(i/256)+i%256) 23714) (entry (256*(i/256)+i%256)) true = true :=
    P9Leaf.each_iff.mp a (i%256) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod,(Nat.blt_eq.mpr hi : Nat.blt i 23714 = true),picked] at b
  exact b

/-- **Price, tags and gauge of all 23714 codes are stored:** the field `codes` of `Missing Y`. -/
theorem codes_stored {Y : PacketJoin.Tables} (price : Y.price = RealPacket.priceTab)
    (tags : Y.tags = J7.tags) (gauge : Y.freeGauge = J7.freeGauge) (i : ℕ) (hi : i < 23714) :
    (Base.here Y.price 15 i && (Base.here Y.tags 15 i && Base.here Y.freeGauge 15 i)) = true := by
  have e := entry_ok hi
  have q : Base.here Y.price 15 i = true := by
    rw [price,RealPacket.priceTab]
    exact fill_here _ 15 0 i (hi.trans (by decide))
  rw [tags,gauge,q,Bool.true_and]
  exact e

/-- The same for the filled tables. -/
theorem fill_stored {Y : PacketJoin.Tables} (p : Placed Y) (i : ℕ) (hi : i < 23714) :
    (Base.here (RealPacket.fill Y).price 15 i && (Base.here (RealPacket.fill Y).tags 15 i &&
      Base.here (RealPacket.fill Y).freeGauge 15 i)) = true :=
  codes_stored (Y := RealPacket.fill Y) rfl p.tags p.gauge i hi

end PayCodes
