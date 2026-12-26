module

public import Growth1324.Lower.Finite.Prices.Quotes.RowWord
public import Growth1324.Lower.Finite.Prices.Quotes.Stages
public import Growth1324.Lower.Finite.Prices.Quotes.Addresses.RowHints
public import Growth1324.Lower.Data.Prices.Packs.Roots

/-! # The mixed term of two parts is a number of stage 2

The menu uses 2,475 part indices. One word gives for each part its column and
the column of its tail, a second one its gain. Both are present (`parts_run`) and tested once (`parts_ok`). The empty part has no
tail. Its tail column is 2498, where every chart row is zero.

`mixed_at` says that `Direct.mixed` on the hinted chart returns `mixAt` of the stored rows, for every two parts.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart
open Checker.Direct (Code Params Box delta mixed tail)
open Checker.Direct.Chart
open Growth1324.Lower
open QuoteLanes (one low high col back gain mixAt)

/-- The reads of the payment: the shared chart with the two hint tables. -/
noncomputable def db : Checker.Direct.Cache := shared.cache rowHint colHint
/-- The code of a column. -/
noncomputable def key (j : ℕ) : Code := (shared.col j).key

/-! ## Reading one cell by two codes -/

theorem corner_keys : (shared.col 0).key = [] ∧ shared.axis 0 = 0 ∧ (shared.row 0).key = [] := by decide +kernel

/-- A read with a row code and a column code returns the cell of the axis row. -/
theorem db_hit {a b : ℕ} (ha : a < 2498) (hb : b < 2498) : db (key a) (key b) = some (shared.get (shared.axis a) b) := by
  obtain ⟨lt,same,hint⟩ := axis_hints a ha
  have row : rowHint (shared.row (shared.axis a)).key = shared.axis a := by rw [same]; exact hint
  have h := cache_hit (g := shared) (x := rowHint) (y := colHint) lt hb row (col_hints b (Nat.zero_le _) hb)
  rw [same] at h
  exact h

/-- **Every read is there**, and its total is a lane of the row word. The empty row is read through column 0. -/
theorem read_hit {a b : ℕ} (ha : a < 2498) (hb : b < 2498) : ∃ e, Checker.Direct.read db (key a) (key b) = some e ∧
    e.total = wide 192 (rowWord (shared.axis a)) b := by
  obtain ⟨la,_,xa⟩ := axis_hints a ha
  obtain ⟨lb,_,_⟩ := axis_hints b hb
  by_cases empty : key a = []
  · have zero : shared.axis a = 0 := by
      obtain ⟨_,_,x0⟩ := axis_hints 0 (by decide)
      have e : (shared.col a).key = (shared.col 0).key := empty.trans corner_keys.1.symm
      rw [← xa,e,x0]
      exact corner_keys.2.1
    have hit : db (key b) [] = some (shared.get (shared.axis b) 0) := by
      have h := db_hit hb (show 0 < 2498 by decide)
      rwa [show key 0 = [] from corner_keys.1] at h
    refine ⟨⟨(shared.get (shared.axis b) 0).total,(shared.get (shared.axis b) 0).total⟩,?_,?_⟩
    · rw [empty]
      unfold Checker.Direct.read
      rw [ite_eq_left (by rfl),hit]
      rfl
    · change (shared.get (shared.axis b) 0).total = _
      rw [zero,get_total lb (by decide),row_total lb,row_total (by decide),axis_total hb]
  · refine ⟨shared.get (shared.axis a) b,?_,get_total la hb⟩
    unfold Checker.Direct.read
    rw [ite_eq_right (by simpa using empty)]
    exact db_hit ha hb

/-! ## Lanes of a row word -/

theorem low_wide (A j : ℕ) : low A j = (wide 192 A j).lo := by
  change A >>> (192*j) % 2^128 = A / 2^(j*192) % cap
  rw [Nat.shiftRight_eq_div_pow,Nat.mul_comm j]
  rfl

theorem high_wide (A j : ℕ) : high A j = (wide 192 A j).hi := by
  change A >>> (192*j) % 2^128+A >>> (192*j+128) % 2^64 = A / 2^(j*192) % cap+A / 2^(j*192) / cap % 2^64
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.mul_comm j,pow_add,← Nat.div_div_eq_div_mul]
  rfl

theorem past {A n : ℕ} (h : A < 2^(192*n)) : low A n = 0 ∧ high A n = 0 := by
  have a : A / 2^(192*n) = 0 := cut_off h (Nat.le_refl _)
  have b : A / 2^(192*n+128) = 0 := cut_off h (Nat.le_add_right _ _)
  rw [low,high,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,a,b]
  exact ⟨rfl,rfl⟩

theorem nothing (j : ℕ) : low 0 j = 0 ∧ high 0 j = 0 := by
  rw [low,high,Nat.zero_shiftRight,Nat.zero_shiftRight]
  exact ⟨rfl,rfl⟩

/-! ## The stored parts -/

theorem parts_run : Data.PriceParts.run 0 = 2 := by decide +kernel
/-- Both words are stored. -/
theorem parts_stored : (∃ w, Data.PriceParts.find 0 = some w) ∧ ∃ w, Data.PriceParts.find 1 = some w :=
  ⟨Bank.run_find parts_run (by decide) 0 (Nat.zero_le _) (by decide),Bank.run_find parts_run (by decide) 1 (Nat.zero_le _) (by decide)⟩

/-- Columns of the parts and of their tails. -/
noncomputable def places : ℕ := Data.PriceParts.get 0
/-- Gains of the parts, 104 bits each. -/
noncomputable def gains : ℕ := Data.PriceParts.get 1
/-- The code of part `v`. -/
noncomputable def code (v : ℕ) : Code := key (col places v)
/-- The upper end of the divisor of every mixed term. -/
def den : ℕ := 9887483206518653618566651

theorem den_eq : (MenuPage.config.den false).hi = den := by decide +kernel

/-- Check the column and gain of each part. The empty part at index zero uses sentinel 2498, all others require an in-range tail column. -/
noncomputable def partOk (I R v : ℕ) : Bool :=
  atNat (col I v) fun a ↦ atNat (back I v) fun b ↦
    Nat.blt a 2498 && (bif Nat.beq v 0 then Nat.beq b 2498 && (key a).isEmpty else
      Nat.blt b 2498 && !(key a).isEmpty && (key b == tail (key a))) &&
        (delta MenuPage.config db (key a) == some (gain 104 R v))

theorem partOk_elim {v : ℕ} (h : partOk places gains v = true) : col places v < 2498 ∧ delta MenuPage.config db (code v) = some (gain 104 gains v) ∧
    ((v = 0 ∧ code v = [] ∧ back places v = 2498) ∨
      (v ≠ 0 ∧ code v ≠ [] ∧ back places v < 2498 ∧ key (back places v) = tail (code v))) := by
  rw [partOk,atNat_eq,atNat_eq,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq,beq_iff_eq] at h
  obtain ⟨⟨a,b⟩,c⟩ := h
  refine ⟨a,c,?_⟩
  rcases Nat.eq_zero_or_pos v with rfl|pos
  · rw [show Nat.beq 0 0 = true from rfl,Bool.cond_true,Bool.and_eq_true,Nat.beq_eq,List.isEmpty_iff] at b
    exact .inl ⟨rfl,b.2,b.1⟩
  · rw [beq_off (Nat.ne_of_gt pos),Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq,beq_iff_eq,Bool.not_eq_true',
      ← Bool.not_eq_true,List.isEmpty_iff] at b
    exact .inr ⟨Nat.ne_of_gt pos,b.1.2,b.1.1,b.2⟩

theorem parts_ok0 : (every 825 fun v ↦ atNat v (partOk places gains)) = true := by decide +kernel
theorem parts_ok1 : (every 825 fun v ↦ atNat (Nat.add 825 v) (partOk places gains)) = true := by decide +kernel
theorem parts_ok2 : (every 825 fun v ↦ atNat (Nat.add 1650 v) (partOk places gains)) = true := by decide +kernel

theorem parts_ok {v : ℕ} (hv : v < 2475) : partOk places gains v = true := by
  have three : v < 825 ∨ (825 ≤ v ∧ v < 1650) ∨ (1650 ≤ v ∧ v < 2475) := by omega
  rcases three with h|h|h
  · have x := Grid.every_iff.mp parts_ok0 v h
    rwa [atNat_eq] at x
  · have x := Grid.every_iff.mp parts_ok1 (v-825) (by omega)
    rwa [atNat_eq,show Nat.add 825 (v-825) = v from Nat.add_sub_of_le h.1] at x
  · have x := Grid.every_iff.mp parts_ok2 (v-1650) (by omega)
    rwa [atNat_eq,show Nat.add 1650 (v-1650) = v from Nat.add_sub_of_le h.1] at x

/-! ## The mixed term -/

/-- The chart row of part `u`, and the row of its tail. The empty part has none. -/
noncomputable def ownRow (u : ℕ) : ℕ := rowWord (shared.axis (col places u))
noncomputable def tailRow (u : ℕ) : ℕ := bif Nat.beq u 0 then 0 else rowWord (shared.axis (back places u))

/-- The number of stage 2 for the parts `u` and `v`. -/
noncomputable def term (u v : ℕ) : ℕ := mixAt 104 den (ownRow u) (tailRow u) places gains (gain 104 gains u) v

/-- **The mixed term of two parts**, read from the hinted chart, is `term`. -/
theorem mixed_at {u v : ℕ} (hu : u < 2475) (hv : v < 2475) :
    mixed MenuPage.config db (code u) (code v) = some (term u v) := by
  obtain ⟨cu,gu,tu⟩ := partOk_elim (parts_ok hu)
  obtain ⟨cv,gv,tv⟩ := partOk_elim (parts_ok hv)
  obtain ⟨x,hx,xt⟩ := read_hit cu cv
  have hx : Checker.Direct.read db (code u) (code v) = some x := hx
  have xl : x.total.lo = low (ownRow u) (col places v) := by rw [xt,low_wide]; rfl
  unfold mixed term mixAt
  rw [hx,gu,gv,den_eq,← xl]
  rcases tu with ⟨u0,ue,_⟩|⟨u1,ue,ub,ut⟩ <;> rcases tv with ⟨v0,ve,vb⟩|⟨v1,ve,vb,vt⟩
  · have z := nothing
    have own0 : high (ownRow u) (back places v) = 0 := by rw [vb]; exact (past (row_lt (axis_hints _ cu).1)).2
    rw [show tailRow u = 0 by rw [u0]; rfl,(z _).1,(z _).2,own0,ue,ve]
    rfl
  · obtain ⟨c,hc,ct⟩ := read_hit cu vb
    have hc : Checker.Direct.read db (code u) (tail (code v)) = some c := by rw [← vt]; exact hc
    have ch : c.total.hi = high (ownRow u) (back places v) := by rw [ct,high_wide]; rfl
    have z := nothing
    have ne : (code v).isEmpty = false := by simpa using ve
    rw [show tailRow u = 0 by rw [u0]; rfl,(z _).1,(z _).2,← ch,hc,ne,ue]
    rfl
  · obtain ⟨b,hb,bt⟩ := read_hit ub cv
    have hb : Checker.Direct.read db (tail (code u)) (code v) = some b := by rw [← ut]; exact hb
    have tr : tailRow u = rowWord (shared.axis (back places u)) := by rw [tailRow,beq_off u1,Bool.cond_false]
    have bh : b.total.hi = high (tailRow u) (col places v) := by rw [bt,high_wide,tr]
    have ne : (code u).isEmpty = false := by simpa using ue
    have own0 : high (ownRow u) (back places v) = 0 := by rw [vb]; exact (past (row_lt (axis_hints _ cu).1)).2
    have tail0 : low (tailRow u) (back places v) = 0 := by rw [vb,tr]; exact (past (row_lt (axis_hints _ ub).1)).1
    rw [← bh,own0,tail0,hb,ne,ve]
    rfl
  · obtain ⟨b,hb,bt⟩ := read_hit ub cv
    obtain ⟨c,hc,ct⟩ := read_hit cu vb
    obtain ⟨t,ht,tt⟩ := read_hit ub vb
    have hb : Checker.Direct.read db (tail (code u)) (code v) = some b := by rw [← ut]; exact hb
    have hc : Checker.Direct.read db (code u) (tail (code v)) = some c := by rw [← vt]; exact hc
    have ht : Checker.Direct.read db (tail (code u)) (tail (code v)) = some t := by rw [← ut,← vt]; exact ht
    have tr : tailRow u = rowWord (shared.axis (back places u)) := by rw [tailRow,beq_off u1,Bool.cond_false]
    have bh : b.total.hi = high (tailRow u) (col places v) := by rw [bt,high_wide,tr]
    have ch : c.total.hi = high (ownRow u) (back places v) := by rw [ct,high_wide]; rfl
    have tl : t.total.lo = low (tailRow u) (back places v) := by rw [tt,low_wide,tr]
    have nu : (code u).isEmpty = false := by simpa using ue
    have nv : (code v).isEmpty = false := by simpa using ve
    rw [← bh,← ch,← tl,hb,hc,ht,nu,nv]
    rfl

end Domino.Motif.TreeChart
