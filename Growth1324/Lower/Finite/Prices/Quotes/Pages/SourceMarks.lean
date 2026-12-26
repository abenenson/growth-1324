module

public import Growth1324.Lower.Data.Copies.FirstPage
public import Growth1324.Lower.Finite.Prices.Quotes.Pages.PairLanes
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! # The marks of the copies are the marks of the partner table

`Ticks.Real.ps` reads budget and coordinates from fields of 64, 48 and 48 bits, with offset `2^47`. The partner
table keeps 64 bits for each, with offset `2^63`. `agree` compares the raw fields of one source, and `same_of` gives
the equality of the two lists if all 2,400 comparisons pass. The real ones come last, in four ranges of 600 sources.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.QuoteMarks
open Checker (Mark)
open Checker.Direct.Chart (Bank atNat atNat_eq every)
open Checker.Direct.Chart.Grid (every_iff)
open Growth1324.Lower.Data.Shards (Partners)
open PageCells (slice)
open PageCells.Full (slice_eq)
open PageCells.Lines (markAt marks)
open Shard (signed)

/-! ## Presence -/

/-- All 38 records of partners are stored. -/
theorem partners_run : Partners.run 0 = 38 := by decide +kernel

theorem partner_stored {i : ℕ} (hi : i < 2400) : ∃ r, Partners.find (i/64) = some r :=
  Bank.run_find partners_run (by decide) _ (Nat.zero_le _) (by omega)

/-- The word of the sources has a key in each of the places `a, …, b-1`. A stored key is never zero. -/
def keyed (w a b : Nat) : Bool :=
  every (b-a) fun i ↦ atNat (Nat.add a i) fun k ↦ Nat.blt 0 (slice w (Nat.mul 256 k) 96)

theorem source_keyed : keyed Bind.Ticks.Real.marksWord 0 2400 = true := by decide +kernel

theorem source_stored {i : ℕ} (hi : i < 2400) : 0 < slice Bind.Ticks.Real.marksWord (256*i) 96 := by
  have ok := source_keyed
  simp only [keyed,every_iff,atNat_eq] at ok
  have x := Nat.blt_eq.mp (ok i hi)
  rwa [show Nat.add 0 i = i from Nat.zero_add i] at x

/-! ## One source -/

/-- Equal budgets, and equal coordinates after each side has the offset of the other. -/
noncomputable def agree (w : Nat) (P : Bank) (i : Nat) : Bool :=
  atNat (atNat (Nat.div i 64) P.get) fun r ↦ atNat (Nat.mul 64 (Nat.mod i 64)) fun k ↦ atNat (Nat.mul 256 i) fun a ↦
    Nat.beq (slice w (Nat.add a 96) 64) (slice r k 64) &&
      (Nat.beq (Nat.add (slice w (Nat.add a 160) 48) 9223372036854775808)
          (Nat.add (slice r (Nat.add 4096 k) 64) 140737488355328) &&
        Nat.beq (Nat.add (slice w (Nat.add a 208) 48) 9223372036854775808)
          (Nat.add (slice r (Nat.add 8192 k) 64) 140737488355328))

theorem offset {u v : ℕ} (h : u+9223372036854775808 = v+140737488355328) : (u : ℤ)-2^47 = signed v := by
  rw [signed,Int.subNatNat_eq_coe]
  omega

theorem mark_of {w : ℕ} {P : Bank} {i : ℕ} (ok : agree w P i = true) :
    (Bind.Ticks.markCell w i).2 = markAt P i := by
  simp only [agree,atNat_eq,Bool.and_eq_true] at ok
  have b : slice w (256*i+96) 64 = slice (P.get (i/64)) (64*(i%64)) 64 := Nat.eq_of_beq_eq_true ok.1
  have x : slice w (256*i+160) 48+9223372036854775808 =
      slice (P.get (i/64)) (4096+64*(i%64)) 64+140737488355328 := Nat.eq_of_beq_eq_true ok.2.1
  have y : slice w (256*i+208) 48+9223372036854775808 =
      slice (P.get (i/64)) (8192+64*(i%64)) 64+140737488355328 := Nat.eq_of_beq_eq_true ok.2.2
  have cut (a n : ℕ) : w >>> a % 2^n = slice w a n := by rw [slice_eq,Nat.shiftRight_eq_div_pow]
  change (⟨w >>> (256*i+96) % 2^64,(w >>> (256*i+160) % 2^48 : ℕ)-2^47,
    (w >>> (256*i+208) % 2^48 : ℕ)-2^47⟩ : Mark) = markAt P i
  rw [cut,cut,cut,b,offset x,offset y,markAt]

/-! ## All sources -/

/-- The sources `a, …, b-1` agree. -/
noncomputable def agrees (w : Nat) (P : Bank) (a b : Nat) : Bool :=
  every (b-a) fun i ↦ atNat (Nat.add a i) (agree w P)

theorem agrees_at {w : ℕ} {P : Bank} {a b : ℕ} (ok : agrees w P a b = true) :
    ∀ i, a ≤ i → i < b → agree w P i = true := by
  simp only [agrees,every_iff,atNat_eq] at ok
  intro i ai ib
  have x := ok (i-a) (by omega)
  rwa [show Nat.add a (i-a) = i from Nat.add_sub_of_le ai] at x

/-- For any word and any bank, agreement of the raw fields gives the same list of marks. -/
theorem same_of {w : ℕ} {P : Bank} (ok : ∀ i < 2400, agree w P i = true) :
    (Bind.Ticks.marksOf w 2400).map Prod.snd = marks P := by
  rw [Bind.Ticks.marksOf,marks,List.map_map]
  exact List.map_congr_left fun i hi ↦ mark_of (ok i (List.mem_range.mp hi))

/-! ## The real word and the real table -/

theorem part0 : agrees Bind.Ticks.Real.marksWord Partners 0 600 = true := by decide +kernel
theorem part1 : agrees Bind.Ticks.Real.marksWord Partners 600 1200 = true := by decide +kernel
theorem part2 : agrees Bind.Ticks.Real.marksWord Partners 1200 1800 = true := by decide +kernel
theorem part3 : agrees Bind.Ticks.Real.marksWord Partners 1800 2400 = true := by decide +kernel

theorem agree_all : ∀ i < 2400, agree Bind.Ticks.Real.marksWord Partners i = true := by
  intro i hi
  rcases Nat.lt_or_ge i 600 with a|a
  · exact agrees_at part0 i (Nat.zero_le _) a
  rcases Nat.lt_or_ge i 1200 with b|b
  · exact agrees_at part1 i a b
  rcases Nat.lt_or_ge i 1800 with c|c
  · exact agrees_at part2 i b c
  · exact agrees_at part3 i c hi

/-- **The list of the copies has the marks of the partner table**, all 2,400 in the same order. -/
theorem same : Bind.Ticks.Real.ps.map Prod.snd = PageCells.Lines.marks Growth1324.Lower.Data.Shards.Partners :=
  same_of agree_all

end Domino.Motif.QuoteMarks
