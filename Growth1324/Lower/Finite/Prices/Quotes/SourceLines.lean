module

public import Growth1324.Lower.Finite.Prices.Quotes.StoredLines
public import Growth1324.Lower.Data.Copies.FirstPage

/-! # The stored lines are those of the 2,400 sources

`lineOk w j` computes the line of the code in mark `j` of the word `w` on the hinted chart and compares it with the stored one. The path
counts are computed by `Ledger.line`, which tries the suggested column and falls back to the suffix itself on a mismatch.

`lined_of` requires `lineOk` for all 2,400 indices of the word. The word of `Ticks.Real.ps` is put in last.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart
open Checker.Direct.Chart
open Bind.Ticks (markCell marksOf)
open Bind.Ticks.Real (marksWord ps)

/-- The line `l` is that of the code in mark `j`, and its parts are stored ones. -/
noncomputable def lineIs (w j l : ℕ) : Bool :=
  (ledger.line (markCell w j).1 == some (entries l)) && partsIn 2475 l

noncomputable def lineOk (w j : ℕ) : Bool := lineIs w j (line j)

theorem lined_of {w : ℕ} (ok : ∀ j < 2400, lineOk w j = true) : Lined (marksOf w 2400) := by
  intro j x hx
  rw [marksOf,List.getElem?_map,Option.map_eq_some_iff] at hx
  obtain ⟨t,ht,rfl⟩ := hx
  obtain ⟨lt,same⟩ := List.getElem?_eq_some_iff.mp ht
  rw [List.length_range] at lt
  rw [List.getElem_range] at same
  subst same
  have h := ok j lt
  rw [lineOk,lineIs,Bool.and_eq_true,beq_iff_eq,Ledger.line_eq] at h
  exact ⟨lt,h.1,h.2⟩

/-- The rows `a, …, a+k-1` of a word of marks have their stored lines. -/
def LinesFrom (w a k : ℕ) : Prop := ∀ j, a ≤ j → j < a+k → lineOk w j = true

theorem lines_from {w a k : ℕ} (h : (every k fun j ↦ atNat (Nat.add a j) (lineOk w)) = true) : LinesFrom w a k := by
  intro j lo hi
  have x := Grid.every_iff.mp h (j-a) (by omega)
  rwa [atNat_eq,show Nat.add a (j-a) = j from Nat.add_sub_of_le lo] at x

theorem LinesFrom.join {w a m n : ℕ} (l : LinesFrom w a m) (r : LinesFrom w (a+m) n) : LinesFrom w a (m+n) := by
  intro j lo hi
  by_cases h : j < a+m
  · exact l j lo h
  · exact r j (by omega) (by omega)

theorem lines_ok0 : (every 75 fun j ↦ atNat (Nat.add 0 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok1 : (every 75 fun j ↦ atNat (Nat.add 75 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok2 : (every 75 fun j ↦ atNat (Nat.add 150 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok3 : (every 75 fun j ↦ atNat (Nat.add 225 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok4 : (every 75 fun j ↦ atNat (Nat.add 300 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok5 : (every 75 fun j ↦ atNat (Nat.add 375 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok6 : (every 75 fun j ↦ atNat (Nat.add 450 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok7 : (every 75 fun j ↦ atNat (Nat.add 525 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok8 : (every 75 fun j ↦ atNat (Nat.add 600 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok9 : (every 75 fun j ↦ atNat (Nat.add 675 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok10 : (every 75 fun j ↦ atNat (Nat.add 750 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok11 : (every 75 fun j ↦ atNat (Nat.add 825 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok12 : (every 75 fun j ↦ atNat (Nat.add 900 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok13 : (every 75 fun j ↦ atNat (Nat.add 975 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok14 : (every 75 fun j ↦ atNat (Nat.add 1050 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok15 : (every 75 fun j ↦ atNat (Nat.add 1125 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok16 : (every 75 fun j ↦ atNat (Nat.add 1200 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok17 : (every 75 fun j ↦ atNat (Nat.add 1275 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok18 : (every 75 fun j ↦ atNat (Nat.add 1350 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok19 : (every 75 fun j ↦ atNat (Nat.add 1425 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok20 : (every 75 fun j ↦ atNat (Nat.add 1500 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok21 : (every 75 fun j ↦ atNat (Nat.add 1575 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok22 : (every 75 fun j ↦ atNat (Nat.add 1650 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok23 : (every 75 fun j ↦ atNat (Nat.add 1725 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok24 : (every 75 fun j ↦ atNat (Nat.add 1800 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok25 : (every 75 fun j ↦ atNat (Nat.add 1875 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok26 : (every 75 fun j ↦ atNat (Nat.add 1950 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok27 : (every 75 fun j ↦ atNat (Nat.add 2025 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok28 : (every 75 fun j ↦ atNat (Nat.add 2100 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok29 : (every 75 fun j ↦ atNat (Nat.add 2175 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok30 : (every 75 fun j ↦ atNat (Nat.add 2250 j) (lineOk marksWord)) = true := by decide +kernel
theorem lines_ok31 : (every 75 fun j ↦ atNat (Nat.add 2325 j) (lineOk marksWord)) = true := by decide +kernel

theorem lines_part0 : LinesFrom marksWord 0 600 :=
  (((((((lines_from lines_ok0).join (lines_from lines_ok1)).join (lines_from lines_ok2)).join (lines_from lines_ok3)).join (lines_from lines_ok4)).join (lines_from lines_ok5)).join (lines_from lines_ok6)).join (lines_from lines_ok7)
theorem lines_part1 : LinesFrom marksWord 600 600 :=
  (((((((lines_from lines_ok8).join (lines_from lines_ok9)).join (lines_from lines_ok10)).join (lines_from lines_ok11)).join (lines_from lines_ok12)).join (lines_from lines_ok13)).join (lines_from lines_ok14)).join (lines_from lines_ok15)
theorem lines_part2 : LinesFrom marksWord 1200 600 :=
  (((((((lines_from lines_ok16).join (lines_from lines_ok17)).join (lines_from lines_ok18)).join (lines_from lines_ok19)).join (lines_from lines_ok20)).join (lines_from lines_ok21)).join (lines_from lines_ok22)).join (lines_from lines_ok23)
theorem lines_part3 : LinesFrom marksWord 1800 600 :=
  (((((((lines_from lines_ok24).join (lines_from lines_ok25)).join (lines_from lines_ok26)).join (lines_from lines_ok27)).join (lines_from lines_ok28)).join (lines_from lines_ok29)).join (lines_from lines_ok30)).join (lines_from lines_ok31)

theorem lines_ok {j : ℕ} (hj : j < 2400) : lineOk marksWord j = true :=
  (((lines_part0.join lines_part1).join lines_part2).join lines_part3) j (Nat.zero_le j) (by omega)

/-- **The stored lines are those of the shared sources.** -/
theorem lined : Lined ps := lined_of fun _ hj ↦ lines_ok hj

end Domino.Motif.TreeChart
