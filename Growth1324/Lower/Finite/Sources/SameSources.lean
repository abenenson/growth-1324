module

public import Growth1324.Lower.Finite.Copies.Stored.FirstPage
public import Growth1324.Lower.Finite.Sources.Ranges
public import Growth1324.Lower.Data.Sources

/-! # One list of 2,400 sources

`Ticks.Real.ps` is the list that the copies read. Two other tables carry the sources in their own form: the columns
of the source ranges match all 2,400 entries of `ps`, and the first price page matches its first 32, seed budget included. So the
range premise of `finite80_of_parts` holds for `ps`. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.SourceLink
open Checker (Mark)
open Checker.Direct (Code)
open Ticks (markCell marksOf)
open Ticks.Real (ps marksWord)
open SourceMarks (Column)
open SourceMarks.Certificate (sources codeOf codeWords budgetWords xs ys)

/-- Source `i` as the columns store it. -/
noncomputable def column (i : ℕ) : Code × Mark :=
  (codeOf 15 (Column.raw codeWords i),⟨Column.raw budgetWords i,Column.get xs i,Column.get ys i⟩)

/-- Code, budget and both coordinates are equal. -/
def same (a b : Code × Mark) : Bool :=
  decide (a.1 = b.1) && (Nat.beq a.2.budget b.2.budget && (decide (a.2.x = b.2.x) && decide (a.2.y = b.2.y)))

theorem same_eq {a b : Code × Mark} (h : same a b = true) : a = b := by
  obtain ⟨p,m,x,y⟩ := a
  obtain ⟨q,n,z,w⟩ := b
  simp only [same,Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  rfl

theorem rows_0 : (List.range' 0 600).all (fun i ↦ same (markCell marksWord i) (column i)) = true := by decide +kernel
theorem rows_1 : (List.range' 600 600).all (fun i ↦ same (markCell marksWord i) (column i)) = true := by decide +kernel
theorem rows_2 : (List.range' 1200 600).all (fun i ↦ same (markCell marksWord i) (column i)) = true := by decide +kernel
theorem rows_3 : (List.range' 1800 600).all (fun i ↦ same (markCell marksWord i) (column i)) = true := by decide +kernel

theorem row {i : ℕ} (h : i < 2400) : markCell marksWord i = column i := by
  have at' {a : ℕ} (t : (List.range' a 600).all (fun i ↦ same (markCell marksWord i) (column i)) = true)
      (l : a ≤ i) (r : i < a+600) : markCell marksWord i = column i :=
    same_eq (List.all_eq_true.mp t i (List.mem_range'_1.mpr ⟨l,r⟩))
  rcases Nat.lt_or_ge i 600 with a|a
  · exact at' rows_0 (Nat.zero_le _) (by omega)
  rcases Nat.lt_or_ge i 1200 with b|b
  · exact at' rows_1 a (by omega)
  rcases Nat.lt_or_ge i 1800 with c|c
  · exact at' rows_2 b (by omega)
  · exact at' rows_3 c (by omega)

/-- **The list of the copies is the list of the source ranges.** -/
theorem ps_eq : ps = sources := by
  have any (n : ℕ) (le : n ≤ 2400) : (List.range n).map (markCell marksWord) = (List.range n).map column :=
    List.map_congr_left fun _ hi ↦ row ((List.mem_range.mp hi).trans_le le)
  rw [ps,marksOf,sources,SourceMarks.packed,any 2400 le_rfl]
  unfold column
  rfl

theorem ps_length : ps.length = 2400 := by rw [ps_eq]; exact SourceMarks.Certificate.sources_length

/-- The premise `inside` of `finite80_of_parts`, for the shared list. -/
theorem inside : ∀ i : Fin ps.length, RangeLaw (ps.get i).2.x (ps.get i).2.y := by
  rw [ps_eq]
  exact SourceMarks.Certificate.inside

/-- **The sources of the first price page** are the first 32 of the shared list. -/
theorem page_eq : MenuData.sources0 = ps.take 32 := by
  have h : (List.range 32).all (fun i ↦ (MenuData.sources0[i]?).any fun a ↦ same a (markCell marksWord i)) = true := by
    decide +kernel
  have len : MenuData.sources0.length = 32 := by decide +kernel
  refine List.ext_getElem? fun i ↦ ?_
  rcases Nat.lt_or_ge i 32 with lt|ge
  · have t := List.all_eq_true.mp h i (List.mem_range.mpr lt)
    rw [List.getElem?_eq_getElem (len.symm ▸ lt),Option.any_some] at t
    rw [List.getElem?_eq_getElem (len.symm ▸ lt),List.getElem?_take_of_lt lt,ps,marksOf,List.getElem?_map,
      List.getElem?_range (lt.trans (by decide)),Option.map_some,same_eq t]
  · rw [List.getElem?_eq_none (len.le.trans ge),List.getElem?_eq_none]
    rw [List.length_take]
    exact (Nat.min_le_left _ _).trans ge

/-! ## Refused -/

/-- Check the seed budget against a smaller value and a unit coordinate change, then compare source 5 with column 2000. -/
theorem changed_refused : same ([],⟨2891032493643304,-63343548,-5180750⟩) (column 0) = false ∧
    same ([],⟨2891032494135920,-63343548,-5180750⟩) (column 0) = true ∧
    same ([],⟨2891032494135920,-63343547,-5180750⟩) (column 0) = false ∧
    same (markCell marksWord 5) (column 2000) = false := by decide +kernel

end Domino.Motif.Bind.SourceLink
