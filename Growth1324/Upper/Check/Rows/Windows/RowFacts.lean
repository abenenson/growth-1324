import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Check.Rows.Windows.CoefficientTables

/-! What an accepted row proves about any files with the window's chunks.

`row_facts` moves the answer of `rowTest` from the window's own chunks to all files that agree with them on
these chunks and read the one coefficient file. -/
namespace Growth1324.Upper.Check.Rows.Windows
open Decode WindowLight

/-- What the upper bound needs from row `b`: the index of every record behind it, apart from the mark of label 0, lies within its file,
both halves of its test hold, and the two indexes step by the numbers of its used slots and of its slots with a copy. -/
structure RowFacts (F : Files) (b : Nat) : Prop where
  served : served F b = true
  light : light F b = true
  second : second F b = true
  law : law F b = true

variable {F G : Files} {ks : Nat → List Nat}

/-- The start of the output records of a row, for files with the same chunk. -/
theorem start_same (h : Shares F G ks) {b : Nat} (c : has G ks 2 b = true) :
    startAt F b = startAt G b :=
  congrArg (fun w => P9Leaf.field 32 w 0) (get_same (i := 2) h c indexBytes)

/-- The start of the copy records of a row, for files with the same chunk. -/
theorem cstart_same (h : Shares F G ks) {b : Nat} (c : has G ks 4 b = true) :
    cstartAt F b = cstartAt G b :=
  congrArg (fun w => P9Leaf.field 32 w 0) (get_same (i := 4) h c indexBytes)

/-- The index law carries over. -/
theorem law_same (h : Shares F G ks) {b : Nat} (a : lawIn G ks b = true) : law F b = true := by
  unfold lawIn at a
  simp only [Bool.and_eq_true] at a
  obtain ⟨⟨e,⟨s,s'⟩,c,c'⟩,l⟩ := a
  unfold law at l ⊢
  rw [edge_same h e,start_same h s,start_same h s',cstart_same h c,cstart_same h c']
  exact l

/-- `row_facts` in the tier of the row. -/
theorem tier_facts (h : Shares F G ks) (m : F.maps = PacketJoin.mapsFile) {t : Bool} {b : Nat}
    (e : tierE (edge G b) = t) (p : tierTest G ks t b = true) : RowFacts F b := by
  unfold tierTest at p
  simp only [Bool.and_eq_true] at p
  obtain ⟨⟨cov,sv⟩,li,se,la⟩ := p
  have c := cov
  unfold covers at c
  rw [Bool.and_eq_true,Bool.and_eq_true] at c
  have u : tierE (edge F b) = t := by rw [edge_same h c.1.1,e]
  rw [quick_eq _ _ _ _ _ _ fun c _ => heights_eq t c] at li
  refine ⟨?_,?_,?_,law_same h la⟩
  · rw [served_same h cov]
    exact sv
  · rw [light_same h (tables_alike m t) cov u]
    exact li
  · rw [second_same h (tables_alike m t) cov u]
    exact se

/-- **An accepted row has all four facts** in all files that agree with the window on its chunks. -/
theorem row_facts (h : Shares F G ks) (m : F.maps = PacketJoin.mapsFile) {b : Nat}
    (p : rowTest G ks b = true) : RowFacts F b := by
  unfold rowTest at p
  cases e : tierE (edge G b) with
  | true =>
    rw [e,Bool.cond_true] at p
    exact tier_facts h m e p
  | false =>
    rw [e,Bool.cond_false] at p
    exact tier_facts h m e p

end Growth1324.Upper.Check.Rows.Windows
