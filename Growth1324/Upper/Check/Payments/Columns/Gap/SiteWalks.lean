import Growth1324.Upper.Check.Payments.Columns.Gap.GapPresence
import Growth1324.Upper.Data.Payments.Columns.Gap

/-! Every one of the 16,796 walks is stored under the key of its own site. -/

namespace GapColumns
open GapRow

/-- The 1,024 walks from site `1024*c` on. Numbers past the last site start again at 0. -/
noncomputable def walksAt (c : ℕ) : Bool := (List.range 1024).all fun k =>
  walkHere GapReal.walkT 15 (Fin.ofNat 16796 (1024*c+k))

theorem walks0 : walksAt 0 = true := by decide +kernel
theorem walks1 : walksAt 1 = true := by decide +kernel
theorem walks2 : walksAt 2 = true := by decide +kernel
theorem walks3 : walksAt 3 = true := by decide +kernel
theorem walks4 : walksAt 4 = true := by decide +kernel
theorem walks5 : walksAt 5 = true := by decide +kernel
theorem walks6 : walksAt 6 = true := by decide +kernel
theorem walks7 : walksAt 7 = true := by decide +kernel
theorem walks8 : walksAt 8 = true := by decide +kernel
theorem walks9 : walksAt 9 = true := by decide +kernel
theorem walks10 : walksAt 10 = true := by decide +kernel
theorem walks11 : walksAt 11 = true := by decide +kernel
theorem walks12 : walksAt 12 = true := by decide +kernel
theorem walks13 : walksAt 13 = true := by decide +kernel
theorem walks14 : walksAt 14 = true := by decide +kernel
theorem walks15 : walksAt 15 = true := by decide +kernel
theorem walks16 : walksAt 16 = true := by decide +kernel

theorem walks_all (c : ℕ) (h : c < 17) : walksAt c = true :=
  match c, h with
  | 0, _ => walks0
  | 1, _ => walks1
  | 2, _ => walks2
  | 3, _ => walks3
  | 4, _ => walks4
  | 5, _ => walks5
  | 6, _ => walks6
  | 7, _ => walks7
  | 8, _ => walks8
  | 9, _ => walks9
  | 10, _ => walks10
  | 11, _ => walks11
  | 12, _ => walks12
  | 13, _ => walks13
  | 14, _ => walks14
  | 15, _ => walks15
  | 16, _ => walks16
  | n+17, h => absurd h (by omega)

/-- Every walk is stored, under the key of its own site. -/
theorem walk_stored (i : Fin 16796) : walkHere GapReal.walkT 15 i = true := by
  have hi := i.isLt
  have a := walks_all (i.val/1024) (by omega)
  rw [walksAt,List.all_eq_true] at a
  have z := a (i.val%1024) (List.mem_range.mpr (Nat.mod_lt i.val (by decide : 0 < 1024)))
  have s : 1024*(i.val/1024)+i.val%1024 = i.val := Nat.div_add_mod _ _
  have e : Fin.ofNat 16796 i.val = i := Fin.ext (Nat.mod_eq_of_lt hi)
  rw [s,e] at z
  exact z

end GapColumns
