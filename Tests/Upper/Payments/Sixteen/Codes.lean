import Mathlib.Util.CountHeartbeats
import Growth1324.Upper.Check.Payments.Codes.FreeMap
import Tests.Upper.Payments.Sixteen.Entries
import Growth1324.Upper.Data.Payments.Columns.AllColumns
import Tests.Upper.Payments.Sixteen.LabelWords

/-! Sixteen sample codes. The first eight sample label, step,
cap, gauge, guard and price cases. The other
eight have successive index gaps of 2964 or 2965 in `PayShard.code` order. -/
namespace PayOrig

abbrev c3486 : Fin 23714 := ⟨3486,by decide⟩
abbrev c18842 : Fin 23714 := ⟨18842,by decide⟩
abbrev c23709 : Fin 23714 := ⟨23709,by decide⟩
abbrev c18850 : Fin 23714 := ⟨18850,by decide⟩
abbrev c22284 : Fin 23714 := ⟨22284,by decide⟩
abbrev c23701 : Fin 23714 := ⟨23701,by decide⟩
abbrev c17676 : Fin 23714 := ⟨17676,by decide⟩
abbrev c18851 : Fin 23714 := ⟨18851,by decide⟩
abbrev c1482 : Fin 23714 := ⟨1482,by decide⟩
abbrev c4446 : Fin 23714 := ⟨4446,by decide⟩
abbrev c7410 : Fin 23714 := ⟨7410,by decide⟩
abbrev c10374 : Fin 23714 := ⟨10374,by decide⟩
abbrev c13339 : Fin 23714 := ⟨13339,by decide⟩
abbrev c16303 : Fin 23714 := ⟨16303,by decide⟩
abbrev c19267 : Fin 23714 := ⟨19267,by decide⟩
abbrev c22231 : Fin 23714 := ⟨22231,by decide⟩

/-- The original test of one code on the production tables, at the final price. -/
abbrev Pays (i : Fin 23714) : Prop := run columns lab tables book (PayShard.code i) = true

/-- The same test at another price. -/
abbrev PaysAt (i : Fin 23714) (p : ℤ) : Prop :=
  run columns lab tables (priced book p) (PayShard.code i) = true

/-- The original test refuses the code at this price. -/
abbrev Refuses (i : Fin 23714) (p : ℤ) : Prop :=
  run columns lab tables (priced book p) (PayShard.code i) = false

end PayOrig
