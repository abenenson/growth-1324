import Tests.Lower.Runs.StoredTables

/-! Each item must give exactly one error containing its marker's diagnostic text. The accepted twins are in
`Tests.Lower.Runs.StoredTables` and `Growth1324.Lower.Check.RunSupply`. -/

namespace Domino.Motif.Bind.KeepStore.Controls
open Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump

-- K1 | proved that the proposition | the last box one unit narrower
example : rowOK params shelf.read last ⟨653847032186305565,653847032186305830⟩ = true := by decide +kernel

-- K2 | proved that the proposition | a kept sum one unit higher
example : keepOK params shelf.read rack.read [1,2,3,0,5] 341524244659993 = true := by decide +kernel

-- K3 | proved that the proposition | a page without the other pages
example : run078.all (rowQ run078 params) = true := by decide +kernel

-- K4 | proved that the proposition | one row too many
example : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 2 59648 = true := by decide +kernel

-- K5 | (kernel) application type mismatch | one place too many
example : placesQ kept Rule.Real.nameAt positive 2 59999 = true := by decide +kernel

-- K6 | ype mismatch | one place too many in the joined statement
example : Stored Rule.Real.nameAt rack.read positive 0 60001 := by with_reducible exact places_ok

-- K7 | ype mismatch | another number at the empty code
example : supply.keep [] = 1125177934813464 := by with_reducible exact supply.root

-- K8 | ype mismatch | the ends of another run table
example (T : RunTable) : PathLaw shelf.read (Assembly.picksOf Ticks.Full.sheet) T := by
  with_reducible exact paths supply.keep

-- K9 | ype mismatch | the lower bound turned around
example (p : Code) : coefficient Join.grid root8 p ≤ tick (supply.keep p) := by with_reducible exact supply.low p

-- K11 | proved that the proposition ... 59999 + 2 ≤ 60000 | a walk whose range is one place too long
example : Stored Rule.Real.nameAt kept.rack.read positive 59999 2 :=
  Stored.walk kept_named (by decide) (by decide +kernel : walkQ kept Rule.Real.nameAt positive 2 59999 = true)

-- K10 | nknown identifier | an undeclared name, which only `autoImplicit = false` refuses
example (x : undeclared) : x = x := rfl

end Domino.Motif.Bind.KeepStore.Controls
