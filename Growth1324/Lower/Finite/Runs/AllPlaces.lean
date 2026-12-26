module

public import Growth1324.Lower.Finite.Runs.AllRows
public import Growth1324.Lower.Data.Facts.Places.Part000
public import Growth1324.Lower.Data.Facts.Places.Part001
public import Growth1324.Lower.Data.Facts.Places.Part002

/-! # The kept sum of every place is stored -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem kept_named : kept.all named = true := rack_named kept_ok

/-- **All 60000 places** have a positive kept sum. -/
theorem places_ok : Stored Rule.Real.nameAt rack.read positive 0 60000 :=
  (Stored.join (a := 0) (n := 28000) (m := 32000) (Stored.join (a := 0) (n := 12000) (m := 16000) (Stored.join (a := 0) (n := 4000) (m := 8000) (Stored.walk kept_named (by decide) place000_ok) (Stored.join (a := 4000) (n := 4000) (m := 4000) (Stored.walk kept_named (by decide) place001_ok) (Stored.walk kept_named (by decide) place002_ok))) (Stored.join (a := 12000) (n := 8000) (m := 8000) (Stored.join (a := 12000) (n := 4000) (m := 4000) (Stored.walk kept_named (by decide) place003_ok) (Stored.walk kept_named (by decide) place004_ok)) (Stored.join (a := 20000) (n := 4000) (m := 4000) (Stored.walk kept_named (by decide) place005_ok) (Stored.walk kept_named (by decide) place006_ok)))) (Stored.join (a := 28000) (n := 16000) (m := 16000) (Stored.join (a := 28000) (n := 8000) (m := 8000) (Stored.join (a := 28000) (n := 4000) (m := 4000) (Stored.walk kept_named (by decide) place007_ok) (Stored.walk kept_named (by decide) place008_ok)) (Stored.join (a := 36000) (n := 4000) (m := 4000) (Stored.walk kept_named (by decide) place009_ok) (Stored.walk kept_named (by decide) place010_ok))) (Stored.join (a := 44000) (n := 8000) (m := 8000) (Stored.join (a := 44000) (n := 4000) (m := 4000) (Stored.walk kept_named (by decide) place011_ok) (Stored.walk kept_named (by decide) place012_ok)) (Stored.join (a := 52000) (n := 4000) (m := 4000) (Stored.walk kept_named (by decide) place013_ok) (Stored.walk kept_named (by decide) place014_ok)))))

end Domino.Motif.Bind.KeepStore
