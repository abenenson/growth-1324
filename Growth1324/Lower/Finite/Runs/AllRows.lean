module

public import Growth1324.Lower.Data.Facts.Boxes.Part000
public import Growth1324.Lower.Data.Facts.Boxes.Part001
public import Growth1324.Lower.Data.Facts.Boxes.Part002
public import Growth1324.Lower.Data.Facts.Boxes.Part003
public import Growth1324.Lower.Data.Facts.Boxes.Part004
public import Growth1324.Lower.Data.Facts.Boxes.Part005
public import Growth1324.Lower.Data.Facts.Boxes.Part006
public import Growth1324.Lower.Data.Facts.Boxes.Part007
public import Growth1324.Lower.Data.Facts.Boxes.Part008
public import Growth1324.Lower.Data.Facts.Boxes.Part009
public import Growth1324.Lower.Data.Facts.Boxes.Part010
public import Growth1324.Lower.Data.Facts.KeptSums.Part000
public import Growth1324.Lower.Data.Facts.KeptSums.Part001
public import Growth1324.Lower.Data.Facts.KeptSums.Part002
public import Growth1324.Lower.Data.Facts.KeptSums.Part003
public import Growth1324.Lower.Data.Facts.KeptSums.Part004
public import Growth1324.Lower.Data.Facts.KeptSums.Part005
public import Growth1324.Lower.Data.Facts.KeptSums.Part006
public import Growth1324.Lower.Data.Facts.KeptSums.Part007
public import Growth1324.Lower.Data.Facts.KeptSums.Part008
public import Growth1324.Lower.Data.Facts.KeptSums.Part009
public import Growth1324.Lower.Data.Facts.KeptSums.Part010
public import Growth1324.Lower.Data.Facts.KeptSums.Part011
public import Growth1324.Lower.Data.Facts.KeptSums.Part012
public import Growth1324.Lower.Data.Facts.KeptSums.Part013
public import Growth1324.Lower.Data.Facts.KeptSums.Part014
public import Growth1324.Lower.Data.Facts.KeptSums.Part015
public import Growth1324.Lower.Data.Facts.KeptSums.Part016

/-! # Every box and every kept sum passes its row test

Each page was tested against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore
open Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump

theorem boxes_ok : boxes.all (rowQ boxes params) = true :=
  Bank.both (Bank.both (Bank.both (Bank.both (Bank.both (Bank.both run000_ok run001_ok) (Bank.both run002_ok run003_ok)) (Bank.both (Bank.both run004_ok run005_ok) (Bank.both run006_ok (Bank.both run007_ok run008_ok)))) (Bank.both (Bank.both (Bank.both run009_ok run010_ok) (Bank.both run011_ok (Bank.both run012_ok run013_ok))) (Bank.both (Bank.both run014_ok run015_ok) (Bank.both run016_ok (Bank.both run017_ok run018_ok))))) (Bank.both (Bank.both (Bank.both (Bank.both run019_ok run020_ok) (Bank.both run021_ok (Bank.both run022_ok run023_ok))) (Bank.both (Bank.both run024_ok run025_ok) (Bank.both run026_ok (Bank.both run027_ok run028_ok)))) (Bank.both (Bank.both (Bank.both run029_ok run030_ok) (Bank.both run031_ok (Bank.both run032_ok run033_ok))) (Bank.both (Bank.both run034_ok run035_ok) (Bank.both run036_ok (Bank.both run037_ok run038_ok)))))) (Bank.both (Bank.both (Bank.both (Bank.both (Bank.both run039_ok run040_ok) (Bank.both run041_ok (Bank.both run042_ok run043_ok))) (Bank.both (Bank.both run044_ok run045_ok) (Bank.both run046_ok (Bank.both run047_ok run048_ok)))) (Bank.both (Bank.both (Bank.both run049_ok run050_ok) (Bank.both run051_ok (Bank.both run052_ok run053_ok))) (Bank.both (Bank.both run054_ok run055_ok) (Bank.both run056_ok (Bank.both run057_ok run058_ok))))) (Bank.both (Bank.both (Bank.both (Bank.both run059_ok run060_ok) (Bank.both run061_ok (Bank.both run062_ok run063_ok))) (Bank.both (Bank.both run064_ok run065_ok) (Bank.both run066_ok (Bank.both run067_ok run068_ok)))) (Bank.both (Bank.both (Bank.both run069_ok run070_ok) (Bank.both run071_ok (Bank.both run072_ok run073_ok))) (Bank.both (Bank.both run074_ok run075_ok) (Bank.both run076_ok (Bank.both run077_ok run078_ok))))))

theorem kept_ok : kept.all (keepQ boxes kept params) = true :=
  Bank.both (Bank.both (Bank.both (Bank.both (Bank.both (Bank.both (Bank.both keep000_ok keep001_ok) (Bank.both keep002_ok keep003_ok)) (Bank.both (Bank.both keep004_ok keep005_ok) (Bank.both keep006_ok (Bank.both keep007_ok keep008_ok)))) (Bank.both (Bank.both (Bank.both keep009_ok keep010_ok) (Bank.both keep011_ok (Bank.both keep012_ok keep013_ok))) (Bank.both (Bank.both keep014_ok keep015_ok) (Bank.both keep016_ok (Bank.both keep017_ok keep018_ok))))) (Bank.both (Bank.both (Bank.both (Bank.both keep019_ok keep020_ok) (Bank.both keep021_ok (Bank.both keep022_ok keep023_ok))) (Bank.both (Bank.both keep024_ok keep025_ok) (Bank.both keep026_ok (Bank.both keep027_ok keep028_ok)))) (Bank.both (Bank.both (Bank.both keep029_ok keep030_ok) (Bank.both keep031_ok (Bank.both keep032_ok keep033_ok))) (Bank.both (Bank.both keep034_ok keep035_ok) (Bank.both keep036_ok (Bank.both keep037_ok keep038_ok)))))) (Bank.both (Bank.both (Bank.both (Bank.both (Bank.both keep039_ok keep040_ok) (Bank.both keep041_ok (Bank.both keep042_ok keep043_ok))) (Bank.both (Bank.both keep044_ok keep045_ok) (Bank.both keep046_ok (Bank.both keep047_ok keep048_ok)))) (Bank.both (Bank.both (Bank.both keep049_ok keep050_ok) (Bank.both keep051_ok (Bank.both keep052_ok keep053_ok))) (Bank.both (Bank.both keep054_ok keep055_ok) (Bank.both keep056_ok (Bank.both keep057_ok keep058_ok))))) (Bank.both (Bank.both (Bank.both (Bank.both keep059_ok keep060_ok) (Bank.both keep061_ok (Bank.both keep062_ok keep063_ok))) (Bank.both (Bank.both keep064_ok keep065_ok) (Bank.both keep066_ok (Bank.both keep067_ok keep068_ok)))) (Bank.both (Bank.both (Bank.both keep069_ok keep070_ok) (Bank.both keep071_ok (Bank.both keep072_ok keep073_ok))) (Bank.both (Bank.both keep074_ok keep075_ok) (Bank.both keep076_ok (Bank.both keep077_ok keep078_ok))))))) (Bank.both (Bank.both (Bank.both (Bank.both (Bank.both (Bank.both keep079_ok keep080_ok) (Bank.both keep081_ok keep082_ok)) (Bank.both (Bank.both keep083_ok keep084_ok) (Bank.both keep085_ok (Bank.both keep086_ok keep087_ok)))) (Bank.both (Bank.both (Bank.both keep088_ok keep089_ok) (Bank.both keep090_ok (Bank.both keep091_ok keep092_ok))) (Bank.both (Bank.both keep093_ok keep094_ok) (Bank.both keep095_ok (Bank.both keep096_ok keep097_ok))))) (Bank.both (Bank.both (Bank.both (Bank.both keep098_ok keep099_ok) (Bank.both keep100_ok (Bank.both keep101_ok keep102_ok))) (Bank.both (Bank.both keep103_ok keep104_ok) (Bank.both keep105_ok (Bank.both keep106_ok keep107_ok)))) (Bank.both (Bank.both (Bank.both keep108_ok keep109_ok) (Bank.both keep110_ok (Bank.both keep111_ok keep112_ok))) (Bank.both (Bank.both keep113_ok keep114_ok) (Bank.both keep115_ok (Bank.both keep116_ok keep117_ok)))))) (Bank.both (Bank.both (Bank.both (Bank.both (Bank.both keep118_ok keep119_ok) (Bank.both keep120_ok (Bank.both keep121_ok keep122_ok))) (Bank.both (Bank.both keep123_ok keep124_ok) (Bank.both keep125_ok (Bank.both keep126_ok keep127_ok)))) (Bank.both (Bank.both (Bank.both keep128_ok keep129_ok) (Bank.both keep130_ok (Bank.both keep131_ok keep132_ok))) (Bank.both (Bank.both keep133_ok keep134_ok) (Bank.both keep135_ok (Bank.both keep136_ok keep137_ok))))) (Bank.both (Bank.both (Bank.both (Bank.both keep138_ok keep139_ok) (Bank.both keep140_ok (Bank.both keep141_ok keep142_ok))) (Bank.both (Bank.both keep143_ok keep144_ok) (Bank.both keep145_ok (Bank.both keep146_ok keep147_ok)))) (Bank.both (Bank.both (Bank.both keep148_ok keep149_ok) (Bank.both keep150_ok (Bank.both keep151_ok keep152_ok))) (Bank.both (Bank.both keep153_ok keep154_ok) (Bank.both keep155_ok (Bank.both keep156_ok keep157_ok)))))))

theorem boxes_good : boxes.all good = true := shelf_good boxes_ok

/-- The boxes of all runs, as the row tests read them. -/
noncomputable def shelf : Shelf := boxes.shelf

/-- The kept sums of all labels, as the row tests read them. -/
noncomputable def rack : Rack := kept.rack

/-- **All 14743 boxes** pass `rowOK`. -/
theorem shelf_ok : shelf.ok params = true := shelf_sound boxes_ok

/-- **All 60000 kept sums** pass `keepOK`. -/
theorem rack_ok : rack.ok params shelf.read = true := rack_sound boxes_good kept_ok

end Domino.Motif.Bind.KeepStore
