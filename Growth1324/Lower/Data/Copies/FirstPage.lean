module

public import Growth1324.Lower.Finite.Copies.Stored.StoredCopies
meta import Growth1324.Shared.TableCommands

/-! # One real page of stored copies

The words are read from checked bytes: the menu of the 2,400
sources with the raised seed budget, the last 512 paid rows, six rows of the other kinds, and the last 4,096
paid rows for the price of distinct labels. The bank has the 281 cut lists of all paid rows. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.Ticks.Real
open Rule (rawKey)

noncomputable def marksWord : ℕ := rawNat% "raw/ticks-marks.bin" 9600
noncomputable def pageWord : ℕ := rawNat% "raw/ticks-page.bin" 2048
noncomputable def restWord : ℕ := rawNat% "raw/ticks-rest.bin" 24
noncomputable def sampleWord : ℕ := rawNat% "raw/ticks-sample.bin" 16384

/-- Each different cut list once. -/
noncomputable def bank : Bank :=
  .two (.two (.two (.two (.two (.two (.two (.two (.two (.one [] []) (.one [4,8,10] [4,9,12])) (.one [8,9,8]
  [8,10,9])) (.two (.one [2,2] [2,3]) (.one [4,7] [4,8]))) (.two (.two (.one [3,2] [3,2]) (.one [3,2,1,7]
  [3,2,1,10])) (.two (.one [1,8,7] [1,9,8]) (.one [11,10,12] [11,10,14])))) (.two (.two (.two (.two (.one
  [7,8] [7,9]) (.one [15,14,13] [15,14,13])) (.one [10,10] [10,11])) (.two (.one [2,1,9] [2,1,11]) (.one
  [12,13] [12,14]))) (.two (.two (.one [8,8] [8,9]) (.one [9,12] [9,13])) (.two (.one [5,4] [5,4]) (.one
  [15,14] [15,14]))))) (.two (.two (.two (.two (.two (.one [8,7] [8,7]) (.one [8,14,13] [8,15,14])) (.one
  [9,11] [9,12])) (.two (.one [1,10] [1,11]) (.one [14] [14]))) (.two (.two (.one [10,9] [10,9]) (.one
  [10,9,9] [10,9,11])) (.two (.one [1,2,1] [1,3,2]) (.one [6,14] [6,15])))) (.two (.two (.two (.two (.one
  [6,5] [6,5]) (.one [1,14,13] [1,15,14])) (.one [8,7,10] [8,7,12])) (.two (.one [7,6,8] [7,6,10]) (.one
  [8,9,11] [8,10,13]))) (.two (.two (.one [2,1,1] [2,1,3]) (.one [13,12,11] [13,12,11])) (.two (.one
  [6,9,8,7] [6,10,9,8]) (.one [4,6,9] [4,7,11])))))) (.two (.two (.two (.two (.two (.two (.one [5] [5])
  (.one [6,12,11] [6,13,12])) (.one [5,11] [5,12])) (.two (.one [3,6] [3,7]) (.one [3,12] [3,13]))) (.two
  (.two (.one [10] [10]) (.one [1,11,10] [1,12,11])) (.two (.one [1,8,9] [1,9,11]) (.one [11,13,12]
  [11,14,13])))) (.two (.two (.two (.two (.one [6,7] [6,8]) (.one [1,10,12] [1,11,14])) (.one [6,7,10]
  [6,8,12])) (.two (.one [7,8,9] [7,9,11]) (.one [3,13] [3,14]))) (.two (.two (.one [1,4] [1,5]) (.one
  [7,12] [7,13])) (.two (.one [5,9,8,7] [5,10,9,8]) (.one [2,13] [2,14]))))) (.two (.two (.two (.two (.two
  (.one [1,7] [1,8]) (.one [10,14,13] [10,15,14])) (.one [4,3,2,1] [4,3,2,1])) (.two (.one [6,10] [6,11])
  (.one [11,13] [11,14]))) (.two (.two (.one [6,7,8] [6,8,10]) (.one [1,12] [1,13])) (.two (.one [3,10]
  [3,11]) (.one [10,14] [10,15])))) (.two (.two (.two (.one [5,7] [5,8]) (.one [7,11,10] [7,12,11])) (.two
  (.one [8,7,9] [8,7,11]) (.one [8,11,12] [8,12,14]))) (.two (.two (.one [5,7,6] [5,8,7]) (.one [1,6,11]
  [1,7,13])) (.two (.one [9,8,7,8] [9,8,7,11]) (.one [4,7,9] [4,8,11]))))))) (.two (.two (.two (.two (.two
  (.two (.two (.one [1] [1]) (.one [4,12,11] [4,13,12])) (.one [1,11] [1,12])) (.two (.one [2,9] [2,10])
  (.one [7,8,11] [7,9,13]))) (.two (.two (.one [3,8] [3,9]) (.one [3,2,1,8] [3,2,1,11])) (.two (.one [1,7,9]
  [1,8,11]) (.one [10,13,12] [10,14,13])))) (.two (.two (.two (.two (.one [7,6] [7,6]) (.one [1,9,11]
  [1,10,13])) (.one [9,8,10] [9,8,12])) (.two (.one [9,9] [9,10]) (.one [8,13] [8,14]))) (.two (.two (.one
  [3,2,1] [3,2,1]) (.one [11,12] [11,13])) (.two (.one [4,4] [4,5]) (.one [2,11] [2,12]))))) (.two (.two
  (.two (.two (.two (.one [9] [9]) (.one [12,11,13] [12,11,15])) (.one [10,11] [10,12])) (.two (.one [9,10]
  [9,11]) (.one [6,13] [6,14]))) (.two (.two (.one [10,9,8] [10,9,8]) (.one [3,11] [3,12])) (.two (.one
  [3,4] [3,5]) (.one [8,14] [8,15])))) (.two (.two (.two (.one [9,8,7] [9,8,7]) (.one [7,8,10] [7,9,12]))
  (.two (.one [6,8,9] [6,9,11]) (.one [8,10,11] [8,11,13]))) (.two (.two (.one [5,7,8] [5,8,10]) (.one
  [1,5,7] [1,6,9])) (.two (.one [6,7,9] [6,8,11]) (.one [4,6,11] [4,7,13])))))) (.two (.two (.two (.two
  (.two (.two (.one [8] [8]) (.one [7,13,12] [7,14,13])) (.one [7,11] [7,12])) (.two (.one [11] [11]) (.one
  [11,10,10] [11,10,12]))) (.two (.two (.one [7,9] [7,10]) (.one [8,11,10] [8,12,11])) (.two (.one [9,8,8]
  [9,8,10]) (.one [1,14] [1,15])))) (.two (.two (.two (.two (.one [1,6] [1,7]) (.one [1,11,12] [1,12,14]))
  (.one [6,9,10] [6,10,12])) (.two (.one [9,8,9] [9,8,11]) (.one [9,8,11] [9,8,13]))) (.two (.two (.one
  [4,8] [4,9]) (.one [11,10,11] [11,10,13])) (.two (.one [7,6,7] [7,6,9]) (.one [4,6,7] [4,7,9]))))) (.two
  (.two (.two (.two (.two (.one [9,8] [9,8]) (.one [13,12,13] [13,12,15])) (.one [10,9,10] [10,9,12])) (.two
  (.one [2,1,7] [2,1,9]) (.one [7,13] [7,14]))) (.two (.two (.one [8,7,8] [8,7,10]) (.one [6,12] [6,13]))
  (.two (.one [1,1,7] [1,2,9]) (.one [12,14] [12,15])))) (.two (.two (.two (.one [2,6] [2,7]) (.one
  [3,2,1,6] [3,2,1,9])) (.two (.one [1,6,8] [1,7,10]) (.one [10,9,12] [10,9,14]))) (.two (.two (.one [1,2]
  [1,3]) (.one [9,10,11] [9,11,13])) (.two (.one [11,10,9,8] [11,10,9,8]) (.one [4,7,11] [4,8,13]))))))))
  (.two (.two (.two (.two (.two (.two (.two (.two (.one [7] [7]) (.one [4,11,10] [4,12,11])) (.one [2,4]
  [2,5])) (.two (.one [2,5] [2,6]) (.one [4,12] [4,13]))) (.two (.two (.one [4,3] [4,3]) (.one [1,9,10]
  [1,10,12])) (.two (.one [1,7,8] [1,8,10]) (.one [10,11,12] [10,12,14])))) (.two (.two (.two (.two (.one
  [5,6] [5,7]) (.one [1,7,12] [1,8,14])) (.one [1,1,10] [1,2,12])) (.two (.one [11,10,9] [11,10,9]) (.one
  [2,1,12] [2,1,14]))) (.two (.two (.one [5,9] [5,10]) (.one [10,12] [10,13])) (.two (.one [4,10] [4,11])
  (.one [2,10] [2,11]))))) (.two (.two (.two (.two (.two (.one [3] [3]) (.one [11,10,13] [11,10,15])) (.one
  [12,11] [12,11])) (.two (.one [8,10] [8,11]) (.one [1,13] [1,14]))) (.two (.two (.one [6,9] [6,10]) (.one
  [1,3] [1,4])) (.two (.one [1,1,8] [1,2,10]) (.one [7,14] [7,15])))) (.two (.two (.two (.one [5,5] [5,6])
  (.one [1,6,10] [1,7,12])) (.two (.one [8,7,6] [8,7,6]) (.one [8,9,12] [8,10,14]))) (.two (.two (.one
  [5,8,7] [5,9,8]) (.one [1,6,5] [1,7,6])) (.two (.one [6,8,7,8] [6,9,8,11]) (.one [4,6,10] [4,7,12]))))))
  (.two (.two (.two (.two (.two (.two (.one [2] [2]) (.one [7,12,11] [7,13,12])) (.one [6,11] [6,12])) (.two
  (.one [3,7] [3,8]) (.one [8,12,11] [8,13,12]))) (.two (.two (.one [1,9] [1,10]) (.one [8,9,10] [8,10,12]))
  (.two (.one [1,10,9] [1,11,10]) (.one [14,13,12] [14,13,12])))) (.two (.two (.two (.two (.one [6,8] [6,9])
  (.one [1,12,11] [1,13,12])) (.one [6,8,10] [6,9,12])) (.two (.one [7,10,9] [7,11,10]) (.one [4,13]
  [4,14]))) (.two (.two (.one [4,5] [4,6]) (.one [10,9,11] [10,9,13])) (.two (.one [5,8,7,8] [5,9,8,11])
  (.one [3,14] [3,15]))))) (.two (.two (.two (.two (.two (.one [1,8] [1,9]) (.one [11,14,13] [11,15,14]))
  (.one [2,1,10] [2,1,12])) (.two (.one [2,1,6] [2,1,8]) (.one [14,13] [14,13]))) (.two (.two (.one [6,9,8]
  [6,10,9]) (.one [13,12] [13,12])) (.two (.one [1,1,6] [1,2,8]) (.one [11,14] [11,15])))) (.two (.two (.two
  (.one [5,8] [5,9]) (.one [1,7,10] [1,8,12])) (.two (.one [1,6,7] [1,7,9]) (.one [8,13,12] [8,14,13])))
  (.two (.two (.one [5,6,6] [5,7,8]) (.one [2,1,11] [2,1,13])) (.two (.one [8,7,9,8] [8,7,11,10]) (.one
  [4,7,10] [4,8,12]))))))) (.two (.two (.two (.two (.two (.two (.two (.one [6] [6]) (.one [5,14] [5,15]))
  (.one [12] [12])) (.two (.one [2,3] [2,4]) (.one [7,9,11] [7,10,13]))) (.two (.two (.one [3,3] [3,4])
  (.one [3,2,1,9] [3,2,1,12])) (.two (.one [1,9,8] [1,10,9]) (.one [12,11,12] [12,11,14])))) (.two (.two
  (.two (.two (.one [6,6] [6,7]) (.one [1,10,11] [1,11,13])) (.one [7,6,10] [7,6,12])) (.two (.one [5,10]
  [5,11]) (.one [5,13] [5,14]))) (.two (.two (.one [10,9,8,7] [10,9,8,7]) (.one [5,12] [5,13])) (.two (.one
  [4,6] [4,7]) (.one [2,12] [2,13]))))) (.two (.two (.two (.two (.two (.one [2,1] [2,1]) (.one [2,14]
  [2,15])) (.one [12,11,10] [12,11,10])) (.two (.one [11,10] [11,10]) (.one [9,13] [9,14]))) (.two (.two
  (.one [6,8,7] [6,9,8]) (.one [13] [13])) (.two (.one [3,9] [3,10]) (.one [9,14] [9,15])))) (.two (.two
  (.two (.one [1,1] [1,2]) (.one [7,9,10] [7,10,12])) (.two (.one [1,7,6] [1,8,7]) (.one [8,10,12]
  [8,11,14]))) (.two (.two (.one [5,9,8] [5,10,9]) (.one [2,1,5] [2,1,7])) (.two (.one [6,10,9] [6,11,10])
  (.one [4,7,8] [4,8,10])))))) (.two (.two (.two (.two (.two (.two (.one [4] [4]) (.one [7,14,13]
  [7,15,14])) (.one [8,11] [8,12])) (.two (.one [7,10] [7,11]) (.one [11,11] [11,12]))) (.two (.two (.one
  [8,9] [8,10]) (.one [4,11] [4,12])) (.two (.one [1,1,9] [1,2,11]) (.one [4,14] [4,15])))) (.two (.two
  (.two (.two (.one [1,5] [1,6]) (.one [1,13,12] [1,14,13])) (.one [6,11,10] [6,12,11])) (.two (.one
  [8,10,9] [8,11,10]) (.one [9,8,12] [9,8,14]))) (.two (.two (.one [4,9] [4,10]) (.one [10,12,11]
  [10,13,12])) (.two (.one [7,6,9] [7,6,11]) (.one [4,6,8] [4,7,10]))))) (.two (.two (.two (.two (.two (.one
  [7,7] [7,8]) (.one [12,14,13] [12,15,14])) (.one [9,11,10] [9,12,11])) (.two (.one [2,1,8] [2,1,10]) (.one
  [10,13] [10,14]))) (.two (.two (.one [7,9,8] [7,10,9]) (.one [8,12] [8,13])) (.two (.one [3,5] [3,6])
  (.one [13,14] [13,15])))) (.two (.two (.two (.one [2,8] [2,9]) (.one [1,8,10] [1,9,12])) (.two (.one
  [1,6,9] [1,7,11]) (.one [9,10,12] [9,11,14]))) (.two (.two (.one [2,7] [2,8]) (.one [9,12,11] [9,13,12]))
  (.two (.one [9,9,8] [9,10,8]) (.one [4,8,9] [4,9,11]))))))))

/-- The two labels with a source that stay unpaid. -/
def skips : List ℕ := [rawKey [0,0,2,3,4,5,6,7,8,9,10,11,13],rawKey [0,1,2,3,4,5,6,7,8,9,10,11,13]]

/-- The menu of the sources. Its length is known without reading the word. -/
noncomputable def ps : List (Checker.Direct.Code × Checker.Mark) := marksOf marksWord 2400

noncomputable def frame : Frame := ⟨sourceAt marksWord 2400,bank.get,skips⟩

end Domino.Motif.Bind.Ticks.Real
