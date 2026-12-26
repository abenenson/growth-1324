import Growth1324.Upper.Data.Sites.Basis.Columns
import Growth1324.Upper.Check.Payments.Columns.ColumnPremise
import Growth1324.Upper.Check.Production.TableReaders

/-! The real thin columns with their sizes, the reserve weights, and one stored major column as a
bank of its own. -/
namespace PriceBasis
open PayPack Tables

noncomputable def reserve : TableCodec.Bank :=
  ⟨64,131072,2688,9223372036854775808,0,.leaf reservePart0⟩

/-- Fields 6,432,868 to 6,449,663 of the whole major table: reserve 7, output 47, all sites. -/
noncomputable def major : TableCodec.Bank :=
  ⟨104,16796,16796,10141204801825835211973625643008,0,.leaf majorColumn⟩

/-- The largest absolute entry of each feature column. -/
def sizes : List ℤ :=
  [1099511627776,556410450713,238365852622,74778475974,49872289356,48800207104,52058101827,
   33626873470,15961550391,33935033387,8241063997,15901526717,4594139552,7524623158,7708878221,
   5451668019,3457313293,3857213769,1786414312,1290247698,1099511627776,1099511627776,
   1099511627776,1099511627776,1099511627776,1099511627776]

def size (j : Fin 26) : ℤ := sizes.getD j.val 0

noncomputable def thinWords : List ℕ :=
  [phiThin0,phiThin1,phiThin2,phiThin3,phiThin4,phiThin5,phiThin6,phiThin7,phiThin8,phiThin9,
   phiThin10,phiThin11,phiThin12,phiThin13,phiThin14,phiThin15,phiThin16,phiThin17,phiThin18,
   phiThin19,phiThin20,phiThin21,phiThin22,phiThin23,phiThin24,phiThin25]

noncomputable def phiThin : Row := fun j => (Int.ofNat (thinWords.getD j.val 0),size j)

noncomputable def ones : ℤ := Int.ofNat thinOnes

/-- The weights of reserve 7 and output 47. -/
noncomputable def weights : FreeRound.Vec := TableCodec.embed reserve (7*(8*47+7))

/-- The stored entries of that column. -/
noncomputable def entry (i : Fin 16796) : ℤ := major.int i.val

/-- The word that the stored entries must build, from the thin columns alone, and its size. -/
noncomputable def target : Cell :=
  ((mix ones offset phiThin weights).1 + 2^100*ones,879668760601255196229632)

end PriceBasis
