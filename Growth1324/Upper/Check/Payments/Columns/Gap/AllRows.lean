import Growth1324.Upper.Data.Facts.Payments.GapRows.Part000
import Growth1324.Upper.Data.Facts.Payments.GapRows.Part001
import Growth1324.Upper.Data.Facts.Payments.GapRows.Part002
import Growth1324.Upper.Data.Facts.Payments.GapRows.Part003
import Growth1324.Upper.Data.Facts.Payments.GapRows.Part004
import Growth1324.Upper.Data.Facts.Payments.GapRows.Part005
import Growth1324.Upper.Data.Facts.Payments.GapRows.Part006
import Growth1324.Upper.Data.Facts.Payments.GapRows.Part007
import Growth1324.Upper.Data.Facts.Payments.GapRows.Part008
import Growth1324.Upper.Data.Facts.Payments.GapRows.Part009
import Growth1324.Upper.Data.Facts.Payments.GapRows.Part010
import Growth1324.Upper.Data.Facts.Payments.GapRows.Part011
import Growth1324.Upper.Data.Facts.Payments.GapRows.Part012
import Growth1324.Upper.Data.Facts.Payments.GapRows.Part013
import Growth1324.Upper.Data.Facts.Payments.GapRows.Part014
import Growth1324.Upper.Data.Facts.Payments.GapRows.Part015
import Growth1324.Upper.Data.Facts.Payments.GapRows.Part016

/-! The free-gap rows of all 16,796 sites. -/

namespace GapColumns

/-- Every stored row is the free gap of its site, and no entry is above the size of its
column. -/
theorem all_sites : Real 0 16796 :=
  part0.append <|
  part1.append <|
  part2.append <|
  part3.append <|
  part4.append <|
  part5.append <|
  part6.append <|
  part7.append <|
  part8.append <|
  part9.append <|
  part10.append <|
  part11.append <|
  part12.append <|
  part13.append <|
  part14.append <|
  part15.append <|
  part16

end GapColumns
