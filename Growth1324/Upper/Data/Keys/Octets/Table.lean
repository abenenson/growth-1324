import Growth1324.Upper.Check.Walks.TableTree
import Growth1324.Upper.Data.Keys.Octets.Part000
import Growth1324.Upper.Data.Keys.Octets.Part001
import Growth1324.Upper.Data.Keys.Octets.Part002
import Growth1324.Upper.Data.Keys.Octets.Part003
import Growth1324.Upper.Data.Keys.Octets.Part004
import Growth1324.Upper.Data.Keys.Octets.Part005
import Growth1324.Upper.Data.Keys.Octets.Part006
import Growth1324.Upper.Data.Keys.Octets.Part007
import Growth1324.Upper.Data.Keys.Octets.Part008
import Growth1324.Upper.Data.Keys.Octets.Part009
import Growth1324.Upper.Data.Keys.Octets.Part010
import Growth1324.Upper.Data.Keys.Octets.Part011
import Growth1324.Upper.Data.Keys.Octets.Part012
import Growth1324.Upper.Data.Keys.Octets.Part013
import Growth1324.Upper.Data.Keys.Octets.Part014
import Growth1324.Upper.Data.Keys.Octets.Part015
import Growth1324.Upper.Data.Keys.Octets.Part016
import Growth1324.Upper.Data.Keys.Octets.Part017
import Growth1324.Upper.Data.Keys.Octets.Part018
import Growth1324.Upper.Data.Keys.Octets.Part019
import Growth1324.Upper.Data.Keys.Octets.Part020
import Growth1324.Upper.Data.Keys.Octets.Part021
import Growth1324.Upper.Data.Keys.Octets.Part022
import Growth1324.Upper.Data.Keys.Octets.Part023
import Growth1324.Upper.Data.Keys.Octets.Part024
import Growth1324.Upper.Data.Keys.Octets.Part025
import Growth1324.Upper.Data.Keys.Octets.Part026
import Growth1324.Upper.Data.Keys.Octets.Part027
import Growth1324.Upper.Data.Keys.Octets.Part028
import Growth1324.Upper.Data.Keys.Octets.Part029
import Growth1324.Upper.Data.Keys.Octets.Part030
import Growth1324.Upper.Data.Keys.Octets.Part031
import Growth1324.Upper.Data.Keys.Octets.Part032
import Growth1324.Upper.Data.Keys.Octets.Part033
import Growth1324.Upper.Data.Keys.Octets.Part034
import Growth1324.Upper.Data.Keys.Octets.Part035
import Growth1324.Upper.Data.Keys.Octets.Part036
import Growth1324.Upper.Data.Keys.Octets.Part037
import Growth1324.Upper.Data.Keys.Octets.Part038
import Growth1324.Upper.Data.Keys.Octets.Part039
import Growth1324.Upper.Data.Keys.Octets.Part040
import Growth1324.Upper.Data.Keys.Octets.Part041
import Growth1324.Upper.Data.Keys.Octets.Part042
import Growth1324.Upper.Data.Keys.Octets.Part043
import Growth1324.Upper.Data.Keys.Octets.Part044
import Growth1324.Upper.Data.Keys.Octets.Part045
import Growth1324.Upper.Data.Keys.Octets.Part046
import Growth1324.Upper.Data.Keys.Octets.Part047
import Growth1324.Upper.Data.Keys.Octets.Part048
import Growth1324.Upper.Data.Keys.Octets.Part049
import Growth1324.Upper.Data.Keys.Octets.Part050
import Growth1324.Upper.Data.Keys.Octets.Part051
import Growth1324.Upper.Data.Keys.Octets.Part052
import Growth1324.Upper.Data.Keys.Octets.Part053
import Growth1324.Upper.Data.Keys.Octets.Part054
import Growth1324.Upper.Data.Keys.Octets.Part055
import Growth1324.Upper.Data.Keys.Octets.Part056
import Growth1324.Upper.Data.Keys.Octets.Part057
import Growth1324.Upper.Data.Keys.Octets.Part058
import Growth1324.Upper.Data.Keys.Octets.Part059
import Growth1324.Upper.Data.Keys.Octets.Part060
import Growth1324.Upper.Data.Keys.Octets.Part061
import Growth1324.Upper.Data.Keys.Octets.Part062

/-! Eight blocks and eight masks for each octet of keys. Height 19, 61196 addresses. -/
set_option autoImplicit false
namespace J7
open PayTab.Tab (leaf node)

noncomputable def oct : PayTab.Tab Nat :=
(node (node (node (node (node (node Oct.P0H13
Oct.P1H13)
(node Oct.P2H13
Oct.P3H13))
(node (node Oct.P4H13
Oct.P5H13)
(node Oct.P6H13
Oct.P7H13)))
(node (node (node Oct.P8H13
Oct.P9H13)
(node Oct.P10H13
Oct.P11H13))
(node (node Oct.P12H13
Oct.P13H13)
(node Oct.P14H13
Oct.P15H13))))
(node (node (node (node Oct.P16H13
Oct.P17H13)
(node Oct.P18H13
Oct.P19H13))
(node (node Oct.P20H13
Oct.P21H13)
(node Oct.P22H13
Oct.P23H13)))
(node (node (node Oct.P24H13
Oct.P25H13)
(node Oct.P26H13
Oct.P27H13))
(node (node Oct.P28H13
Oct.P29H13)
(node Oct.P30H13
Oct.P31H13)))))
(node (node (node (node (node Oct.P32H13
Oct.P33H13)
(node Oct.P34H13
Oct.P35H13))
(node (node Oct.P36H13
Oct.P37H13)
(node Oct.P38H13
Oct.P39H13)))
(node (node (node Oct.P40H13
Oct.P41H13)
(node Oct.P42H13
Oct.P43H13))
(node (node Oct.P44H13
Oct.P45H13)
(node Oct.P46H13
Oct.P47H13))))
(node (node (node (node Oct.P48H13
Oct.P49H13)
(node Oct.P50H13
Oct.P51H13))
(node (node Oct.P52H13
Oct.P53H13)
(node Oct.P54H13
Oct.P55H13)))
(node (node (node Oct.P56H13
Oct.P57H13)
(node Oct.P58H13
Oct.P59H13))
(node (node Oct.P60H13
Oct.P61H13)
Oct.P31H14)))))

end J7
