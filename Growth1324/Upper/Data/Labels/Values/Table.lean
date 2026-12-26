import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Labels.Values.Part001

/-! Label vectors from label 1 on, 26 signed numbers of 64 bits. The file has 6918 records of 208 bytes in 109
chunks of 64. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.Decode.Labels
open PayTab (Tab)

/-- The group of chunks starting at 0. -/
noncomputable def branch000 : Tab ℕ :=
  .node (.node (.node (.node (.node (.node (.leaf chunk00000) (.leaf chunk00001)) (.node (.leaf chunk00002)
  (.leaf chunk00003))) (.node (.node (.leaf chunk00004) (.leaf chunk00005)) (.node (.leaf chunk00006) (.leaf
  chunk00007)))) (.node (.node (.node (.leaf chunk00008) (.leaf chunk00009)) (.node (.leaf chunk00010) (.leaf
  chunk00011))) (.node (.node (.leaf chunk00012) (.leaf chunk00013)) (.node (.leaf chunk00014) (.leaf
  chunk00015))))) (.node (.node (.node (.node (.leaf chunk00016) (.leaf chunk00017)) (.node (.leaf chunk00018)
  (.leaf chunk00019))) (.node (.node (.leaf chunk00020) (.leaf chunk00021)) (.node (.leaf chunk00022) (.leaf
  chunk00023)))) (.node (.node (.node (.leaf chunk00024) (.leaf chunk00025)) (.node (.leaf chunk00026) (.leaf
  chunk00027))) (.node (.node (.leaf chunk00028) (.leaf chunk00029)) (.node (.leaf chunk00030) (.leaf
  chunk00031)))))) (.node (.node (.node (.node (.node (.leaf chunk00032) (.leaf chunk00033)) (.node (.leaf
  chunk00034) (.leaf chunk00035))) (.node (.node (.leaf chunk00036) (.leaf chunk00037)) (.node (.leaf
  chunk00038) (.leaf chunk00039)))) (.node (.node (.node (.leaf chunk00040) (.leaf chunk00041)) (.node (.leaf
  chunk00042) (.leaf chunk00043))) (.node (.node (.leaf chunk00044) (.leaf chunk00045)) (.node (.leaf
  chunk00046) (.leaf chunk00047))))) (.node (.node (.node (.node (.leaf chunk00048) (.leaf chunk00049)) (.node
  (.leaf chunk00050) (.leaf chunk00051))) (.node (.node (.leaf chunk00052) (.leaf chunk00053)) (.node (.leaf
  chunk00054) (.leaf chunk00055)))) (.node (.node (.node (.leaf chunk00056) (.leaf chunk00057)) (.node (.leaf
  chunk00058) (.leaf chunk00059))) (.node (.node (.leaf chunk00060) (.leaf chunk00061)) (.node (.leaf
  chunk00062) (.leaf chunk00063))))))

/-- The group of chunks starting at 64. -/
noncomputable def branch001 : Tab ℕ :=
  .node (.node (.node (.node (.node (.node (.leaf chunk00064) (.leaf chunk00065)) (.node (.leaf chunk00066)
  (.leaf chunk00067))) (.node (.node (.leaf chunk00068) (.leaf chunk00069)) (.node (.leaf chunk00070) (.leaf
  chunk00071)))) (.node (.node (.node (.leaf chunk00072) (.leaf chunk00073)) (.node (.leaf chunk00074) (.leaf
  chunk00075))) (.node (.node (.leaf chunk00076) (.leaf chunk00077)) (.node (.leaf chunk00078) (.leaf
  chunk00079))))) (.node (.node (.node (.node (.leaf chunk00080) (.leaf chunk00081)) (.node (.leaf chunk00082)
  (.leaf chunk00083))) (.node (.node (.leaf chunk00084) (.leaf chunk00085)) (.node (.leaf chunk00086) (.leaf
  chunk00087)))) (.node (.node (.node (.leaf chunk00088) (.leaf chunk00089)) (.node (.leaf chunk00090) (.leaf
  chunk00091))) (.node (.node (.leaf chunk00092) (.leaf chunk00093)) (.node (.leaf chunk00094) (.leaf
  chunk00095)))))) (.node (.node (.node (.node (.node (.leaf chunk00096) (.leaf chunk00097)) (.node (.leaf
  chunk00098) (.leaf chunk00099))) (.node (.node (.leaf chunk00100) (.leaf chunk00101)) (.node (.leaf
  chunk00102) (.leaf chunk00103)))) (.node (.node (.node (.leaf chunk00104) (.leaf chunk00105)) (.node (.leaf
  chunk00106) (.leaf chunk00107))) (.node (.node (.leaf chunk00108) (.node (.leaf 0) (.leaf 0))) (.leaf 0))))
  (.leaf 0))

/-- The chunks in a tree of height 7. -/
noncomputable def tree : Tab ℕ :=
  .node branch000 branch001

/-- The indexed records in their original order. -/
noncomputable def file : Decode.File := PacketJoin.fileOf 6918 64 7 tree

end Growth1324.Upper.Data.Decode.Labels
