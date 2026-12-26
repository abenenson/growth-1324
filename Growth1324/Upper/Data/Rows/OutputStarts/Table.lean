import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001

/-! The number of output records before each block, and the total: 32 bits each. The file has 392349 records
of 4 bytes in 192 chunks of 2048. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.Decode.OutputStarts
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
  chunk00106) (.leaf chunk00107))) (.node (.node (.leaf chunk00108) (.leaf chunk00109)) (.node (.leaf
  chunk00110) (.leaf chunk00111))))) (.node (.node (.node (.node (.leaf chunk00112) (.leaf chunk00113)) (.node
  (.leaf chunk00114) (.leaf chunk00115))) (.node (.node (.leaf chunk00116) (.leaf chunk00117)) (.node (.leaf
  chunk00118) (.leaf chunk00119)))) (.node (.node (.node (.leaf chunk00120) (.leaf chunk00121)) (.node (.leaf
  chunk00122) (.leaf chunk00123))) (.node (.node (.leaf chunk00124) (.leaf chunk00125)) (.node (.leaf
  chunk00126) (.leaf chunk00127))))))

/-- The group of chunks starting at 128. -/
noncomputable def branch002 : Tab ℕ :=
  .node (.node (.node (.node (.node (.node (.leaf chunk00128) (.leaf chunk00129)) (.node (.leaf chunk00130)
  (.leaf chunk00131))) (.node (.node (.leaf chunk00132) (.leaf chunk00133)) (.node (.leaf chunk00134) (.leaf
  chunk00135)))) (.node (.node (.node (.leaf chunk00136) (.leaf chunk00137)) (.node (.leaf chunk00138) (.leaf
  chunk00139))) (.node (.node (.leaf chunk00140) (.leaf chunk00141)) (.node (.leaf chunk00142) (.leaf
  chunk00143))))) (.node (.node (.node (.node (.leaf chunk00144) (.leaf chunk00145)) (.node (.leaf chunk00146)
  (.leaf chunk00147))) (.node (.node (.leaf chunk00148) (.leaf chunk00149)) (.node (.leaf chunk00150) (.leaf
  chunk00151)))) (.node (.node (.node (.leaf chunk00152) (.leaf chunk00153)) (.node (.leaf chunk00154) (.leaf
  chunk00155))) (.node (.node (.leaf chunk00156) (.leaf chunk00157)) (.node (.leaf chunk00158) (.leaf
  chunk00159)))))) (.node (.node (.node (.node (.node (.leaf chunk00160) (.leaf chunk00161)) (.node (.leaf
  chunk00162) (.leaf chunk00163))) (.node (.node (.leaf chunk00164) (.leaf chunk00165)) (.node (.leaf
  chunk00166) (.leaf chunk00167)))) (.node (.node (.node (.leaf chunk00168) (.leaf chunk00169)) (.node (.leaf
  chunk00170) (.leaf chunk00171))) (.node (.node (.leaf chunk00172) (.leaf chunk00173)) (.node (.leaf
  chunk00174) (.leaf chunk00175))))) (.node (.node (.node (.node (.leaf chunk00176) (.leaf chunk00177)) (.node
  (.leaf chunk00178) (.leaf chunk00179))) (.node (.node (.leaf chunk00180) (.leaf chunk00181)) (.node (.leaf
  chunk00182) (.leaf chunk00183)))) (.node (.node (.node (.leaf chunk00184) (.leaf chunk00185)) (.node (.leaf
  chunk00186) (.leaf chunk00187))) (.node (.node (.leaf chunk00188) (.leaf chunk00189)) (.node (.leaf
  chunk00190) (.leaf chunk00191))))))

/-- The chunks in a tree of height 8. -/
noncomputable def tree : Tab ℕ :=
  .node (.node branch000 branch001) (.node branch002 (.leaf 0))

/-- The indexed records in their original order. -/
noncomputable def file : Decode.File := PacketJoin.fileOf 392349 2048 8 tree

end Growth1324.Upper.Data.Decode.OutputStarts
