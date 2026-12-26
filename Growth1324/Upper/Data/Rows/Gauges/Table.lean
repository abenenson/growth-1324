import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.Gauges.Part002

/-! The gauge of each block, one signed number of 64 bits. The file has 392348 records of 8 bytes in 384
chunks of 1024. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.Decode.Gauges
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

/-- The group of chunks starting at 192. -/
noncomputable def branch003 : Tab ℕ :=
  .node (.node (.node (.node (.node (.node (.leaf chunk00192) (.leaf chunk00193)) (.node (.leaf chunk00194)
  (.leaf chunk00195))) (.node (.node (.leaf chunk00196) (.leaf chunk00197)) (.node (.leaf chunk00198) (.leaf
  chunk00199)))) (.node (.node (.node (.leaf chunk00200) (.leaf chunk00201)) (.node (.leaf chunk00202) (.leaf
  chunk00203))) (.node (.node (.leaf chunk00204) (.leaf chunk00205)) (.node (.leaf chunk00206) (.leaf
  chunk00207))))) (.node (.node (.node (.node (.leaf chunk00208) (.leaf chunk00209)) (.node (.leaf chunk00210)
  (.leaf chunk00211))) (.node (.node (.leaf chunk00212) (.leaf chunk00213)) (.node (.leaf chunk00214) (.leaf
  chunk00215)))) (.node (.node (.node (.leaf chunk00216) (.leaf chunk00217)) (.node (.leaf chunk00218) (.leaf
  chunk00219))) (.node (.node (.leaf chunk00220) (.leaf chunk00221)) (.node (.leaf chunk00222) (.leaf
  chunk00223)))))) (.node (.node (.node (.node (.node (.leaf chunk00224) (.leaf chunk00225)) (.node (.leaf
  chunk00226) (.leaf chunk00227))) (.node (.node (.leaf chunk00228) (.leaf chunk00229)) (.node (.leaf
  chunk00230) (.leaf chunk00231)))) (.node (.node (.node (.leaf chunk00232) (.leaf chunk00233)) (.node (.leaf
  chunk00234) (.leaf chunk00235))) (.node (.node (.leaf chunk00236) (.leaf chunk00237)) (.node (.leaf
  chunk00238) (.leaf chunk00239))))) (.node (.node (.node (.node (.leaf chunk00240) (.leaf chunk00241)) (.node
  (.leaf chunk00242) (.leaf chunk00243))) (.node (.node (.leaf chunk00244) (.leaf chunk00245)) (.node (.leaf
  chunk00246) (.leaf chunk00247)))) (.node (.node (.node (.leaf chunk00248) (.leaf chunk00249)) (.node (.leaf
  chunk00250) (.leaf chunk00251))) (.node (.node (.leaf chunk00252) (.leaf chunk00253)) (.node (.leaf
  chunk00254) (.leaf chunk00255))))))

/-- The group of chunks starting at 256. -/
noncomputable def branch004 : Tab ℕ :=
  .node (.node (.node (.node (.node (.node (.leaf chunk00256) (.leaf chunk00257)) (.node (.leaf chunk00258)
  (.leaf chunk00259))) (.node (.node (.leaf chunk00260) (.leaf chunk00261)) (.node (.leaf chunk00262) (.leaf
  chunk00263)))) (.node (.node (.node (.leaf chunk00264) (.leaf chunk00265)) (.node (.leaf chunk00266) (.leaf
  chunk00267))) (.node (.node (.leaf chunk00268) (.leaf chunk00269)) (.node (.leaf chunk00270) (.leaf
  chunk00271))))) (.node (.node (.node (.node (.leaf chunk00272) (.leaf chunk00273)) (.node (.leaf chunk00274)
  (.leaf chunk00275))) (.node (.node (.leaf chunk00276) (.leaf chunk00277)) (.node (.leaf chunk00278) (.leaf
  chunk00279)))) (.node (.node (.node (.leaf chunk00280) (.leaf chunk00281)) (.node (.leaf chunk00282) (.leaf
  chunk00283))) (.node (.node (.leaf chunk00284) (.leaf chunk00285)) (.node (.leaf chunk00286) (.leaf
  chunk00287)))))) (.node (.node (.node (.node (.node (.leaf chunk00288) (.leaf chunk00289)) (.node (.leaf
  chunk00290) (.leaf chunk00291))) (.node (.node (.leaf chunk00292) (.leaf chunk00293)) (.node (.leaf
  chunk00294) (.leaf chunk00295)))) (.node (.node (.node (.leaf chunk00296) (.leaf chunk00297)) (.node (.leaf
  chunk00298) (.leaf chunk00299))) (.node (.node (.leaf chunk00300) (.leaf chunk00301)) (.node (.leaf
  chunk00302) (.leaf chunk00303))))) (.node (.node (.node (.node (.leaf chunk00304) (.leaf chunk00305)) (.node
  (.leaf chunk00306) (.leaf chunk00307))) (.node (.node (.leaf chunk00308) (.leaf chunk00309)) (.node (.leaf
  chunk00310) (.leaf chunk00311)))) (.node (.node (.node (.leaf chunk00312) (.leaf chunk00313)) (.node (.leaf
  chunk00314) (.leaf chunk00315))) (.node (.node (.leaf chunk00316) (.leaf chunk00317)) (.node (.leaf
  chunk00318) (.leaf chunk00319))))))

/-- The group of chunks starting at 320. -/
noncomputable def branch005 : Tab ℕ :=
  .node (.node (.node (.node (.node (.node (.leaf chunk00320) (.leaf chunk00321)) (.node (.leaf chunk00322)
  (.leaf chunk00323))) (.node (.node (.leaf chunk00324) (.leaf chunk00325)) (.node (.leaf chunk00326) (.leaf
  chunk00327)))) (.node (.node (.node (.leaf chunk00328) (.leaf chunk00329)) (.node (.leaf chunk00330) (.leaf
  chunk00331))) (.node (.node (.leaf chunk00332) (.leaf chunk00333)) (.node (.leaf chunk00334) (.leaf
  chunk00335))))) (.node (.node (.node (.node (.leaf chunk00336) (.leaf chunk00337)) (.node (.leaf chunk00338)
  (.leaf chunk00339))) (.node (.node (.leaf chunk00340) (.leaf chunk00341)) (.node (.leaf chunk00342) (.leaf
  chunk00343)))) (.node (.node (.node (.leaf chunk00344) (.leaf chunk00345)) (.node (.leaf chunk00346) (.leaf
  chunk00347))) (.node (.node (.leaf chunk00348) (.leaf chunk00349)) (.node (.leaf chunk00350) (.leaf
  chunk00351)))))) (.node (.node (.node (.node (.node (.leaf chunk00352) (.leaf chunk00353)) (.node (.leaf
  chunk00354) (.leaf chunk00355))) (.node (.node (.leaf chunk00356) (.leaf chunk00357)) (.node (.leaf
  chunk00358) (.leaf chunk00359)))) (.node (.node (.node (.leaf chunk00360) (.leaf chunk00361)) (.node (.leaf
  chunk00362) (.leaf chunk00363))) (.node (.node (.leaf chunk00364) (.leaf chunk00365)) (.node (.leaf
  chunk00366) (.leaf chunk00367))))) (.node (.node (.node (.node (.leaf chunk00368) (.leaf chunk00369)) (.node
  (.leaf chunk00370) (.leaf chunk00371))) (.node (.node (.leaf chunk00372) (.leaf chunk00373)) (.node (.leaf
  chunk00374) (.leaf chunk00375)))) (.node (.node (.node (.leaf chunk00376) (.leaf chunk00377)) (.node (.leaf
  chunk00378) (.leaf chunk00379))) (.node (.node (.leaf chunk00380) (.leaf chunk00381)) (.node (.leaf
  chunk00382) (.leaf chunk00383))))))

/-- The chunks in a tree of height 9. -/
noncomputable def tree : Tab ℕ :=
  .node (.node (.node branch000 branch001) (.node branch002 branch003)) (.node (.node branch004 branch005)
  (.leaf 0))

/-- The indexed records in their original order. -/
noncomputable def file : Decode.File := PacketJoin.fileOf 392348 1024 9 tree

end Growth1324.Upper.Data.Decode.Gauges
