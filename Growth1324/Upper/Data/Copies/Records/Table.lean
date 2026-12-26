import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Data.Copies.Records.Part000
import Growth1324.Upper.Data.Copies.Records.Part001
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Records.Part014
import Growth1324.Upper.Data.Copies.Records.Part015

/-! Copy records, a gauge and 26 signed numbers of 64 bits. The file has 74685 records of 216 bytes in 1167
chunks of 64. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.Decode.Copies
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

/-- The group of chunks starting at 384. -/
noncomputable def branch006 : Tab ℕ :=
  .node (.node (.node (.node (.node (.node (.leaf chunk00384) (.leaf chunk00385)) (.node (.leaf chunk00386)
  (.leaf chunk00387))) (.node (.node (.leaf chunk00388) (.leaf chunk00389)) (.node (.leaf chunk00390) (.leaf
  chunk00391)))) (.node (.node (.node (.leaf chunk00392) (.leaf chunk00393)) (.node (.leaf chunk00394) (.leaf
  chunk00395))) (.node (.node (.leaf chunk00396) (.leaf chunk00397)) (.node (.leaf chunk00398) (.leaf
  chunk00399))))) (.node (.node (.node (.node (.leaf chunk00400) (.leaf chunk00401)) (.node (.leaf chunk00402)
  (.leaf chunk00403))) (.node (.node (.leaf chunk00404) (.leaf chunk00405)) (.node (.leaf chunk00406) (.leaf
  chunk00407)))) (.node (.node (.node (.leaf chunk00408) (.leaf chunk00409)) (.node (.leaf chunk00410) (.leaf
  chunk00411))) (.node (.node (.leaf chunk00412) (.leaf chunk00413)) (.node (.leaf chunk00414) (.leaf
  chunk00415)))))) (.node (.node (.node (.node (.node (.leaf chunk00416) (.leaf chunk00417)) (.node (.leaf
  chunk00418) (.leaf chunk00419))) (.node (.node (.leaf chunk00420) (.leaf chunk00421)) (.node (.leaf
  chunk00422) (.leaf chunk00423)))) (.node (.node (.node (.leaf chunk00424) (.leaf chunk00425)) (.node (.leaf
  chunk00426) (.leaf chunk00427))) (.node (.node (.leaf chunk00428) (.leaf chunk00429)) (.node (.leaf
  chunk00430) (.leaf chunk00431))))) (.node (.node (.node (.node (.leaf chunk00432) (.leaf chunk00433)) (.node
  (.leaf chunk00434) (.leaf chunk00435))) (.node (.node (.leaf chunk00436) (.leaf chunk00437)) (.node (.leaf
  chunk00438) (.leaf chunk00439)))) (.node (.node (.node (.leaf chunk00440) (.leaf chunk00441)) (.node (.leaf
  chunk00442) (.leaf chunk00443))) (.node (.node (.leaf chunk00444) (.leaf chunk00445)) (.node (.leaf
  chunk00446) (.leaf chunk00447))))))

/-- The group of chunks starting at 448. -/
noncomputable def branch007 : Tab ℕ :=
  .node (.node (.node (.node (.node (.node (.leaf chunk00448) (.leaf chunk00449)) (.node (.leaf chunk00450)
  (.leaf chunk00451))) (.node (.node (.leaf chunk00452) (.leaf chunk00453)) (.node (.leaf chunk00454) (.leaf
  chunk00455)))) (.node (.node (.node (.leaf chunk00456) (.leaf chunk00457)) (.node (.leaf chunk00458) (.leaf
  chunk00459))) (.node (.node (.leaf chunk00460) (.leaf chunk00461)) (.node (.leaf chunk00462) (.leaf
  chunk00463))))) (.node (.node (.node (.node (.leaf chunk00464) (.leaf chunk00465)) (.node (.leaf chunk00466)
  (.leaf chunk00467))) (.node (.node (.leaf chunk00468) (.leaf chunk00469)) (.node (.leaf chunk00470) (.leaf
  chunk00471)))) (.node (.node (.node (.leaf chunk00472) (.leaf chunk00473)) (.node (.leaf chunk00474) (.leaf
  chunk00475))) (.node (.node (.leaf chunk00476) (.leaf chunk00477)) (.node (.leaf chunk00478) (.leaf
  chunk00479)))))) (.node (.node (.node (.node (.node (.leaf chunk00480) (.leaf chunk00481)) (.node (.leaf
  chunk00482) (.leaf chunk00483))) (.node (.node (.leaf chunk00484) (.leaf chunk00485)) (.node (.leaf
  chunk00486) (.leaf chunk00487)))) (.node (.node (.node (.leaf chunk00488) (.leaf chunk00489)) (.node (.leaf
  chunk00490) (.leaf chunk00491))) (.node (.node (.leaf chunk00492) (.leaf chunk00493)) (.node (.leaf
  chunk00494) (.leaf chunk00495))))) (.node (.node (.node (.node (.leaf chunk00496) (.leaf chunk00497)) (.node
  (.leaf chunk00498) (.leaf chunk00499))) (.node (.node (.leaf chunk00500) (.leaf chunk00501)) (.node (.leaf
  chunk00502) (.leaf chunk00503)))) (.node (.node (.node (.leaf chunk00504) (.leaf chunk00505)) (.node (.leaf
  chunk00506) (.leaf chunk00507))) (.node (.node (.leaf chunk00508) (.leaf chunk00509)) (.node (.leaf
  chunk00510) (.leaf chunk00511))))))

/-- The group of chunks starting at 512. -/
noncomputable def branch008 : Tab ℕ :=
  .node (.node (.node (.node (.node (.node (.leaf chunk00512) (.leaf chunk00513)) (.node (.leaf chunk00514)
  (.leaf chunk00515))) (.node (.node (.leaf chunk00516) (.leaf chunk00517)) (.node (.leaf chunk00518) (.leaf
  chunk00519)))) (.node (.node (.node (.leaf chunk00520) (.leaf chunk00521)) (.node (.leaf chunk00522) (.leaf
  chunk00523))) (.node (.node (.leaf chunk00524) (.leaf chunk00525)) (.node (.leaf chunk00526) (.leaf
  chunk00527))))) (.node (.node (.node (.node (.leaf chunk00528) (.leaf chunk00529)) (.node (.leaf chunk00530)
  (.leaf chunk00531))) (.node (.node (.leaf chunk00532) (.leaf chunk00533)) (.node (.leaf chunk00534) (.leaf
  chunk00535)))) (.node (.node (.node (.leaf chunk00536) (.leaf chunk00537)) (.node (.leaf chunk00538) (.leaf
  chunk00539))) (.node (.node (.leaf chunk00540) (.leaf chunk00541)) (.node (.leaf chunk00542) (.leaf
  chunk00543)))))) (.node (.node (.node (.node (.node (.leaf chunk00544) (.leaf chunk00545)) (.node (.leaf
  chunk00546) (.leaf chunk00547))) (.node (.node (.leaf chunk00548) (.leaf chunk00549)) (.node (.leaf
  chunk00550) (.leaf chunk00551)))) (.node (.node (.node (.leaf chunk00552) (.leaf chunk00553)) (.node (.leaf
  chunk00554) (.leaf chunk00555))) (.node (.node (.leaf chunk00556) (.leaf chunk00557)) (.node (.leaf
  chunk00558) (.leaf chunk00559))))) (.node (.node (.node (.node (.leaf chunk00560) (.leaf chunk00561)) (.node
  (.leaf chunk00562) (.leaf chunk00563))) (.node (.node (.leaf chunk00564) (.leaf chunk00565)) (.node (.leaf
  chunk00566) (.leaf chunk00567)))) (.node (.node (.node (.leaf chunk00568) (.leaf chunk00569)) (.node (.leaf
  chunk00570) (.leaf chunk00571))) (.node (.node (.leaf chunk00572) (.leaf chunk00573)) (.node (.leaf
  chunk00574) (.leaf chunk00575))))))

/-- The group of chunks starting at 576. -/
noncomputable def branch009 : Tab ℕ :=
  .node (.node (.node (.node (.node (.node (.leaf chunk00576) (.leaf chunk00577)) (.node (.leaf chunk00578)
  (.leaf chunk00579))) (.node (.node (.leaf chunk00580) (.leaf chunk00581)) (.node (.leaf chunk00582) (.leaf
  chunk00583)))) (.node (.node (.node (.leaf chunk00584) (.leaf chunk00585)) (.node (.leaf chunk00586) (.leaf
  chunk00587))) (.node (.node (.leaf chunk00588) (.leaf chunk00589)) (.node (.leaf chunk00590) (.leaf
  chunk00591))))) (.node (.node (.node (.node (.leaf chunk00592) (.leaf chunk00593)) (.node (.leaf chunk00594)
  (.leaf chunk00595))) (.node (.node (.leaf chunk00596) (.leaf chunk00597)) (.node (.leaf chunk00598) (.leaf
  chunk00599)))) (.node (.node (.node (.leaf chunk00600) (.leaf chunk00601)) (.node (.leaf chunk00602) (.leaf
  chunk00603))) (.node (.node (.leaf chunk00604) (.leaf chunk00605)) (.node (.leaf chunk00606) (.leaf
  chunk00607)))))) (.node (.node (.node (.node (.node (.leaf chunk00608) (.leaf chunk00609)) (.node (.leaf
  chunk00610) (.leaf chunk00611))) (.node (.node (.leaf chunk00612) (.leaf chunk00613)) (.node (.leaf
  chunk00614) (.leaf chunk00615)))) (.node (.node (.node (.leaf chunk00616) (.leaf chunk00617)) (.node (.leaf
  chunk00618) (.leaf chunk00619))) (.node (.node (.leaf chunk00620) (.leaf chunk00621)) (.node (.leaf
  chunk00622) (.leaf chunk00623))))) (.node (.node (.node (.node (.leaf chunk00624) (.leaf chunk00625)) (.node
  (.leaf chunk00626) (.leaf chunk00627))) (.node (.node (.leaf chunk00628) (.leaf chunk00629)) (.node (.leaf
  chunk00630) (.leaf chunk00631)))) (.node (.node (.node (.leaf chunk00632) (.leaf chunk00633)) (.node (.leaf
  chunk00634) (.leaf chunk00635))) (.node (.node (.leaf chunk00636) (.leaf chunk00637)) (.node (.leaf
  chunk00638) (.leaf chunk00639))))))

/-- The group of chunks starting at 640. -/
noncomputable def branch010 : Tab ℕ :=
  .node (.node (.node (.node (.node (.node (.leaf chunk00640) (.leaf chunk00641)) (.node (.leaf chunk00642)
  (.leaf chunk00643))) (.node (.node (.leaf chunk00644) (.leaf chunk00645)) (.node (.leaf chunk00646) (.leaf
  chunk00647)))) (.node (.node (.node (.leaf chunk00648) (.leaf chunk00649)) (.node (.leaf chunk00650) (.leaf
  chunk00651))) (.node (.node (.leaf chunk00652) (.leaf chunk00653)) (.node (.leaf chunk00654) (.leaf
  chunk00655))))) (.node (.node (.node (.node (.leaf chunk00656) (.leaf chunk00657)) (.node (.leaf chunk00658)
  (.leaf chunk00659))) (.node (.node (.leaf chunk00660) (.leaf chunk00661)) (.node (.leaf chunk00662) (.leaf
  chunk00663)))) (.node (.node (.node (.leaf chunk00664) (.leaf chunk00665)) (.node (.leaf chunk00666) (.leaf
  chunk00667))) (.node (.node (.leaf chunk00668) (.leaf chunk00669)) (.node (.leaf chunk00670) (.leaf
  chunk00671)))))) (.node (.node (.node (.node (.node (.leaf chunk00672) (.leaf chunk00673)) (.node (.leaf
  chunk00674) (.leaf chunk00675))) (.node (.node (.leaf chunk00676) (.leaf chunk00677)) (.node (.leaf
  chunk00678) (.leaf chunk00679)))) (.node (.node (.node (.leaf chunk00680) (.leaf chunk00681)) (.node (.leaf
  chunk00682) (.leaf chunk00683))) (.node (.node (.leaf chunk00684) (.leaf chunk00685)) (.node (.leaf
  chunk00686) (.leaf chunk00687))))) (.node (.node (.node (.node (.leaf chunk00688) (.leaf chunk00689)) (.node
  (.leaf chunk00690) (.leaf chunk00691))) (.node (.node (.leaf chunk00692) (.leaf chunk00693)) (.node (.leaf
  chunk00694) (.leaf chunk00695)))) (.node (.node (.node (.leaf chunk00696) (.leaf chunk00697)) (.node (.leaf
  chunk00698) (.leaf chunk00699))) (.node (.node (.leaf chunk00700) (.leaf chunk00701)) (.node (.leaf
  chunk00702) (.leaf chunk00703))))))

/-- The group of chunks starting at 704. -/
noncomputable def branch011 : Tab ℕ :=
  .node (.node (.node (.node (.node (.node (.leaf chunk00704) (.leaf chunk00705)) (.node (.leaf chunk00706)
  (.leaf chunk00707))) (.node (.node (.leaf chunk00708) (.leaf chunk00709)) (.node (.leaf chunk00710) (.leaf
  chunk00711)))) (.node (.node (.node (.leaf chunk00712) (.leaf chunk00713)) (.node (.leaf chunk00714) (.leaf
  chunk00715))) (.node (.node (.leaf chunk00716) (.leaf chunk00717)) (.node (.leaf chunk00718) (.leaf
  chunk00719))))) (.node (.node (.node (.node (.leaf chunk00720) (.leaf chunk00721)) (.node (.leaf chunk00722)
  (.leaf chunk00723))) (.node (.node (.leaf chunk00724) (.leaf chunk00725)) (.node (.leaf chunk00726) (.leaf
  chunk00727)))) (.node (.node (.node (.leaf chunk00728) (.leaf chunk00729)) (.node (.leaf chunk00730) (.leaf
  chunk00731))) (.node (.node (.leaf chunk00732) (.leaf chunk00733)) (.node (.leaf chunk00734) (.leaf
  chunk00735)))))) (.node (.node (.node (.node (.node (.leaf chunk00736) (.leaf chunk00737)) (.node (.leaf
  chunk00738) (.leaf chunk00739))) (.node (.node (.leaf chunk00740) (.leaf chunk00741)) (.node (.leaf
  chunk00742) (.leaf chunk00743)))) (.node (.node (.node (.leaf chunk00744) (.leaf chunk00745)) (.node (.leaf
  chunk00746) (.leaf chunk00747))) (.node (.node (.leaf chunk00748) (.leaf chunk00749)) (.node (.leaf
  chunk00750) (.leaf chunk00751))))) (.node (.node (.node (.node (.leaf chunk00752) (.leaf chunk00753)) (.node
  (.leaf chunk00754) (.leaf chunk00755))) (.node (.node (.leaf chunk00756) (.leaf chunk00757)) (.node (.leaf
  chunk00758) (.leaf chunk00759)))) (.node (.node (.node (.leaf chunk00760) (.leaf chunk00761)) (.node (.leaf
  chunk00762) (.leaf chunk00763))) (.node (.node (.leaf chunk00764) (.leaf chunk00765)) (.node (.leaf
  chunk00766) (.leaf chunk00767))))))

/-- The group of chunks starting at 768. -/
noncomputable def branch012 : Tab ℕ :=
  .node (.node (.node (.node (.node (.node (.leaf chunk00768) (.leaf chunk00769)) (.node (.leaf chunk00770)
  (.leaf chunk00771))) (.node (.node (.leaf chunk00772) (.leaf chunk00773)) (.node (.leaf chunk00774) (.leaf
  chunk00775)))) (.node (.node (.node (.leaf chunk00776) (.leaf chunk00777)) (.node (.leaf chunk00778) (.leaf
  chunk00779))) (.node (.node (.leaf chunk00780) (.leaf chunk00781)) (.node (.leaf chunk00782) (.leaf
  chunk00783))))) (.node (.node (.node (.node (.leaf chunk00784) (.leaf chunk00785)) (.node (.leaf chunk00786)
  (.leaf chunk00787))) (.node (.node (.leaf chunk00788) (.leaf chunk00789)) (.node (.leaf chunk00790) (.leaf
  chunk00791)))) (.node (.node (.node (.leaf chunk00792) (.leaf chunk00793)) (.node (.leaf chunk00794) (.leaf
  chunk00795))) (.node (.node (.leaf chunk00796) (.leaf chunk00797)) (.node (.leaf chunk00798) (.leaf
  chunk00799)))))) (.node (.node (.node (.node (.node (.leaf chunk00800) (.leaf chunk00801)) (.node (.leaf
  chunk00802) (.leaf chunk00803))) (.node (.node (.leaf chunk00804) (.leaf chunk00805)) (.node (.leaf
  chunk00806) (.leaf chunk00807)))) (.node (.node (.node (.leaf chunk00808) (.leaf chunk00809)) (.node (.leaf
  chunk00810) (.leaf chunk00811))) (.node (.node (.leaf chunk00812) (.leaf chunk00813)) (.node (.leaf
  chunk00814) (.leaf chunk00815))))) (.node (.node (.node (.node (.leaf chunk00816) (.leaf chunk00817)) (.node
  (.leaf chunk00818) (.leaf chunk00819))) (.node (.node (.leaf chunk00820) (.leaf chunk00821)) (.node (.leaf
  chunk00822) (.leaf chunk00823)))) (.node (.node (.node (.leaf chunk00824) (.leaf chunk00825)) (.node (.leaf
  chunk00826) (.leaf chunk00827))) (.node (.node (.leaf chunk00828) (.leaf chunk00829)) (.node (.leaf
  chunk00830) (.leaf chunk00831))))))

/-- The group of chunks starting at 832. -/
noncomputable def branch013 : Tab ℕ :=
  .node (.node (.node (.node (.node (.node (.leaf chunk00832) (.leaf chunk00833)) (.node (.leaf chunk00834)
  (.leaf chunk00835))) (.node (.node (.leaf chunk00836) (.leaf chunk00837)) (.node (.leaf chunk00838) (.leaf
  chunk00839)))) (.node (.node (.node (.leaf chunk00840) (.leaf chunk00841)) (.node (.leaf chunk00842) (.leaf
  chunk00843))) (.node (.node (.leaf chunk00844) (.leaf chunk00845)) (.node (.leaf chunk00846) (.leaf
  chunk00847))))) (.node (.node (.node (.node (.leaf chunk00848) (.leaf chunk00849)) (.node (.leaf chunk00850)
  (.leaf chunk00851))) (.node (.node (.leaf chunk00852) (.leaf chunk00853)) (.node (.leaf chunk00854) (.leaf
  chunk00855)))) (.node (.node (.node (.leaf chunk00856) (.leaf chunk00857)) (.node (.leaf chunk00858) (.leaf
  chunk00859))) (.node (.node (.leaf chunk00860) (.leaf chunk00861)) (.node (.leaf chunk00862) (.leaf
  chunk00863)))))) (.node (.node (.node (.node (.node (.leaf chunk00864) (.leaf chunk00865)) (.node (.leaf
  chunk00866) (.leaf chunk00867))) (.node (.node (.leaf chunk00868) (.leaf chunk00869)) (.node (.leaf
  chunk00870) (.leaf chunk00871)))) (.node (.node (.node (.leaf chunk00872) (.leaf chunk00873)) (.node (.leaf
  chunk00874) (.leaf chunk00875))) (.node (.node (.leaf chunk00876) (.leaf chunk00877)) (.node (.leaf
  chunk00878) (.leaf chunk00879))))) (.node (.node (.node (.node (.leaf chunk00880) (.leaf chunk00881)) (.node
  (.leaf chunk00882) (.leaf chunk00883))) (.node (.node (.leaf chunk00884) (.leaf chunk00885)) (.node (.leaf
  chunk00886) (.leaf chunk00887)))) (.node (.node (.node (.leaf chunk00888) (.leaf chunk00889)) (.node (.leaf
  chunk00890) (.leaf chunk00891))) (.node (.node (.leaf chunk00892) (.leaf chunk00893)) (.node (.leaf
  chunk00894) (.leaf chunk00895))))))

/-- The group of chunks starting at 896. -/
noncomputable def branch014 : Tab ℕ :=
  .node (.node (.node (.node (.node (.node (.leaf chunk00896) (.leaf chunk00897)) (.node (.leaf chunk00898)
  (.leaf chunk00899))) (.node (.node (.leaf chunk00900) (.leaf chunk00901)) (.node (.leaf chunk00902) (.leaf
  chunk00903)))) (.node (.node (.node (.leaf chunk00904) (.leaf chunk00905)) (.node (.leaf chunk00906) (.leaf
  chunk00907))) (.node (.node (.leaf chunk00908) (.leaf chunk00909)) (.node (.leaf chunk00910) (.leaf
  chunk00911))))) (.node (.node (.node (.node (.leaf chunk00912) (.leaf chunk00913)) (.node (.leaf chunk00914)
  (.leaf chunk00915))) (.node (.node (.leaf chunk00916) (.leaf chunk00917)) (.node (.leaf chunk00918) (.leaf
  chunk00919)))) (.node (.node (.node (.leaf chunk00920) (.leaf chunk00921)) (.node (.leaf chunk00922) (.leaf
  chunk00923))) (.node (.node (.leaf chunk00924) (.leaf chunk00925)) (.node (.leaf chunk00926) (.leaf
  chunk00927)))))) (.node (.node (.node (.node (.node (.leaf chunk00928) (.leaf chunk00929)) (.node (.leaf
  chunk00930) (.leaf chunk00931))) (.node (.node (.leaf chunk00932) (.leaf chunk00933)) (.node (.leaf
  chunk00934) (.leaf chunk00935)))) (.node (.node (.node (.leaf chunk00936) (.leaf chunk00937)) (.node (.leaf
  chunk00938) (.leaf chunk00939))) (.node (.node (.leaf chunk00940) (.leaf chunk00941)) (.node (.leaf
  chunk00942) (.leaf chunk00943))))) (.node (.node (.node (.node (.leaf chunk00944) (.leaf chunk00945)) (.node
  (.leaf chunk00946) (.leaf chunk00947))) (.node (.node (.leaf chunk00948) (.leaf chunk00949)) (.node (.leaf
  chunk00950) (.leaf chunk00951)))) (.node (.node (.node (.leaf chunk00952) (.leaf chunk00953)) (.node (.leaf
  chunk00954) (.leaf chunk00955))) (.node (.node (.leaf chunk00956) (.leaf chunk00957)) (.node (.leaf
  chunk00958) (.leaf chunk00959))))))

/-- The group of chunks starting at 960. -/
noncomputable def branch015 : Tab ℕ :=
  .node (.node (.node (.node (.node (.node (.leaf chunk00960) (.leaf chunk00961)) (.node (.leaf chunk00962)
  (.leaf chunk00963))) (.node (.node (.leaf chunk00964) (.leaf chunk00965)) (.node (.leaf chunk00966) (.leaf
  chunk00967)))) (.node (.node (.node (.leaf chunk00968) (.leaf chunk00969)) (.node (.leaf chunk00970) (.leaf
  chunk00971))) (.node (.node (.leaf chunk00972) (.leaf chunk00973)) (.node (.leaf chunk00974) (.leaf
  chunk00975))))) (.node (.node (.node (.node (.leaf chunk00976) (.leaf chunk00977)) (.node (.leaf chunk00978)
  (.leaf chunk00979))) (.node (.node (.leaf chunk00980) (.leaf chunk00981)) (.node (.leaf chunk00982) (.leaf
  chunk00983)))) (.node (.node (.node (.leaf chunk00984) (.leaf chunk00985)) (.node (.leaf chunk00986) (.leaf
  chunk00987))) (.node (.node (.leaf chunk00988) (.leaf chunk00989)) (.node (.leaf chunk00990) (.leaf
  chunk00991)))))) (.node (.node (.node (.node (.node (.leaf chunk00992) (.leaf chunk00993)) (.node (.leaf
  chunk00994) (.leaf chunk00995))) (.node (.node (.leaf chunk00996) (.leaf chunk00997)) (.node (.leaf
  chunk00998) (.leaf chunk00999)))) (.node (.node (.node (.leaf chunk01000) (.leaf chunk01001)) (.node (.leaf
  chunk01002) (.leaf chunk01003))) (.node (.node (.leaf chunk01004) (.leaf chunk01005)) (.node (.leaf
  chunk01006) (.leaf chunk01007))))) (.node (.node (.node (.node (.leaf chunk01008) (.leaf chunk01009)) (.node
  (.leaf chunk01010) (.leaf chunk01011))) (.node (.node (.leaf chunk01012) (.leaf chunk01013)) (.node (.leaf
  chunk01014) (.leaf chunk01015)))) (.node (.node (.node (.leaf chunk01016) (.leaf chunk01017)) (.node (.leaf
  chunk01018) (.leaf chunk01019))) (.node (.node (.leaf chunk01020) (.leaf chunk01021)) (.node (.leaf
  chunk01022) (.leaf chunk01023))))))

/-- The group of chunks starting at 1024. -/
noncomputable def branch016 : Tab ℕ :=
  .node (.node (.node (.node (.node (.node (.leaf chunk01024) (.leaf chunk01025)) (.node (.leaf chunk01026)
  (.leaf chunk01027))) (.node (.node (.leaf chunk01028) (.leaf chunk01029)) (.node (.leaf chunk01030) (.leaf
  chunk01031)))) (.node (.node (.node (.leaf chunk01032) (.leaf chunk01033)) (.node (.leaf chunk01034) (.leaf
  chunk01035))) (.node (.node (.leaf chunk01036) (.leaf chunk01037)) (.node (.leaf chunk01038) (.leaf
  chunk01039))))) (.node (.node (.node (.node (.leaf chunk01040) (.leaf chunk01041)) (.node (.leaf chunk01042)
  (.leaf chunk01043))) (.node (.node (.leaf chunk01044) (.leaf chunk01045)) (.node (.leaf chunk01046) (.leaf
  chunk01047)))) (.node (.node (.node (.leaf chunk01048) (.leaf chunk01049)) (.node (.leaf chunk01050) (.leaf
  chunk01051))) (.node (.node (.leaf chunk01052) (.leaf chunk01053)) (.node (.leaf chunk01054) (.leaf
  chunk01055)))))) (.node (.node (.node (.node (.node (.leaf chunk01056) (.leaf chunk01057)) (.node (.leaf
  chunk01058) (.leaf chunk01059))) (.node (.node (.leaf chunk01060) (.leaf chunk01061)) (.node (.leaf
  chunk01062) (.leaf chunk01063)))) (.node (.node (.node (.leaf chunk01064) (.leaf chunk01065)) (.node (.leaf
  chunk01066) (.leaf chunk01067))) (.node (.node (.leaf chunk01068) (.leaf chunk01069)) (.node (.leaf
  chunk01070) (.leaf chunk01071))))) (.node (.node (.node (.node (.leaf chunk01072) (.leaf chunk01073)) (.node
  (.leaf chunk01074) (.leaf chunk01075))) (.node (.node (.leaf chunk01076) (.leaf chunk01077)) (.node (.leaf
  chunk01078) (.leaf chunk01079)))) (.node (.node (.node (.leaf chunk01080) (.leaf chunk01081)) (.node (.leaf
  chunk01082) (.leaf chunk01083))) (.node (.node (.leaf chunk01084) (.leaf chunk01085)) (.node (.leaf
  chunk01086) (.leaf chunk01087))))))

/-- The group of chunks starting at 1088. -/
noncomputable def branch017 : Tab ℕ :=
  .node (.node (.node (.node (.node (.node (.leaf chunk01088) (.leaf chunk01089)) (.node (.leaf chunk01090)
  (.leaf chunk01091))) (.node (.node (.leaf chunk01092) (.leaf chunk01093)) (.node (.leaf chunk01094) (.leaf
  chunk01095)))) (.node (.node (.node (.leaf chunk01096) (.leaf chunk01097)) (.node (.leaf chunk01098) (.leaf
  chunk01099))) (.node (.node (.leaf chunk01100) (.leaf chunk01101)) (.node (.leaf chunk01102) (.leaf
  chunk01103))))) (.node (.node (.node (.node (.leaf chunk01104) (.leaf chunk01105)) (.node (.leaf chunk01106)
  (.leaf chunk01107))) (.node (.node (.leaf chunk01108) (.leaf chunk01109)) (.node (.leaf chunk01110) (.leaf
  chunk01111)))) (.node (.node (.node (.leaf chunk01112) (.leaf chunk01113)) (.node (.leaf chunk01114) (.leaf
  chunk01115))) (.node (.node (.leaf chunk01116) (.leaf chunk01117)) (.node (.leaf chunk01118) (.leaf
  chunk01119)))))) (.node (.node (.node (.node (.node (.leaf chunk01120) (.leaf chunk01121)) (.node (.leaf
  chunk01122) (.leaf chunk01123))) (.node (.node (.leaf chunk01124) (.leaf chunk01125)) (.node (.leaf
  chunk01126) (.leaf chunk01127)))) (.node (.node (.node (.leaf chunk01128) (.leaf chunk01129)) (.node (.leaf
  chunk01130) (.leaf chunk01131))) (.node (.node (.leaf chunk01132) (.leaf chunk01133)) (.node (.leaf
  chunk01134) (.leaf chunk01135))))) (.node (.node (.node (.node (.leaf chunk01136) (.leaf chunk01137)) (.node
  (.leaf chunk01138) (.leaf chunk01139))) (.node (.node (.leaf chunk01140) (.leaf chunk01141)) (.node (.leaf
  chunk01142) (.leaf chunk01143)))) (.node (.node (.node (.leaf chunk01144) (.leaf chunk01145)) (.node (.leaf
  chunk01146) (.leaf chunk01147))) (.node (.node (.leaf chunk01148) (.leaf chunk01149)) (.node (.leaf
  chunk01150) (.leaf chunk01151))))))

/-- The group of chunks starting at 1152. -/
noncomputable def branch018 : Tab ℕ :=
  .node (.node (.node (.node (.node (.node (.leaf chunk01152) (.leaf chunk01153)) (.node (.leaf chunk01154)
  (.leaf chunk01155))) (.node (.node (.leaf chunk01156) (.leaf chunk01157)) (.node (.leaf chunk01158) (.leaf
  chunk01159)))) (.node (.node (.node (.leaf chunk01160) (.leaf chunk01161)) (.node (.leaf chunk01162) (.leaf
  chunk01163))) (.node (.node (.leaf chunk01164) (.leaf chunk01165)) (.node (.leaf chunk01166) (.node (.leaf
  0) (.leaf 0)))))) (.leaf 0)) (.leaf 0)

/-- The chunks in a tree of height 11. -/
noncomputable def tree : Tab ℕ :=
  .node (.node (.node (.node (.node branch000 branch001) (.node branch002 branch003)) (.node (.node branch004
  branch005) (.node branch006 branch007))) (.node (.node (.node branch008 branch009) (.node branch010
  branch011)) (.node (.node branch012 branch013) (.node branch014 branch015)))) (.node (.node (.node (.node
  branch016 branch017) (.node branch018 (.leaf 0))) (.leaf 0)) (.leaf 0))

/-- The indexed records in their original order. -/
noncomputable def file : Decode.File := PacketJoin.fileOf 74685 64 11 tree

end Growth1324.Upper.Data.Decode.Copies
