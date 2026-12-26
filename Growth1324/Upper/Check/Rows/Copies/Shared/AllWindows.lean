import Growth1324.Upper.Data.Facts.Copies.Windows.Part000
import Growth1324.Upper.Data.Facts.Copies.Windows.Part001
import Growth1324.Upper.Data.Facts.Copies.Windows.Part002
import Growth1324.Upper.Data.Facts.Copies.Windows.Part003
import Growth1324.Upper.Data.Facts.Copies.Windows.Part004
import Growth1324.Upper.Data.Facts.Copies.Windows.Part005
import Growth1324.Upper.Data.Facts.Copies.Windows.Part006
import Growth1324.Upper.Data.Facts.Copies.Windows.Part007
import Growth1324.Upper.Data.Facts.Copies.Windows.Part008
import Growth1324.Upper.Data.Facts.Copies.Windows.Part009
import Growth1324.Upper.Data.Facts.Copies.Windows.Part010
import Growth1324.Upper.Data.Facts.Copies.Windows.Part011
import Growth1324.Upper.Data.Facts.Copies.Windows.Part012
import Growth1324.Upper.Data.Facts.Copies.Windows.Part013
import Growth1324.Upper.Data.Facts.Copies.Windows.Part014
import Growth1324.Upper.Data.Facts.Copies.Windows.Part015
import Growth1324.Upper.Data.Facts.Copies.Windows.Part016
import Growth1324.Upper.Data.Facts.Copies.Windows.Part017
import Growth1324.Upper.Data.Facts.Copies.Windows.Part018
import Growth1324.Upper.Data.Facts.Copies.Windows.Part019
import Growth1324.Upper.Data.Facts.Copies.Windows.Part020
import Growth1324.Upper.Data.Facts.Copies.Windows.Part021
import Growth1324.Upper.Data.Facts.Copies.Windows.Part022
import Growth1324.Upper.Data.Facts.Copies.Windows.Part023
import Growth1324.Upper.Data.Facts.Copies.Windows.Part024
import Growth1324.Upper.Data.Facts.Copies.Windows.Part025
import Growth1324.Upper.Data.Facts.Copies.Windows.Part026
import Growth1324.Upper.Data.Facts.Copies.Windows.Part027
import Growth1324.Upper.Data.Facts.Copies.Windows.Part028
import Growth1324.Upper.Data.Facts.Copies.Windows.Part029
import Growth1324.Upper.Data.Facts.Copies.Windows.Part030
import Growth1324.Upper.Data.Facts.Copies.Windows.Part031
import Growth1324.Upper.Data.Facts.Copies.Windows.Part032
import Growth1324.Upper.Data.Facts.Copies.Windows.Part033
import Growth1324.Upper.Data.Facts.Copies.Windows.Part034
import Growth1324.Upper.Data.Facts.Copies.Windows.Part035
import Growth1324.Upper.Data.Facts.Copies.Windows.Part036
import Growth1324.Upper.Data.Facts.Copies.Windows.Part037
import Growth1324.Upper.Data.Facts.Copies.Windows.Part038
import Growth1324.Upper.Data.Facts.Copies.Windows.Part039
import Growth1324.Upper.Data.Facts.Copies.Windows.Part040
import Growth1324.Upper.Data.Facts.Copies.Windows.Part041
import Growth1324.Upper.Data.Facts.Copies.Windows.Part042
import Growth1324.Upper.Data.Facts.Copies.Windows.Part043
import Growth1324.Upper.Data.Facts.Copies.Windows.Part044
import Growth1324.Upper.Data.Facts.Copies.Windows.Part045
import Growth1324.Upper.Data.Facts.Copies.Windows.Part046
import Growth1324.Upper.Data.Facts.Copies.Windows.Part047
import Growth1324.Upper.Data.Facts.Copies.Windows.Part048
import Growth1324.Upper.Data.Facts.Copies.Windows.Part049
import Growth1324.Upper.Data.Facts.Copies.Windows.Part050
import Growth1324.Upper.Data.Facts.Copies.Windows.Part051

/-! The pieces of every copy window in a row. -/
namespace SharedRead.Family
noncomputable section

theorem good00 : Good file00 part00 0 4096 :=
  ((((((((((((((((((((((((((((((((((((((runs_good (F := file00) rfl SharedChecks.piece000000).append
    (runs_good (F := file00) rfl SharedChecks.piece000064)).append
    (runs_good (F := file00) rfl SharedChecks.piece000128)).append
    (runs_good (F := file00) rfl SharedChecks.piece000192)).append
    (runs_good (F := file00) rfl SharedChecks.piece000256)).append
    (runs_good (F := file00) rfl SharedChecks.piece000320)).append
    (runs_good (F := file00) rfl SharedChecks.piece000384)).append
    (runs_good (F := file00) rfl SharedChecks.piece000512)).append
    (runs_good (F := file00) rfl SharedChecks.piece000640)).append
    (runs_good (F := file00) rfl SharedChecks.piece000704)).append
    (runs_good (F := file00) rfl SharedChecks.piece000768)).append
    (runs_good (F := file00) rfl SharedChecks.piece000832)).append
    (runs_good (F := file00) rfl SharedChecks.piece000896)).append
    (runs_good (F := file00) rfl SharedChecks.piece000960)).append
    (runs_good (F := file00) rfl SharedChecks.piece001024)).append
    (runs_good (F := file00) rfl SharedChecks.piece001088)).append
    (runs_good (F := file00) rfl SharedChecks.piece001152)).append
    (runs_good (F := file00) rfl SharedChecks.piece001216)).append
    (runs_good (F := file00) rfl SharedChecks.piece001664)).append
    (runs_good (F := file00) rfl SharedChecks.piece001920)).append
    (runs_good (F := file00) rfl SharedChecks.piece001984)).append
    (runs_good (F := file00) rfl SharedChecks.piece002048)).append
    (runs_good (F := file00) rfl SharedChecks.piece002112)).append
    (runs_good (F := file00) rfl SharedChecks.piece002368)).append
    (runs_good (F := file00) rfl SharedChecks.piece002560)).append
    (runs_good (F := file00) rfl SharedChecks.piece002944)).append
    (runs_good (F := file00) rfl SharedChecks.piece003264)).append
    (runs_good (F := file00) rfl SharedChecks.piece003328)).append
    (runs_good (F := file00) rfl SharedChecks.piece003392)).append
    (runs_good (F := file00) rfl SharedChecks.piece003456)).append
    (runs_good (F := file00) rfl SharedChecks.piece003520)).append
    (runs_good (F := file00) rfl SharedChecks.piece003584)).append
    (runs_good (F := file00) rfl SharedChecks.piece003648)).append
    (runs_good (F := file00) rfl SharedChecks.piece003712)).append
    (runs_good (F := file00) rfl SharedChecks.piece003776)).append
    (runs_good (F := file00) rfl SharedChecks.piece003840)).append
    (runs_good (F := file00) rfl SharedChecks.piece003904)).append
    (runs_good (F := file00) rfl SharedChecks.piece003968)).append
    (runs_good (F := file00) rfl SharedChecks.piece004032)

theorem good01 : Good file01 part01 4096 4096 :=
  ((((((runs_good (F := file01) rfl SharedChecks.piece004096).append
    (runs_good (F := file01) rfl SharedChecks.piece004160)).append
    (runs_good (F := file01) rfl SharedChecks.piece004224)).append
    (runs_good (F := file01) rfl SharedChecks.piece004288)).append
    (runs_good (F := file01) rfl SharedChecks.piece005312)).append
    (runs_good (F := file01) rfl SharedChecks.piece006336)).append
    (runs_good (F := file01) rfl SharedChecks.piece007360)

theorem good02 : Good file02 part02 8192 4096 :=
  (((runs_good (F := file02) rfl SharedChecks.piece008192).append
    (runs_good (F := file02) rfl SharedChecks.piece009216)).append
    (runs_good (F := file02) rfl SharedChecks.piece010240)).append
    (runs_good (F := file02) rfl SharedChecks.piece011264)

theorem good03 : Good file03 part03 12288 4096 :=
  (((((((((runs_good (F := file03) rfl SharedChecks.piece012288).append
    (runs_good (F := file03) rfl SharedChecks.piece013312)).append
    (runs_good (F := file03) rfl SharedChecks.piece014336)).append
    (runs_good (F := file03) rfl SharedChecks.piece014720)).append
    (runs_good (F := file03) rfl SharedChecks.piece014976)).append
    (runs_good (F := file03) rfl SharedChecks.piece015360)).append
    (runs_good (F := file03) rfl SharedChecks.piece015616)).append
    (runs_good (F := file03) rfl SharedChecks.piece015936)).append
    (runs_good (F := file03) rfl SharedChecks.piece016128)).append
    (runs_good (F := file03) rfl SharedChecks.piece016320)

theorem good04 : Good file04 part04 16384 4096 :=
  (((((((((((runs_good (F := file04) rfl SharedChecks.piece016384).append
    (runs_good (F := file04) rfl SharedChecks.piece016576)).append
    (runs_good (F := file04) rfl SharedChecks.piece016832)).append
    (runs_good (F := file04) rfl SharedChecks.piece017024)).append
    (runs_good (F := file04) rfl SharedChecks.piece017216)).append
    (runs_good (F := file04) rfl SharedChecks.piece017344)).append
    (runs_good (F := file04) rfl SharedChecks.piece017536)).append
    (runs_good (F := file04) rfl SharedChecks.piece017664)).append
    (runs_good (F := file04) rfl SharedChecks.piece017728)).append
    (runs_good (F := file04) rfl SharedChecks.piece017792)).append
    (runs_good (F := file04) rfl SharedChecks.piece018816)).append
    (runs_good (F := file04) rfl SharedChecks.piece019840)

theorem good05 : Good file05 part05 20480 4096 :=
  (((runs_good (F := file05) rfl SharedChecks.piece020480).append
    (runs_good (F := file05) rfl SharedChecks.piece021504)).append
    (runs_good (F := file05) rfl SharedChecks.piece022528)).append
    (runs_good (F := file05) rfl SharedChecks.piece023552)

theorem good06 : Good file06 part06 24576 4096 :=
  (((runs_good (F := file06) rfl SharedChecks.piece024576).append
    (runs_good (F := file06) rfl SharedChecks.piece025600)).append
    (runs_good (F := file06) rfl SharedChecks.piece026624)).append
    (runs_good (F := file06) rfl SharedChecks.piece027648)

theorem good07 : Good file07 part07 28672 4096 :=
  (((runs_good (F := file07) rfl SharedChecks.piece028672).append
    (runs_good (F := file07) rfl SharedChecks.piece029696)).append
    (runs_good (F := file07) rfl SharedChecks.piece030720)).append
    (runs_good (F := file07) rfl SharedChecks.piece031744)

theorem good08 : Good file08 part08 32768 4096 :=
  (((runs_good (F := file08) rfl SharedChecks.piece032768).append
    (runs_good (F := file08) rfl SharedChecks.piece033792)).append
    (runs_good (F := file08) rfl SharedChecks.piece034816)).append
    (runs_good (F := file08) rfl SharedChecks.piece035840)

theorem good09 : Good file09 part09 36864 4096 :=
  (((runs_good (F := file09) rfl SharedChecks.piece036864).append
    (runs_good (F := file09) rfl SharedChecks.piece037888)).append
    (runs_good (F := file09) rfl SharedChecks.piece038912)).append
    (runs_good (F := file09) rfl SharedChecks.piece039936)

theorem good10 : Good file10 part10 40960 4096 :=
  (((runs_good (F := file10) rfl SharedChecks.piece040960).append
    (runs_good (F := file10) rfl SharedChecks.piece041984)).append
    (runs_good (F := file10) rfl SharedChecks.piece043008)).append
    (runs_good (F := file10) rfl SharedChecks.piece044032)

theorem good11 : Good file11 part11 45056 4096 :=
  (((runs_good (F := file11) rfl SharedChecks.piece045056).append
    (runs_good (F := file11) rfl SharedChecks.piece046080)).append
    (runs_good (F := file11) rfl SharedChecks.piece047104)).append
    (runs_good (F := file11) rfl SharedChecks.piece048128)

theorem good12 : Good file12 part12 49152 4096 :=
  (((runs_good (F := file12) rfl SharedChecks.piece049152).append
    (runs_good (F := file12) rfl SharedChecks.piece050176)).append
    (runs_good (F := file12) rfl SharedChecks.piece051200)).append
    (runs_good (F := file12) rfl SharedChecks.piece052224)

theorem good13 : Good file13 part13 53248 4096 :=
  (((runs_good (F := file13) rfl SharedChecks.piece053248).append
    (runs_good (F := file13) rfl SharedChecks.piece054272)).append
    (runs_good (F := file13) rfl SharedChecks.piece055296)).append
    (runs_good (F := file13) rfl SharedChecks.piece056320)

theorem good14 : Good file14 part14 57344 4096 :=
  (((runs_good (F := file14) rfl SharedChecks.piece057344).append
    (runs_good (F := file14) rfl SharedChecks.piece058368)).append
    (runs_good (F := file14) rfl SharedChecks.piece059392)).append
    (runs_good (F := file14) rfl SharedChecks.piece060416)

theorem good15 : Good file15 part15 61440 4096 :=
  (((runs_good (F := file15) rfl SharedChecks.piece061440).append
    (runs_good (F := file15) rfl SharedChecks.piece062464)).append
    (runs_good (F := file15) rfl SharedChecks.piece063488)).append
    (runs_good (F := file15) rfl SharedChecks.piece064512)

theorem good16 : Good file16 part16 65536 4096 :=
  (((runs_good (F := file16) rfl SharedChecks.piece065536).append
    (runs_good (F := file16) rfl SharedChecks.piece066560)).append
    (runs_good (F := file16) rfl SharedChecks.piece067584)).append
    (runs_good (F := file16) rfl SharedChecks.piece068608)

theorem good17 : Good file17 part17 69632 4096 :=
  (((runs_good (F := file17) rfl SharedChecks.piece069632).append
    (runs_good (F := file17) rfl SharedChecks.piece070656)).append
    (runs_good (F := file17) rfl SharedChecks.piece071680)).append
    (runs_good (F := file17) rfl SharedChecks.piece072704)

theorem good18 : Good file18 part18 73728 4096 :=
  ((((((((((((((((((((((runs_good (F := file18) rfl SharedChecks.piece073728).append
    (runs_good (F := file18) rfl SharedChecks.piece074752)).append
    (runs_good (F := file18) rfl SharedChecks.piece075264)).append
    (runs_good (F := file18) rfl SharedChecks.piece075328)).append
    (runs_good (F := file18) rfl SharedChecks.piece075392)).append
    (runs_good (F := file18) rfl SharedChecks.piece075456)).append
    (runs_good (F := file18) rfl SharedChecks.piece075520)).append
    (runs_good (F := file18) rfl SharedChecks.piece075648)).append
    (runs_good (F := file18) rfl SharedChecks.piece075904)).append
    (runs_good (F := file18) rfl SharedChecks.piece075968)).append
    (runs_good (F := file18) rfl SharedChecks.piece076032)).append
    (runs_good (F := file18) rfl SharedChecks.piece076096)).append
    (runs_good (F := file18) rfl SharedChecks.piece076160)).append
    (runs_good (F := file18) rfl SharedChecks.piece076352)).append
    (runs_good (F := file18) rfl SharedChecks.piece076544)).append
    (runs_good (F := file18) rfl SharedChecks.piece076608)).append
    (runs_good (F := file18) rfl SharedChecks.piece076672)).append
    (runs_good (F := file18) rfl SharedChecks.piece076736)).append
    (runs_good (F := file18) rfl SharedChecks.piece076864)).append
    (runs_good (F := file18) rfl SharedChecks.piece077440)).append
    (runs_good (F := file18) rfl SharedChecks.piece077504)).append
    (runs_good (F := file18) rfl SharedChecks.piece077632)).append
    (runs_good (F := file18) rfl SharedChecks.piece077760)

theorem good19 : Good file19 part19 77824 4096 :=
  ((((((((((((((runs_good (F := file19) rfl SharedChecks.piece077824).append
    (runs_good (F := file19) rfl SharedChecks.piece078464)).append
    (runs_good (F := file19) rfl SharedChecks.piece079232)).append
    (runs_good (F := file19) rfl SharedChecks.piece080192)).append
    (runs_good (F := file19) rfl SharedChecks.piece080256)).append
    (runs_good (F := file19) rfl SharedChecks.piece080320)).append
    (runs_good (F := file19) rfl SharedChecks.piece080384)).append
    (runs_good (F := file19) rfl SharedChecks.piece080448)).append
    (runs_good (F := file19) rfl SharedChecks.piece080512)).append
    (runs_good (F := file19) rfl SharedChecks.piece080768)).append
    (runs_good (F := file19) rfl SharedChecks.piece080896)).append
    (runs_good (F := file19) rfl SharedChecks.piece081024)).append
    (runs_good (F := file19) rfl SharedChecks.piece081280)).append
    (runs_good (F := file19) rfl SharedChecks.piece081408)).append
    (runs_good (F := file19) rfl SharedChecks.piece081536)

theorem good20 : Good file20 part20 81920 4096 :=
  (((((((((((runs_good (F := file20) rfl SharedChecks.piece081920).append
    (runs_good (F := file20) rfl SharedChecks.piece082240)).append
    (runs_good (F := file20) rfl SharedChecks.piece083008)).append
    (runs_good (F := file20) rfl SharedChecks.piece083968)).append
    (runs_good (F := file20) rfl SharedChecks.piece084032)).append
    (runs_good (F := file20) rfl SharedChecks.piece084160)).append
    (runs_good (F := file20) rfl SharedChecks.piece084288)).append
    (runs_good (F := file20) rfl SharedChecks.piece084800)).append
    (runs_good (F := file20) rfl SharedChecks.piece085056)).append
    (runs_good (F := file20) rfl SharedChecks.piece085184)).append
    (runs_good (F := file20) rfl SharedChecks.piece085248)).append
    (runs_good (F := file20) rfl SharedChecks.piece085888)

theorem good21 : Good file21 part21 86016 4096 :=
  ((((runs_good (F := file21) rfl SharedChecks.piece086016).append
    (runs_good (F := file21) rfl SharedChecks.piece086592)).append
    (runs_good (F := file21) rfl SharedChecks.piece087616)).append
    (runs_good (F := file21) rfl SharedChecks.piece088640)).append
    (runs_good (F := file21) rfl SharedChecks.piece089664)

theorem good22 : Good file22 part22 90112 4096 :=
  ((((((runs_good (F := file22) rfl SharedChecks.piece090112).append
    (runs_good (F := file22) rfl SharedChecks.piece090816)).append
    (runs_good (F := file22) rfl SharedChecks.piece091712)).append
    (runs_good (F := file22) rfl SharedChecks.piece091840)).append
    (runs_good (F := file22) rfl SharedChecks.piece092160)).append
    (runs_good (F := file22) rfl SharedChecks.piece092928)).append
    (runs_good (F := file22) rfl SharedChecks.piece093952)

theorem good23 : Good file23 part23 94208 4096 :=
  (((runs_good (F := file23) rfl SharedChecks.piece094208).append
    (runs_good (F := file23) rfl SharedChecks.piece095232)).append
    (runs_good (F := file23) rfl SharedChecks.piece096256)).append
    (runs_good (F := file23) rfl SharedChecks.piece097280)

theorem good24 : Good file24 part24 98304 4096 :=
  ((((runs_good (F := file24) rfl SharedChecks.piece098304).append
    (runs_good (F := file24) rfl SharedChecks.piece098752)).append
    (runs_good (F := file24) rfl SharedChecks.piece099776)).append
    (runs_good (F := file24) rfl SharedChecks.piece100800)).append
    (runs_good (F := file24) rfl SharedChecks.piece101824)

theorem good25 : Good file25 part25 102400 4096 :=
  (((((((((((((runs_good (F := file25) rfl SharedChecks.piece102400).append
    (runs_good (F := file25) rfl SharedChecks.piece102912)).append
    (runs_good (F := file25) rfl SharedChecks.piece102976)).append
    (runs_good (F := file25) rfl SharedChecks.piece103040)).append
    (runs_good (F := file25) rfl SharedChecks.piece103168)).append
    (runs_good (F := file25) rfl SharedChecks.piece103296)).append
    (runs_good (F := file25) rfl SharedChecks.piece103552)).append
    (runs_good (F := file25) rfl SharedChecks.piece103680)).append
    (runs_good (F := file25) rfl SharedChecks.piece103936)).append
    (runs_good (F := file25) rfl SharedChecks.piece104064)).append
    (runs_good (F := file25) rfl SharedChecks.piece104384)).append
    (runs_good (F := file25) rfl SharedChecks.piece105152)).append
    (runs_good (F := file25) rfl SharedChecks.piece106112)).append
    (runs_good (F := file25) rfl SharedChecks.piece106240)

theorem good26 : Good file26 part26 106496 4096 :=
  (((((((runs_good (F := file26) rfl SharedChecks.piece106496).append
    (runs_good (F := file26) rfl SharedChecks.piece106624)).append
    (runs_good (F := file26) rfl SharedChecks.piece106944)).append
    (runs_good (F := file26) rfl SharedChecks.piece107776)).append
    (runs_good (F := file26) rfl SharedChecks.piece108672)).append
    (runs_good (F := file26) rfl SharedChecks.piece108864)).append
    (runs_good (F := file26) rfl SharedChecks.piece109632)).append
    (runs_good (F := file26) rfl SharedChecks.piece110336)

theorem good27 : Good file27 part27 110592 4096 :=
  (((runs_good (F := file27) rfl SharedChecks.piece110592).append
    (runs_good (F := file27) rfl SharedChecks.piece111616)).append
    (runs_good (F := file27) rfl SharedChecks.piece112640)).append
    (runs_good (F := file27) rfl SharedChecks.piece113664)

theorem good28 : Good file28 part28 114688 4096 :=
  ((((runs_good (F := file28) rfl SharedChecks.piece114688).append
    (runs_good (F := file28) rfl SharedChecks.piece115520)).append
    (runs_good (F := file28) rfl SharedChecks.piece116544)).append
    (runs_good (F := file28) rfl SharedChecks.piece117568)).append
    (runs_good (F := file28) rfl SharedChecks.piece118592)

theorem good29 : Good file29 part29 118784 4096 :=
  ((((((((runs_good (F := file29) rfl SharedChecks.piece118784).append
    (runs_good (F := file29) rfl SharedChecks.piece119744)).append
    (runs_good (F := file29) rfl SharedChecks.piece119808)).append
    (runs_good (F := file29) rfl SharedChecks.piece119872)).append
    (runs_good (F := file29) rfl SharedChecks.piece120064)).append
    (runs_good (F := file29) rfl SharedChecks.piece120320)).append
    (runs_good (F := file29) rfl SharedChecks.piece121024)).append
    (runs_good (F := file29) rfl SharedChecks.piece121728)).append
    (runs_good (F := file29) rfl SharedChecks.piece122048)

theorem good30 : Good file30 part30 122880 4096 :=
  (((runs_good (F := file30) rfl SharedChecks.piece122880).append
    (runs_good (F := file30) rfl SharedChecks.piece123904)).append
    (runs_good (F := file30) rfl SharedChecks.piece124928)).append
    (runs_good (F := file30) rfl SharedChecks.piece125952)

theorem good31 : Good file31 part31 126976 4096 :=
  (((((runs_good (F := file31) rfl SharedChecks.piece126976).append
    (runs_good (F := file31) rfl SharedChecks.piece127680)).append
    (runs_good (F := file31) rfl SharedChecks.piece128000)).append
    (runs_good (F := file31) rfl SharedChecks.piece128704)).append
    (runs_good (F := file31) rfl SharedChecks.piece129408)).append
    (runs_good (F := file31) rfl SharedChecks.piece130432)

theorem good32 : Good file32 part32 131072 4096 :=
  ((((runs_good (F := file32) rfl SharedChecks.piece131072).append
    (runs_good (F := file32) rfl SharedChecks.piece132096)).append
    (runs_good (F := file32) rfl SharedChecks.piece133120)).append
    (runs_good (F := file32) rfl SharedChecks.piece134144)).append
    (runs_good (F := file32) rfl SharedChecks.piece134912)

theorem good33 : Good file33 part33 135168 4096 :=
  (((runs_good (F := file33) rfl SharedChecks.piece135168).append
    (runs_good (F := file33) rfl SharedChecks.piece136192)).append
    (runs_good (F := file33) rfl SharedChecks.piece137216)).append
    (runs_good (F := file33) rfl SharedChecks.piece138240)

theorem good34 : Good file34 part34 139264 4096 :=
  (((runs_good (F := file34) rfl SharedChecks.piece139264).append
    (runs_good (F := file34) rfl SharedChecks.piece140288)).append
    (runs_good (F := file34) rfl SharedChecks.piece141312)).append
    (runs_good (F := file34) rfl SharedChecks.piece142336)

theorem good35 : Good file35 part35 143360 4096 :=
  (((runs_good (F := file35) rfl SharedChecks.piece143360).append
    (runs_good (F := file35) rfl SharedChecks.piece144384)).append
    (runs_good (F := file35) rfl SharedChecks.piece145408)).append
    (runs_good (F := file35) rfl SharedChecks.piece146432)

theorem good36 : Good file36 part36 147456 4096 :=
  (((runs_good (F := file36) rfl SharedChecks.piece147456).append
    (runs_good (F := file36) rfl SharedChecks.piece148480)).append
    (runs_good (F := file36) rfl SharedChecks.piece149504)).append
    (runs_good (F := file36) rfl SharedChecks.piece150528)

theorem good37 : Good file37 part37 151552 4096 :=
  (((runs_good (F := file37) rfl SharedChecks.piece151552).append
    (runs_good (F := file37) rfl SharedChecks.piece152576)).append
    (runs_good (F := file37) rfl SharedChecks.piece153600)).append
    (runs_good (F := file37) rfl SharedChecks.piece154624)

theorem good38 : Good file38 part38 155648 4096 :=
  (((((runs_good (F := file38) rfl SharedChecks.piece155648).append
    (runs_good (F := file38) rfl SharedChecks.piece156672)).append
    (runs_good (F := file38) rfl SharedChecks.piece157696)).append
    (runs_good (F := file38) rfl SharedChecks.piece158464)).append
    (runs_good (F := file38) rfl SharedChecks.piece158656)).append
    (runs_good (F := file38) rfl SharedChecks.piece159040)

theorem good39 : Good file39 part39 159744 4096 :=
  ((((runs_good (F := file39) rfl SharedChecks.piece159744).append
    (runs_good (F := file39) rfl SharedChecks.piece160768)).append
    (runs_good (F := file39) rfl SharedChecks.piece161792)).append
    (runs_good (F := file39) rfl SharedChecks.piece162816)).append
    (runs_good (F := file39) rfl SharedChecks.piece163776)

theorem good40 : Good file40 part40 163840 4096 :=
  (((runs_good (F := file40) rfl SharedChecks.piece163840).append
    (runs_good (F := file40) rfl SharedChecks.piece164864)).append
    (runs_good (F := file40) rfl SharedChecks.piece165888)).append
    (runs_good (F := file40) rfl SharedChecks.piece166912)

theorem good41 : Good file41 part41 167936 4096 :=
  (((runs_good (F := file41) rfl SharedChecks.piece167936).append
    (runs_good (F := file41) rfl SharedChecks.piece168960)).append
    (runs_good (F := file41) rfl SharedChecks.piece169984)).append
    (runs_good (F := file41) rfl SharedChecks.piece171008)

theorem good42 : Good file42 part42 172032 4096 :=
  (((runs_good (F := file42) rfl SharedChecks.piece172032).append
    (runs_good (F := file42) rfl SharedChecks.piece173056)).append
    (runs_good (F := file42) rfl SharedChecks.piece174080)).append
    (runs_good (F := file42) rfl SharedChecks.piece175104)

theorem good43 : Good file43 part43 176128 4096 :=
  ((((((((((((runs_good (F := file43) rfl SharedChecks.piece176128).append
    (runs_good (F := file43) rfl SharedChecks.piece176192)).append
    (runs_good (F := file43) rfl SharedChecks.piece176256)).append
    (runs_good (F := file43) rfl SharedChecks.piece176320)).append
    (runs_good (F := file43) rfl SharedChecks.piece176448)).append
    (runs_good (F := file43) rfl SharedChecks.piece176512)).append
    (runs_good (F := file43) rfl SharedChecks.piece176832)).append
    (runs_good (F := file43) rfl SharedChecks.piece177152)).append
    (runs_good (F := file43) rfl SharedChecks.piece177472)).append
    (runs_good (F := file43) rfl SharedChecks.piece177920)).append
    (runs_good (F := file43) rfl SharedChecks.piece178880)).append
    (runs_good (F := file43) rfl SharedChecks.piece179200)).append
    (runs_good (F := file43) rfl SharedChecks.piece179520)

theorem good44 : Good file44 part44 180224 4096 :=
  (((((runs_good (F := file44) rfl SharedChecks.piece180224).append
    (runs_good (F := file44) rfl SharedChecks.piece180864)).append
    (runs_good (F := file44) rfl SharedChecks.piece181248)).append
    (runs_good (F := file44) rfl SharedChecks.piece182208)).append
    (runs_good (F := file44) rfl SharedChecks.piece183040)).append
    (runs_good (F := file44) rfl SharedChecks.piece184064)

theorem good45 : Good file45 part45 184320 4096 :=
  (((((runs_good (F := file45) rfl SharedChecks.piece184320).append
    (runs_good (F := file45) rfl SharedChecks.piece185344)).append
    (runs_good (F := file45) rfl SharedChecks.piece186368)).append
    (runs_good (F := file45) rfl SharedChecks.piece186816)).append
    (runs_good (F := file45) rfl SharedChecks.piece187136)).append
    (runs_good (F := file45) rfl SharedChecks.piece187520)

theorem good46 : Good file46 part46 188416 4096 :=
  ((((((runs_good (F := file46) rfl SharedChecks.piece188416).append
    (runs_good (F := file46) rfl SharedChecks.piece188800)).append
    (runs_good (F := file46) rfl SharedChecks.piece189056)).append
    (runs_good (F := file46) rfl SharedChecks.piece189824)).append
    (runs_good (F := file46) rfl SharedChecks.piece190272)).append
    (runs_good (F := file46) rfl SharedChecks.piece191296)).append
    (runs_good (F := file46) rfl SharedChecks.piece192320)

theorem good47 : Good file47 part47 192512 4096 :=
  ((((runs_good (F := file47) rfl SharedChecks.piece192512).append
    (runs_good (F := file47) rfl SharedChecks.piece193536)).append
    (runs_good (F := file47) rfl SharedChecks.piece194496)).append
    (runs_good (F := file47) rfl SharedChecks.piece194944)).append
    (runs_good (F := file47) rfl SharedChecks.piece195968)

theorem good48 : Good file48 part48 196608 4096 :=
  ((((runs_good (F := file48) rfl SharedChecks.piece196608).append
    (runs_good (F := file48) rfl SharedChecks.piece197632)).append
    (runs_good (F := file48) rfl SharedChecks.piece198656)).append
    (runs_good (F := file48) rfl SharedChecks.piece199552)).append
    (runs_good (F := file48) rfl SharedChecks.piece200320)

theorem good49 : Good file49 part49 200704 4096 :=
  (((runs_good (F := file49) rfl SharedChecks.piece200704).append
    (runs_good (F := file49) rfl SharedChecks.piece201728)).append
    (runs_good (F := file49) rfl SharedChecks.piece202752)).append
    (runs_good (F := file49) rfl SharedChecks.piece203776)

theorem good50 : Good file50 part50 204800 4096 :=
  (((runs_good (F := file50) rfl SharedChecks.piece204800).append
    (runs_good (F := file50) rfl SharedChecks.piece205824)).append
    (runs_good (F := file50) rfl SharedChecks.piece206848)).append
    (runs_good (F := file50) rfl SharedChecks.piece207872)

theorem good51 : Good file51 part51 208896 4096 :=
  (((((runs_good (F := file51) rfl SharedChecks.piece208896).append
    (runs_good (F := file51) rfl SharedChecks.piece209920)).append
    (runs_good (F := file51) rfl SharedChecks.piece210944)).append
    (runs_good (F := file51) rfl SharedChecks.piece211968)).append
    (runs_good (F := file51) rfl SharedChecks.piece212096)).append
    (runs_good (F := file51) rfl SharedChecks.piece212480)

theorem good52 : Good file52 part52 212992 4096 :=
  (((runs_good (F := file52) rfl SharedChecks.piece212992).append
    (runs_good (F := file52) rfl SharedChecks.piece214016)).append
    (runs_good (F := file52) rfl SharedChecks.piece215040)).append
    (runs_good (F := file52) rfl SharedChecks.piece216064)

theorem good53 : Good file53 part53 217088 4096 :=
  (((runs_good (F := file53) rfl SharedChecks.piece217088).append
    (runs_good (F := file53) rfl SharedChecks.piece218112)).append
    (runs_good (F := file53) rfl SharedChecks.piece219136)).append
    (runs_good (F := file53) rfl SharedChecks.piece220160)

theorem good54 : Good file54 part54 221184 4096 :=
  (((runs_good (F := file54) rfl SharedChecks.piece221184).append
    (runs_good (F := file54) rfl SharedChecks.piece222208)).append
    (runs_good (F := file54) rfl SharedChecks.piece223232)).append
    (runs_good (F := file54) rfl SharedChecks.piece224256)

theorem good55 : Good file55 part55 225280 4096 :=
  (((runs_good (F := file55) rfl SharedChecks.piece225280).append
    (runs_good (F := file55) rfl SharedChecks.piece226304)).append
    (runs_good (F := file55) rfl SharedChecks.piece227328)).append
    (runs_good (F := file55) rfl SharedChecks.piece228352)

theorem good56 : Good file56 part56 229376 4096 :=
  ((((runs_good (F := file56) rfl SharedChecks.piece229376).append
    (runs_good (F := file56) rfl SharedChecks.piece230400)).append
    (runs_good (F := file56) rfl SharedChecks.piece231424)).append
    (runs_good (F := file56) rfl SharedChecks.piece231872)).append
    (runs_good (F := file56) rfl SharedChecks.piece232768)

theorem good57 : Good file57 part57 233472 4096 :=
  ((((runs_good (F := file57) rfl SharedChecks.piece233472).append
    (runs_good (F := file57) rfl SharedChecks.piece234496)).append
    (runs_good (F := file57) rfl SharedChecks.piece235520)).append
    (runs_good (F := file57) rfl SharedChecks.piece236288)).append
    (runs_good (F := file57) rfl SharedChecks.piece237312)

theorem good58 : Good file58 part58 237568 4096 :=
  (((runs_good (F := file58) rfl SharedChecks.piece237568).append
    (runs_good (F := file58) rfl SharedChecks.piece238592)).append
    (runs_good (F := file58) rfl SharedChecks.piece239616)).append
    (runs_good (F := file58) rfl SharedChecks.piece240640)

theorem good59 : Good file59 part59 241664 4096 :=
  (((runs_good (F := file59) rfl SharedChecks.piece241664).append
    (runs_good (F := file59) rfl SharedChecks.piece242688)).append
    (runs_good (F := file59) rfl SharedChecks.piece243712)).append
    (runs_good (F := file59) rfl SharedChecks.piece244736)

theorem good60 : Good file60 part60 245760 4096 :=
  (((runs_good (F := file60) rfl SharedChecks.piece245760).append
    (runs_good (F := file60) rfl SharedChecks.piece246784)).append
    (runs_good (F := file60) rfl SharedChecks.piece247808)).append
    (runs_good (F := file60) rfl SharedChecks.piece248832)

theorem good61 : Good file61 part61 249856 4096 :=
  (((runs_good (F := file61) rfl SharedChecks.piece249856).append
    (runs_good (F := file61) rfl SharedChecks.piece250880)).append
    (runs_good (F := file61) rfl SharedChecks.piece251904)).append
    (runs_good (F := file61) rfl SharedChecks.piece252928)

theorem good62 : Good file62 part62 253952 4096 :=
  (((runs_good (F := file62) rfl SharedChecks.piece253952).append
    (runs_good (F := file62) rfl SharedChecks.piece254976)).append
    (runs_good (F := file62) rfl SharedChecks.piece256000)).append
    (runs_good (F := file62) rfl SharedChecks.piece257024)

theorem good63 : Good file63 part63 258048 4096 :=
  (((runs_good (F := file63) rfl SharedChecks.piece258048).append
    (runs_good (F := file63) rfl SharedChecks.piece259072)).append
    (runs_good (F := file63) rfl SharedChecks.piece260096)).append
    (runs_good (F := file63) rfl SharedChecks.piece261120)

theorem good64 : Good file64 part64 262144 4096 :=
  (((runs_good (F := file64) rfl SharedChecks.piece262144).append
    (runs_good (F := file64) rfl SharedChecks.piece263168)).append
    (runs_good (F := file64) rfl SharedChecks.piece264192)).append
    (runs_good (F := file64) rfl SharedChecks.piece265216)

theorem good65 : Good file65 part65 266240 4096 :=
  ((((runs_good (F := file65) rfl SharedChecks.piece266240).append
    (runs_good (F := file65) rfl SharedChecks.piece267264)).append
    (runs_good (F := file65) rfl SharedChecks.piece267648)).append
    (runs_good (F := file65) rfl SharedChecks.piece268672)).append
    (runs_good (F := file65) rfl SharedChecks.piece269696)

theorem good66 : Good file66 part66 270336 4096 :=
  (((runs_good (F := file66) rfl SharedChecks.piece270336).append
    (runs_good (F := file66) rfl SharedChecks.piece271360)).append
    (runs_good (F := file66) rfl SharedChecks.piece272384)).append
    (runs_good (F := file66) rfl SharedChecks.piece273408)

theorem good67 : Good file67 part67 274432 4096 :=
  (((runs_good (F := file67) rfl SharedChecks.piece274432).append
    (runs_good (F := file67) rfl SharedChecks.piece275456)).append
    (runs_good (F := file67) rfl SharedChecks.piece276480)).append
    (runs_good (F := file67) rfl SharedChecks.piece277504)

theorem good68 : Good file68 part68 278528 4096 :=
  ((((((((((runs_good (F := file68) rfl SharedChecks.piece278528).append
    (runs_good (F := file68) rfl SharedChecks.piece278656)).append
    (runs_good (F := file68) rfl SharedChecks.piece278848)).append
    (runs_good (F := file68) rfl SharedChecks.piece278976)).append
    (runs_good (F := file68) rfl SharedChecks.piece279168)).append
    (runs_good (F := file68) rfl SharedChecks.piece279360)).append
    (runs_good (F := file68) rfl SharedChecks.piece279488)).append
    (runs_good (F := file68) rfl SharedChecks.piece279680)).append
    (runs_good (F := file68) rfl SharedChecks.piece280640)).append
    (runs_good (F := file68) rfl SharedChecks.piece281536)).append
    (runs_good (F := file68) rfl SharedChecks.piece282496)

theorem good69 : Good file69 part69 282624 4096 :=
  ((((runs_good (F := file69) rfl SharedChecks.piece282624).append
    (runs_good (F := file69) rfl SharedChecks.piece283648)).append
    (runs_good (F := file69) rfl SharedChecks.piece284672)).append
    (runs_good (F := file69) rfl SharedChecks.piece285504)).append
    (runs_good (F := file69) rfl SharedChecks.piece286528)

theorem good70 : Good file70 part70 286720 4096 :=
  ((((runs_good (F := file70) rfl SharedChecks.piece286720).append
    (runs_good (F := file70) rfl SharedChecks.piece287744)).append
    (runs_good (F := file70) rfl SharedChecks.piece288768)).append
    (runs_good (F := file70) rfl SharedChecks.piece289600)).append
    (runs_good (F := file70) rfl SharedChecks.piece290560)

theorem good71 : Good file71 part71 290816 4096 :=
  ((((runs_good (F := file71) rfl SharedChecks.piece290816).append
    (runs_good (F := file71) rfl SharedChecks.piece291840)).append
    (runs_good (F := file71) rfl SharedChecks.piece292864)).append
    (runs_good (F := file71) rfl SharedChecks.piece293888)).append
    (runs_good (F := file71) rfl SharedChecks.piece294784)

theorem good72 : Good file72 part72 294912 4096 :=
  ((((runs_good (F := file72) rfl SharedChecks.piece294912).append
    (runs_good (F := file72) rfl SharedChecks.piece295872)).append
    (runs_good (F := file72) rfl SharedChecks.piece296896)).append
    (runs_good (F := file72) rfl SharedChecks.piece297920)).append
    (runs_good (F := file72) rfl SharedChecks.piece298496)

theorem good73 : Good file73 part73 299008 4096 :=
  ((((runs_good (F := file73) rfl SharedChecks.piece299008).append
    (runs_good (F := file73) rfl SharedChecks.piece299904)).append
    (runs_good (F := file73) rfl SharedChecks.piece300928)).append
    (runs_good (F := file73) rfl SharedChecks.piece301952)).append
    (runs_good (F := file73) rfl SharedChecks.piece302976)

theorem good74 : Good file74 part74 303104 4096 :=
  (((runs_good (F := file74) rfl SharedChecks.piece303104).append
    (runs_good (F := file74) rfl SharedChecks.piece304128)).append
    (runs_good (F := file74) rfl SharedChecks.piece305152)).append
    (runs_good (F := file74) rfl SharedChecks.piece306176)

theorem good75 : Good file75 part75 307200 4096 :=
  ((((runs_good (F := file75) rfl SharedChecks.piece307200).append
    (runs_good (F := file75) rfl SharedChecks.piece308224)).append
    (runs_good (F := file75) rfl SharedChecks.piece309248)).append
    (runs_good (F := file75) rfl SharedChecks.piece310080)).append
    (runs_good (F := file75) rfl SharedChecks.piece311104)

theorem good76 : Good file76 part76 311296 4096 :=
  ((((runs_good (F := file76) rfl SharedChecks.piece311296).append
    (runs_good (F := file76) rfl SharedChecks.piece312320)).append
    (runs_good (F := file76) rfl SharedChecks.piece313344)).append
    (runs_good (F := file76) rfl SharedChecks.piece313984)).append
    (runs_good (F := file76) rfl SharedChecks.piece314368)

theorem good77 : Good file77 part77 315392 4096 :=
  (((runs_good (F := file77) rfl SharedChecks.piece315392).append
    (runs_good (F := file77) rfl SharedChecks.piece316416)).append
    (runs_good (F := file77) rfl SharedChecks.piece317440)).append
    (runs_good (F := file77) rfl SharedChecks.piece318464)

theorem good78 : Good file78 part78 319488 4096 :=
  (((runs_good (F := file78) rfl SharedChecks.piece319488).append
    (runs_good (F := file78) rfl SharedChecks.piece320512)).append
    (runs_good (F := file78) rfl SharedChecks.piece321536)).append
    (runs_good (F := file78) rfl SharedChecks.piece322560)

theorem good79 : Good file79 part79 323584 4096 :=
  (((runs_good (F := file79) rfl SharedChecks.piece323584).append
    (runs_good (F := file79) rfl SharedChecks.piece324608)).append
    (runs_good (F := file79) rfl SharedChecks.piece325632)).append
    (runs_good (F := file79) rfl SharedChecks.piece326656)

theorem good80 : Good file80 part80 327680 4096 :=
  (((runs_good (F := file80) rfl SharedChecks.piece327680).append
    (runs_good (F := file80) rfl SharedChecks.piece328704)).append
    (runs_good (F := file80) rfl SharedChecks.piece329728)).append
    (runs_good (F := file80) rfl SharedChecks.piece330752)

theorem good81 : Good file81 part81 331776 4096 :=
  (((runs_good (F := file81) rfl SharedChecks.piece331776).append
    (runs_good (F := file81) rfl SharedChecks.piece332800)).append
    (runs_good (F := file81) rfl SharedChecks.piece333824)).append
    (runs_good (F := file81) rfl SharedChecks.piece334848)

theorem good82 : Good file82 part82 335872 4096 :=
  ((((runs_good (F := file82) rfl SharedChecks.piece335872).append
    (runs_good (F := file82) rfl SharedChecks.piece336896)).append
    (runs_good (F := file82) rfl SharedChecks.piece337920)).append
    (runs_good (F := file82) rfl SharedChecks.piece338752)).append
    (runs_good (F := file82) rfl SharedChecks.piece339648)

theorem good83 : Good file83 part83 339968 4096 :=
  (((runs_good (F := file83) rfl SharedChecks.piece339968).append
    (runs_good (F := file83) rfl SharedChecks.piece340992)).append
    (runs_good (F := file83) rfl SharedChecks.piece342016)).append
    (runs_good (F := file83) rfl SharedChecks.piece343040)

theorem good84 : Good file84 part84 344064 4096 :=
  (((runs_good (F := file84) rfl SharedChecks.piece344064).append
    (runs_good (F := file84) rfl SharedChecks.piece345088)).append
    (runs_good (F := file84) rfl SharedChecks.piece346112)).append
    (runs_good (F := file84) rfl SharedChecks.piece347136)

theorem good85 : Good file85 part85 348160 4096 :=
  ((((((((runs_good (F := file85) rfl SharedChecks.piece348160).append
    (runs_good (F := file85) rfl SharedChecks.piece349184)).append
    (runs_good (F := file85) rfl SharedChecks.piece350208)).append
    (runs_good (F := file85) rfl SharedChecks.piece350720)).append
    (runs_good (F := file85) rfl SharedChecks.piece350976)).append
    (runs_good (F := file85) rfl SharedChecks.piece351168)).append
    (runs_good (F := file85) rfl SharedChecks.piece351424)).append
    (runs_good (F := file85) rfl SharedChecks.piece351744)).append
    (runs_good (F := file85) rfl SharedChecks.piece352000)

theorem good86 : Good file86 part86 352256 4096 :=
  ((((((runs_good (F := file86) rfl SharedChecks.piece352256).append
    (runs_good (F := file86) rfl SharedChecks.piece352576)).append
    (runs_good (F := file86) rfl SharedChecks.piece352960)).append
    (runs_good (F := file86) rfl SharedChecks.piece353280)).append
    (runs_good (F := file86) rfl SharedChecks.piece353600)).append
    (runs_good (F := file86) rfl SharedChecks.piece354624)).append
    (runs_good (F := file86) rfl SharedChecks.piece355648)

theorem good87 : Good file87 part87 356352 4096 :=
  (((runs_good (F := file87) rfl SharedChecks.piece356352).append
    (runs_good (F := file87) rfl SharedChecks.piece357376)).append
    (runs_good (F := file87) rfl SharedChecks.piece358400)).append
    (runs_good (F := file87) rfl SharedChecks.piece359424)

theorem good88 : Good file88 part88 360448 4096 :=
  (((runs_good (F := file88) rfl SharedChecks.piece360448).append
    (runs_good (F := file88) rfl SharedChecks.piece361472)).append
    (runs_good (F := file88) rfl SharedChecks.piece362496)).append
    (runs_good (F := file88) rfl SharedChecks.piece363520)

theorem good89 : Good file89 part89 364544 4096 :=
  (((runs_good (F := file89) rfl SharedChecks.piece364544).append
    (runs_good (F := file89) rfl SharedChecks.piece365568)).append
    (runs_good (F := file89) rfl SharedChecks.piece366592)).append
    (runs_good (F := file89) rfl SharedChecks.piece367616)

theorem good90 : Good file90 part90 368640 4096 :=
  (((runs_good (F := file90) rfl SharedChecks.piece368640).append
    (runs_good (F := file90) rfl SharedChecks.piece369664)).append
    (runs_good (F := file90) rfl SharedChecks.piece370688)).append
    (runs_good (F := file90) rfl SharedChecks.piece371712)

theorem good91 : Good file91 part91 372736 4096 :=
  ((((((runs_good (F := file91) rfl SharedChecks.piece372736).append
    (runs_good (F := file91) rfl SharedChecks.piece373760)).append
    (runs_good (F := file91) rfl SharedChecks.piece374208)).append
    (runs_good (F := file91) rfl SharedChecks.piece374656)).append
    (runs_good (F := file91) rfl SharedChecks.piece375168)).append
    (runs_good (F := file91) rfl SharedChecks.piece375680)).append
    (runs_good (F := file91) rfl SharedChecks.piece376384)

theorem good92 : Good file92 part92 376832 4096 :=
  ((((((runs_good (F := file92) rfl SharedChecks.piece376832).append
    (runs_good (F := file92) rfl SharedChecks.piece377408)).append
    (runs_good (F := file92) rfl SharedChecks.piece378048)).append
    (runs_good (F := file92) rfl SharedChecks.piece379072)).append
    (runs_good (F := file92) rfl SharedChecks.piece379584)).append
    (runs_good (F := file92) rfl SharedChecks.piece380160)).append
    (runs_good (F := file92) rfl SharedChecks.piece380864)

theorem good93 : Good file93 part93 380928 4096 :=
  (((runs_good (F := file93) rfl SharedChecks.piece380928).append
    (runs_good (F := file93) rfl SharedChecks.piece381952)).append
    (runs_good (F := file93) rfl SharedChecks.piece382976)).append
    (runs_good (F := file93) rfl SharedChecks.piece384000)

theorem good94 : Good file94 part94 385024 4096 :=
  (((runs_good (F := file94) rfl SharedChecks.piece385024).append
    (runs_good (F := file94) rfl SharedChecks.piece386048)).append
    (runs_good (F := file94) rfl SharedChecks.piece387072)).append
    (runs_good (F := file94) rfl SharedChecks.piece388096)

theorem good95 : Good file95 part95 389120 3228 :=
  ((((runs_good (F := file95) rfl SharedChecks.piece389120).append
    (runs_good (F := file95) rfl SharedChecks.piece390144)).append
    (runs_good (F := file95) rfl SharedChecks.piece391168)).append
    (runs_good (F := file95) rfl SharedChecks.piece392192)).append
    (run_good (F := file95) rfl SharedChecks.piece392320)

/-- The records that window `j` reads. -/
def fileAt (j : ℕ) : Decode.Files :=
  match j with
  | 0 => file00
  | 1 => file01
  | 2 => file02
  | 3 => file03
  | 4 => file04
  | 5 => file05
  | 6 => file06
  | 7 => file07
  | 8 => file08
  | 9 => file09
  | 10 => file10
  | 11 => file11
  | 12 => file12
  | 13 => file13
  | 14 => file14
  | 15 => file15
  | 16 => file16
  | 17 => file17
  | 18 => file18
  | 19 => file19
  | 20 => file20
  | 21 => file21
  | 22 => file22
  | 23 => file23
  | 24 => file24
  | 25 => file25
  | 26 => file26
  | 27 => file27
  | 28 => file28
  | 29 => file29
  | 30 => file30
  | 31 => file31
  | 32 => file32
  | 33 => file33
  | 34 => file34
  | 35 => file35
  | 36 => file36
  | 37 => file37
  | 38 => file38
  | 39 => file39
  | 40 => file40
  | 41 => file41
  | 42 => file42
  | 43 => file43
  | 44 => file44
  | 45 => file45
  | 46 => file46
  | 47 => file47
  | 48 => file48
  | 49 => file49
  | 50 => file50
  | 51 => file51
  | 52 => file52
  | 53 => file53
  | 54 => file54
  | 55 => file55
  | 56 => file56
  | 57 => file57
  | 58 => file58
  | 59 => file59
  | 60 => file60
  | 61 => file61
  | 62 => file62
  | 63 => file63
  | 64 => file64
  | 65 => file65
  | 66 => file66
  | 67 => file67
  | 68 => file68
  | 69 => file69
  | 70 => file70
  | 71 => file71
  | 72 => file72
  | 73 => file73
  | 74 => file74
  | 75 => file75
  | 76 => file76
  | 77 => file77
  | 78 => file78
  | 79 => file79
  | 80 => file80
  | 81 => file81
  | 82 => file82
  | 83 => file83
  | 84 => file84
  | 85 => file85
  | 86 => file86
  | 87 => file87
  | 88 => file88
  | 89 => file89
  | 90 => file90
  | 91 => file91
  | 92 => file92
  | 93 => file93
  | 94 => file94
  | _ => file95

def partAt (j : ℕ) : ℕ → List ℕ :=
  match j with
  | 0 => part00
  | 1 => part01
  | 2 => part02
  | 3 => part03
  | 4 => part04
  | 5 => part05
  | 6 => part06
  | 7 => part07
  | 8 => part08
  | 9 => part09
  | 10 => part10
  | 11 => part11
  | 12 => part12
  | 13 => part13
  | 14 => part14
  | 15 => part15
  | 16 => part16
  | 17 => part17
  | 18 => part18
  | 19 => part19
  | 20 => part20
  | 21 => part21
  | 22 => part22
  | 23 => part23
  | 24 => part24
  | 25 => part25
  | 26 => part26
  | 27 => part27
  | 28 => part28
  | 29 => part29
  | 30 => part30
  | 31 => part31
  | 32 => part32
  | 33 => part33
  | 34 => part34
  | 35 => part35
  | 36 => part36
  | 37 => part37
  | 38 => part38
  | 39 => part39
  | 40 => part40
  | 41 => part41
  | 42 => part42
  | 43 => part43
  | 44 => part44
  | 45 => part45
  | 46 => part46
  | 47 => part47
  | 48 => part48
  | 49 => part49
  | 50 => part50
  | 51 => part51
  | 52 => part52
  | 53 => part53
  | 54 => part54
  | 55 => part55
  | 56 => part56
  | 57 => part57
  | 58 => part58
  | 59 => part59
  | 60 => part60
  | 61 => part61
  | 62 => part62
  | 63 => part63
  | 64 => part64
  | 65 => part65
  | 66 => part66
  | 67 => part67
  | 68 => part68
  | 69 => part69
  | 70 => part70
  | 71 => part71
  | 72 => part72
  | 73 => part73
  | 74 => part74
  | 75 => part75
  | 76 => part76
  | 77 => part77
  | 78 => part78
  | 79 => part79
  | 80 => part80
  | 81 => part81
  | 82 => part82
  | 83 => part83
  | 84 => part84
  | 85 => part85
  | 86 => part86
  | 87 => part87
  | 88 => part88
  | 89 => part89
  | 90 => part90
  | 91 => part91
  | 92 => part92
  | 93 => part93
  | 94 => part94
  | _ => part95

theorem good_at : ∀ j, j < 96 → Good (fileAt j) (partAt j) (4096*j) (min 4096 (392348-4096*j))
  | 0, _ => good00
  | 1, _ => good01
  | 2, _ => good02
  | 3, _ => good03
  | 4, _ => good04
  | 5, _ => good05
  | 6, _ => good06
  | 7, _ => good07
  | 8, _ => good08
  | 9, _ => good09
  | 10, _ => good10
  | 11, _ => good11
  | 12, _ => good12
  | 13, _ => good13
  | 14, _ => good14
  | 15, _ => good15
  | 16, _ => good16
  | 17, _ => good17
  | 18, _ => good18
  | 19, _ => good19
  | 20, _ => good20
  | 21, _ => good21
  | 22, _ => good22
  | 23, _ => good23
  | 24, _ => good24
  | 25, _ => good25
  | 26, _ => good26
  | 27, _ => good27
  | 28, _ => good28
  | 29, _ => good29
  | 30, _ => good30
  | 31, _ => good31
  | 32, _ => good32
  | 33, _ => good33
  | 34, _ => good34
  | 35, _ => good35
  | 36, _ => good36
  | 37, _ => good37
  | 38, _ => good38
  | 39, _ => good39
  | 40, _ => good40
  | 41, _ => good41
  | 42, _ => good42
  | 43, _ => good43
  | 44, _ => good44
  | 45, _ => good45
  | 46, _ => good46
  | 47, _ => good47
  | 48, _ => good48
  | 49, _ => good49
  | 50, _ => good50
  | 51, _ => good51
  | 52, _ => good52
  | 53, _ => good53
  | 54, _ => good54
  | 55, _ => good55
  | 56, _ => good56
  | 57, _ => good57
  | 58, _ => good58
  | 59, _ => good59
  | 60, _ => good60
  | 61, _ => good61
  | 62, _ => good62
  | 63, _ => good63
  | 64, _ => good64
  | 65, _ => good65
  | 66, _ => good66
  | 67, _ => good67
  | 68, _ => good68
  | 69, _ => good69
  | 70, _ => good70
  | 71, _ => good71
  | 72, _ => good72
  | 73, _ => good73
  | 74, _ => good74
  | 75, _ => good75
  | 76, _ => good76
  | 77, _ => good77
  | 78, _ => good78
  | 79, _ => good79
  | 80, _ => good80
  | 81, _ => good81
  | 82, _ => good82
  | 83, _ => good83
  | 84, _ => good84
  | 85, _ => good85
  | 86, _ => good86
  | 87, _ => good87
  | 88, _ => good88
  | 89, _ => good89
  | 90, _ => good90
  | 91, _ => good91
  | 92, _ => good92
  | 93, _ => good93
  | 94, _ => good94
  | 95, _ => good95
  | n+96, h => absurd h (by omega)

theorem maps_at : ∀ j, j < 96 → (fileAt j).maps = PacketJoin.mapsFile
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | 16, _ => rfl
  | 17, _ => rfl
  | 18, _ => rfl
  | 19, _ => rfl
  | 20, _ => rfl
  | 21, _ => rfl
  | 22, _ => rfl
  | 23, _ => rfl
  | 24, _ => rfl
  | 25, _ => rfl
  | 26, _ => rfl
  | 27, _ => rfl
  | 28, _ => rfl
  | 29, _ => rfl
  | 30, _ => rfl
  | 31, _ => rfl
  | 32, _ => rfl
  | 33, _ => rfl
  | 34, _ => rfl
  | 35, _ => rfl
  | 36, _ => rfl
  | 37, _ => rfl
  | 38, _ => rfl
  | 39, _ => rfl
  | 40, _ => rfl
  | 41, _ => rfl
  | 42, _ => rfl
  | 43, _ => rfl
  | 44, _ => rfl
  | 45, _ => rfl
  | 46, _ => rfl
  | 47, _ => rfl
  | 48, _ => rfl
  | 49, _ => rfl
  | 50, _ => rfl
  | 51, _ => rfl
  | 52, _ => rfl
  | 53, _ => rfl
  | 54, _ => rfl
  | 55, _ => rfl
  | 56, _ => rfl
  | 57, _ => rfl
  | 58, _ => rfl
  | 59, _ => rfl
  | 60, _ => rfl
  | 61, _ => rfl
  | 62, _ => rfl
  | 63, _ => rfl
  | 64, _ => rfl
  | 65, _ => rfl
  | 66, _ => rfl
  | 67, _ => rfl
  | 68, _ => rfl
  | 69, _ => rfl
  | 70, _ => rfl
  | 71, _ => rfl
  | 72, _ => rfl
  | 73, _ => rfl
  | 74, _ => rfl
  | 75, _ => rfl
  | 76, _ => rfl
  | 77, _ => rfl
  | 78, _ => rfl
  | 79, _ => rfl
  | 80, _ => rfl
  | 81, _ => rfl
  | 82, _ => rfl
  | 83, _ => rfl
  | 84, _ => rfl
  | 85, _ => rfl
  | 86, _ => rfl
  | 87, _ => rfl
  | 88, _ => rfl
  | 89, _ => rfl
  | 90, _ => rfl
  | 91, _ => rfl
  | 92, _ => rfl
  | 93, _ => rfl
  | 94, _ => rfl
  | 95, _ => rfl
  | n+96, h => absurd h (by omega)

end
end SharedRead.Family
