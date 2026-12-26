import Growth1324.Upper.Data.Copies.Windows.Part011
import Growth1324.Upper.Data.Copies.Windows.Part012
import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Check.Rows.Decode.RowDecoder

/-! The record files of the copy windows 47 to 51. A chunk that a window does not read is blank there, and
`partNN` lists the chunks with real records. -/
namespace SharedRead.Family
open PayTab (Tab)
open PacketJoin (fileOf mapsFile)
open WindowRaw
noncomputable section

def edge47 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00752) (.leaf edge00753)) (.node (.leaf edge00754) (.leaf edge00755))) (.node (.node (.leaf edge00756) (.leaf edge00757)) (.node (.leaf edge00758) (.leaf edge00759)))) (.node (.node (.node (.leaf edge00760) (.leaf edge00761)) (.node (.leaf edge00762) (.leaf edge00763))) (.node (.node (.leaf edge00764) (.leaf edge00765)) (.node (.leaf edge00766) (.leaf edge00767))))))))) (.leaf 0))) (.leaf 0)

def start47 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf start00094) (.leaf start00095)))))) (.leaf 0))) (.leaf 0)

def cstart47 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf cstart00094) (.leaf cstart00095)))))) (.leaf 0))) (.leaf 0)

def out47 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out10207)))))) (.node (.node (.node (.node (.node (.leaf out10208) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.node (.node (.node (.leaf 0) (.node (.leaf out10226) (.leaf out10227))) (.node (.node (.leaf out10228) (.leaf 0)) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf out10234) (.leaf out10235))) (.node (.node (.leaf out10236) (.leaf 0)) (.leaf 0))))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out10243))) (.node (.node (.leaf 0) (.leaf out10245)) (.node (.leaf 0) (.leaf out10247)))) (.node (.node (.node (.leaf 0) (.leaf out10249)) (.node (.leaf 0) (.leaf out10251))) (.node (.node (.leaf out10252) (.leaf 0)) (.node (.leaf out10254) (.leaf out10255))))) (.node (.node (.node (.node (.leaf out10256) (.leaf 0)) (.node (.leaf out10258) (.leaf 0))) (.node (.node (.leaf out10260) (.leaf 0)) (.leaf 0))) (.node (.node (.node (.leaf 0) (.leaf out10265)) (.node (.leaf out10266) (.leaf out10267))) (.node (.node (.leaf out10268) (.leaf out10269)) (.node (.leaf out10270) (.leaf out10271)))))) (.node (.node (.node (.node (.node (.leaf out10272) (.leaf out10273)) (.node (.leaf out10274) (.leaf out10275))) (.node (.node (.leaf 0) (.leaf out10277)) (.node (.leaf out10278) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out10285)) (.node (.leaf out10286) (.leaf 0))))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out10294) (.leaf out10295)))) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out10302) (.leaf out10303))))))) (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out10311)))) (.leaf 0)) (.node (.node (.leaf 0) (.node (.node (.leaf out10324) (.leaf out10325)) (.leaf 0))) (.node (.leaf 0) (.node (.node (.leaf out10332) (.leaf out10333)) (.leaf 0))))) (.node (.node (.node (.leaf 0) (.node (.node (.leaf out10340) (.leaf out10341)) (.leaf 0))) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out10349)) (.node (.leaf out10350) (.leaf 0))))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out10358) (.leaf 0)))) (.leaf 0))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf out10370) (.leaf out10371))) (.leaf 0)) (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out10379))) (.node (.node (.leaf out10380) (.leaf 0)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out10387))) (.node (.node (.leaf out10388) (.leaf 0)) (.leaf 0))) (.node (.leaf 0) (.node (.node (.leaf out10396) (.leaf 0)) (.leaf 0))))) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0))

def copy47 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf copy00722) (.leaf copy00723))) (.node (.node (.leaf copy00724) (.leaf copy00725)) (.node (.leaf copy00726) (.leaf copy00727)))) (.node (.node (.node (.leaf copy00728) (.leaf copy00729)) (.node (.leaf copy00730) (.leaf copy00731))) (.node (.node (.leaf copy00732) (.leaf copy00733)) (.node (.leaf copy00734) (.leaf copy00735)))))) (.node (.node (.node (.node (.node (.leaf copy00736) (.leaf copy00737)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))))) (.leaf 0))) (.leaf 0)

def file47 : Decode.Files where
  edge := fileOf 392348 256 11 edge47
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start47
  out := fileOf 1043642 64 14 out47
  cstart := fileOf 392349 2048 8 cstart47
  copy := fileOf 74685 64 11 copy47
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part47 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767]
  | 2 => [94,95]
  | 3 => [10207,10208,10226,10227,10228,10234,10235,10236,10243,10245,10247,10249,10251,10252,10254,10255,10256,10258,10260,10265,10266,10267,10268,10269,10270,10271,10272,10273,10274,10275,10277,10278,10285,10286,10294,10295,10302,10303,10311,10324,10325,10332,10333,10340,10341,10349,10350,10358,10370,10371,10379,10380,10387,10388,10396]
  | 4 => [94,95]
  | 5 => [722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737]
  | _ => []

def edge48 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf edge00768) (.leaf edge00769)) (.node (.leaf edge00770) (.leaf edge00771))) (.node (.node (.leaf edge00772) (.leaf edge00773)) (.node (.leaf edge00774) (.leaf edge00775)))) (.node (.node (.node (.leaf edge00776) (.leaf edge00777)) (.node (.leaf edge00778) (.leaf edge00779))) (.node (.node (.leaf edge00780) (.leaf edge00781)) (.node (.leaf edge00782) (.leaf edge00783))))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)

def start48 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf start00096) (.leaf start00097)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)

def cstart48 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf cstart00096) (.leaf cstart00097)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)

def out48 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf out10409)) (.node (.leaf out10410) (.leaf out10411))) (.leaf 0))) (.node (.node (.node (.leaf 0) (.node (.leaf out10418) (.leaf 0))) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out10431))))))) (.node (.node (.node (.node (.node (.node (.leaf out10432) (.leaf out10433)) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out10445)) (.leaf 0)))) (.leaf 0)) (.node (.node (.node (.node (.node (.leaf out10464) (.leaf out10465)) (.node (.leaf out10466) (.leaf 0))) (.leaf 0)) (.node (.node (.node (.leaf out10472) (.leaf out10473)) (.node (.leaf out10474) (.leaf 0))) (.leaf 0))) (.node (.node (.node (.node (.leaf out10480) (.leaf out10481)) (.leaf 0)) (.leaf 0)) (.node (.node (.node (.leaf 0) (.leaf out10489)) (.node (.leaf out10490) (.leaf 0))) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf out10497)) (.node (.leaf out10498) (.leaf 0))) (.leaf 0)) (.node (.node (.leaf 0) (.node (.leaf out10506) (.leaf 0))) (.leaf 0))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out10519)))) (.node (.node (.node (.leaf out10520) (.leaf out10521)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out10527)))))) (.node (.node (.node (.node (.node (.leaf out10528) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out10535)))) (.node (.node (.node (.leaf out10536) (.leaf out10537)) (.leaf 0)) (.leaf 0))) (.node (.node (.node (.node (.leaf 0) (.leaf out10545)) (.node (.leaf out10546) (.leaf 0))) (.leaf 0)) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out10557)) (.node (.leaf out10558) (.leaf out10559))))))) (.node (.node (.node (.node (.node (.node (.leaf out10560) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf out10566) (.leaf out10567)))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0))

def copy48 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf 0) (.leaf copy00737)) (.node (.leaf copy00738) (.leaf copy00739))) (.node (.node (.leaf copy00740) (.leaf copy00741)) (.node (.leaf copy00742) (.leaf copy00743)))) (.node (.node (.node (.leaf copy00744) (.leaf copy00745)) (.node (.leaf copy00746) (.leaf 0))) (.leaf 0))) (.leaf 0))))) (.leaf 0))) (.leaf 0)

def file48 : Decode.Files where
  edge := fileOf 392348 256 11 edge48
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start48
  out := fileOf 1043642 64 14 out48
  cstart := fileOf 392349 2048 8 cstart48
  copy := fileOf 74685 64 11 copy48
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part48 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [768,769,770,771,772,773,774,775,776,777,778,779,780,781,782,783]
  | 2 => [96,97]
  | 3 => [10409,10410,10411,10418,10431,10432,10433,10445,10464,10465,10466,10472,10473,10474,10480,10481,10489,10490,10497,10498,10506,10519,10520,10521,10527,10528,10535,10536,10537,10545,10546,10557,10558,10559,10560,10566,10567]
  | 4 => [96,97]
  | 5 => [737,738,739,740,741,742,743,744,745,746]
  | _ => []

def edge49 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00784) (.leaf edge00785)) (.node (.leaf edge00786) (.leaf edge00787))) (.node (.node (.leaf edge00788) (.leaf edge00789)) (.node (.leaf edge00790) (.leaf edge00791)))) (.node (.node (.node (.leaf edge00792) (.leaf edge00793)) (.node (.leaf edge00794) (.leaf edge00795))) (.node (.node (.leaf edge00796) (.leaf edge00797)) (.node (.leaf edge00798) (.leaf edge00799)))))) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)

def start49 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf start00098) (.leaf start00099))) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)

def cstart49 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf 0) (.node (.leaf cstart00098) (.leaf cstart00099))) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)

def out49 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out10579))) (.node (.node (.leaf out10580) (.leaf out10581)) (.node (.leaf out10582) (.leaf 0)))) (.leaf 0))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf out10593)) (.node (.leaf out10594) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.node (.node (.leaf 0) (.node (.node (.leaf out10612) (.leaf out10613)) (.node (.leaf out10614) (.leaf 0)))) (.node (.leaf 0) (.node (.node (.leaf out10620) (.leaf out10621)) (.node (.leaf out10622) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out10630) (.leaf 0)))) (.leaf 0)) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out10643))) (.leaf 0)) (.leaf 0))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf out10657)) (.node (.leaf out10658) (.leaf 0))) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out10670) (.leaf 0))))) (.leaf 0))) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf out10690) (.leaf out10691))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))))) (.leaf 0)) (.leaf 0))) (.leaf 0))

def copy49 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf copy00746) (.leaf copy00747))) (.node (.node (.leaf copy00748) (.leaf copy00749)) (.leaf 0)))) (.leaf 0))))) (.leaf 0))) (.leaf 0)

def file49 : Decode.Files where
  edge := fileOf 392348 256 11 edge49
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start49
  out := fileOf 1043642 64 14 out49
  cstart := fileOf 392349 2048 8 cstart49
  copy := fileOf 74685 64 11 copy49
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part49 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [784,785,786,787,788,789,790,791,792,793,794,795,796,797,798,799]
  | 2 => [98,99]
  | 3 => [10579,10580,10581,10582,10593,10594,10612,10613,10614,10620,10621,10622,10630,10643,10657,10658,10670,10690,10691]
  | 4 => [98,99]
  | 5 => [746,747,748,749]
  | _ => []

def edge50 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.node (.node (.leaf edge00800) (.leaf edge00801)) (.node (.leaf edge00802) (.leaf edge00803))) (.node (.node (.leaf edge00804) (.leaf edge00805)) (.node (.leaf edge00806) (.leaf edge00807)))) (.node (.node (.node (.leaf edge00808) (.leaf edge00809)) (.node (.leaf edge00810) (.leaf edge00811))) (.node (.node (.leaf edge00812) (.leaf edge00813)) (.node (.leaf edge00814) (.leaf edge00815))))) (.leaf 0))) (.leaf 0)) (.leaf 0)))) (.leaf 0)

def start50 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf start00100) (.leaf start00101)) (.leaf 0))) (.leaf 0)) (.leaf 0)))) (.leaf 0)

def cstart50 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.leaf cstart00100) (.leaf cstart00101)) (.leaf 0))) (.leaf 0)) (.leaf 0)))) (.leaf 0)

def out50 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out10702) (.leaf 0))))) (.node (.node (.node (.node (.leaf out10704) (.leaf out10705)) (.node (.leaf out10706) (.leaf 0))) (.node (.node (.leaf 0) (.leaf out10709)) (.leaf 0))) (.node (.leaf 0) (.node (.node (.leaf out10716) (.leaf out10717)) (.node (.leaf out10718) (.leaf out10719)))))) (.node (.leaf 0) (.node (.node (.node (.node (.leaf out10736) (.leaf out10737)) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out10749)) (.node (.leaf out10750) (.leaf out10751)))))))))) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out10781)) (.node (.leaf out10782) (.leaf out10783)))))) (.node (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out10789)) (.node (.leaf out10790) (.leaf out10791)))) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf out10797)) (.node (.leaf out10798) (.leaf 0))))) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf out10806) (.leaf out10807)))) (.node (.node (.node (.leaf out10808) (.leaf out10809)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf out10814) (.leaf out10815))))))) (.node (.node (.node (.node (.node (.node (.leaf out10816) (.leaf 0)) (.leaf 0)) (.node (.leaf 0) (.node (.leaf 0) (.leaf out10823)))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.leaf 0))) (.leaf 0))

def copy50 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf copy00749)) (.node (.leaf copy00750) (.leaf copy00751))))) (.node (.node (.node (.node (.leaf copy00752) (.leaf copy00753)) (.node (.leaf copy00754) (.leaf copy00755))) (.leaf 0)) (.leaf 0)))))) (.leaf 0))) (.leaf 0)

def file50 : Decode.Files where
  edge := fileOf 392348 256 11 edge50
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start50
  out := fileOf 1043642 64 14 out50
  cstart := fileOf 392349 2048 8 cstart50
  copy := fileOf 74685 64 11 copy50
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part50 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [800,801,802,803,804,805,806,807,808,809,810,811,812,813,814,815]
  | 2 => [100,101]
  | 3 => [10702,10704,10705,10706,10709,10716,10717,10718,10719,10736,10737,10749,10750,10751,10781,10782,10783,10789,10790,10791,10797,10798,10806,10807,10808,10809,10814,10815,10816,10823]
  | 4 => [100,101]
  | 5 => [749,750,751,752,753,754,755]
  | _ => []

def edge51 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.node (.leaf edge00816) (.leaf edge00817)) (.node (.leaf edge00818) (.leaf edge00819))) (.node (.node (.leaf edge00820) (.leaf edge00821)) (.node (.leaf edge00822) (.leaf edge00823)))) (.node (.node (.node (.leaf edge00824) (.leaf edge00825)) (.node (.leaf edge00826) (.leaf edge00827))) (.node (.node (.leaf edge00828) (.leaf edge00829)) (.node (.leaf edge00830) (.leaf edge00831))))))) (.leaf 0)) (.leaf 0)))) (.leaf 0)

def start51 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf start00102) (.leaf start00103)))) (.leaf 0)) (.leaf 0)))) (.leaf 0)

def cstart51 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf cstart00102) (.leaf cstart00103)))) (.leaf 0)) (.leaf 0)))) (.leaf 0)

def out51 : Tab ℕ :=
  .node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.leaf out10825)) (.node (.leaf out10826) (.leaf 0))) (.node (.node (.leaf out10828) (.leaf out10829)) (.node (.leaf 0) (.leaf out10831))))) (.node (.node (.node (.leaf 0) (.node (.leaf out10834) (.leaf 0))) (.node (.leaf 0) (.node (.leaf out10838) (.leaf out10839)))) (.node (.node (.node (.leaf out10840) (.leaf 0)) (.node (.leaf out10842) (.leaf 0))) (.node (.node (.leaf out10844) (.leaf out10845)) (.node (.leaf out10846) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf out10849)) (.node (.leaf 0) (.leaf out10851))) (.node (.leaf 0) (.node (.leaf 0) (.leaf out10855)))) (.node (.node (.node (.leaf 0) (.leaf out10857)) (.node (.leaf out10858) (.leaf out10859))) (.node (.node (.leaf 0) (.leaf out10861)) (.leaf 0)))) (.node (.node (.node (.node (.leaf out10864) (.leaf 0)) (.node (.leaf out10866) (.leaf out10867))) (.node (.node (.leaf out10868) (.leaf 0)) (.node (.leaf 0) (.leaf out10871)))) (.node (.node (.node (.leaf out10872) (.leaf out10873)) (.leaf 0)) (.node (.node (.leaf 0) (.leaf out10877)) (.node (.leaf 0) (.leaf out10879)))))))) (.node (.node (.node (.node (.node (.leaf 0) (.node (.node (.leaf out10884) (.leaf 0)) (.leaf 0))) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf out10895))))) (.node (.node (.node (.node (.leaf out10896) (.leaf out10897)) (.node (.leaf out10898) (.leaf out10899))) (.node (.node (.leaf out10900) (.leaf out10901)) (.node (.leaf out10902) (.leaf 0)))) (.node (.node (.node (.leaf out10904) (.leaf out10905)) (.node (.leaf out10906) (.leaf out10907))) (.node (.node (.leaf out10908) (.leaf out10909)) (.node (.leaf 0) (.leaf out10911)))))) (.node (.node (.node (.node (.node (.leaf out10912) (.leaf out10913)) (.node (.leaf out10914) (.leaf out10915))) (.node (.node (.leaf out10916) (.leaf out10917)) (.node (.leaf out10918) (.leaf out10919)))) (.node (.node (.node (.leaf out10920) (.leaf out10921)) (.node (.leaf out10922) (.leaf out10923))) (.node (.node (.leaf out10924) (.leaf out10925)) (.node (.leaf out10926) (.leaf 0))))) (.node (.node (.node (.leaf 0) (.node (.leaf out10930) (.leaf out10931))) (.leaf 0)) (.node (.node (.leaf 0) (.node (.leaf out10938) (.leaf out10939))) (.leaf 0))))) (.node (.node (.node (.node (.node (.leaf 0) (.node (.leaf out10946) (.leaf out10947))) (.leaf 0)) (.node (.node (.leaf 0) (.node (.leaf out10954) (.leaf out10955))) (.node (.node (.leaf out10956) (.leaf 0)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf out10963))) (.node (.node (.leaf out10964) (.leaf 0)) (.leaf 0))) (.node (.leaf 0) (.node (.node (.leaf out10972) (.leaf 0)) (.leaf 0))))) (.leaf 0)))) (.leaf 0))) (.leaf 0))) (.leaf 0))

def copy51 : Tab ℕ :=
  .node (.node (.leaf 0) (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf copy00755))) (.node (.node (.leaf copy00756) (.leaf copy00757)) (.node (.leaf copy00758) (.leaf copy00759)))) (.node (.node (.node (.leaf copy00760) (.leaf copy00761)) (.node (.leaf copy00762) (.leaf copy00763))) (.node (.node (.leaf copy00764) (.leaf copy00765)) (.node (.leaf copy00766) (.leaf copy00767))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf copy00768) (.leaf copy00769)) (.node (.leaf copy00770) (.leaf copy00771))) (.node (.node (.leaf copy00772) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.leaf 0)

def file51 : Decode.Files where
  edge := fileOf 392348 256 11 edge51
  gauge := ⟨392348,1024,fun _ => 0⟩
  start := fileOf 392349 2048 8 start51
  out := fileOf 1043642 64 14 out51
  cstart := fileOf 392349 2048 8 cstart51
  copy := fileOf 74685 64 11 copy51
  label := ⟨6918,64,fun _ => 0⟩
  labc := ⟨6919,2048,fun _ => 0⟩
  maps := mapsFile

def part51 (i : ℕ) : List ℕ :=
  match i with
  | 0 => [816,817,818,819,820,821,822,823,824,825,826,827,828,829,830,831]
  | 2 => [102,103]
  | 3 => [10825,10826,10828,10829,10831,10834,10838,10839,10840,10842,10844,10845,10846,10849,10851,10855,10857,10858,10859,10861,10864,10866,10867,10868,10871,10872,10873,10877,10879,10884,10895,10896,10897,10898,10899,10900,10901,10902,10904,10905,10906,10907,10908,10909,10911,10912,10913,10914,10915,10916,10917,10918,10919,10920,10921,10922,10923,10924,10925,10926,10930,10931,10938,10939,10946,10947,10954,10955,10956,10963,10964,10972]
  | 4 => [102,103]
  | 5 => [755,756,757,758,759,760,761,762,763,764,765,766,767,768,769,770,771,772]
  | _ => []

end
end SharedRead.Family
