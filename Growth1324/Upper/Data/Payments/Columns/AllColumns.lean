import Growth1324.Shared.TableCommands
import Growth1324.Upper.Check.Payments.Codes.SingleCode

/-! All 78 columns of the certificate over all 16,796 states: 26 at stride 152 and 52 at stride
    480.
-/
noncomputable section
namespace PayOrig
open PayTab PayPack
local notation "N" => Tab.node
local notation "L" => Tab.leaf

noncomputable def ones152 : ℕ := rawNat% "raw/ones152.bin" 39891
noncomputable def ones480 : ℕ := rawNat% "raw/ones480.bin" 125970
noncomputable def psi00 : ℕ := rawNat% "raw/psi00.bin" 125970
noncomputable def psi01 : ℕ := rawNat% "raw/psi01.bin" 125970
noncomputable def psi02 : ℕ := rawNat% "raw/psi02.bin" 125970
noncomputable def psi03 : ℕ := rawNat% "raw/psi03.bin" 125970
noncomputable def psi04 : ℕ := rawNat% "raw/psi04.bin" 125970
noncomputable def psi05 : ℕ := rawNat% "raw/psi05.bin" 125970
noncomputable def psi06 : ℕ := rawNat% "raw/psi06.bin" 125970
noncomputable def psi07 : ℕ := rawNat% "raw/psi07.bin" 125970
noncomputable def psi08 : ℕ := rawNat% "raw/psi08.bin" 125970
noncomputable def psi09 : ℕ := rawNat% "raw/psi09.bin" 125970
noncomputable def psi10 : ℕ := rawNat% "raw/psi10.bin" 125970
noncomputable def psi11 : ℕ := rawNat% "raw/psi11.bin" 125970
noncomputable def psi12 : ℕ := rawNat% "raw/psi12.bin" 125970
noncomputable def psi13 : ℕ := rawNat% "raw/psi13.bin" 125970
noncomputable def psi14 : ℕ := rawNat% "raw/psi14.bin" 125970
noncomputable def psi15 : ℕ := rawNat% "raw/psi15.bin" 125970
noncomputable def psi16 : ℕ := rawNat% "raw/psi16.bin" 125970
noncomputable def psi17 : ℕ := rawNat% "raw/psi17.bin" 125970
noncomputable def psi18 : ℕ := rawNat% "raw/psi18.bin" 125970
noncomputable def psi19 : ℕ := rawNat% "raw/psi19.bin" 125970
noncomputable def psi20 : ℕ := rawNat% "raw/psi20.bin" 125970
noncomputable def psi21 : ℕ := rawNat% "raw/psi21.bin" 125970
noncomputable def psi22 : ℕ := rawNat% "raw/psi22.bin" 125970
noncomputable def psi23 : ℕ := rawNat% "raw/psi23.bin" 125970
noncomputable def psi24 : ℕ := rawNat% "raw/psi24.bin" 125970
noncomputable def psi25 : ℕ := rawNat% "raw/psi25.bin" 125970
noncomputable def thin00 : ℕ := rawNat% "raw/thin00.bin" 39891
noncomputable def thin01 : ℕ := rawNat% "raw/thin01.bin" 39891
noncomputable def thin02 : ℕ := rawNat% "raw/thin02.bin" 39891
noncomputable def thin03 : ℕ := rawNat% "raw/thin03.bin" 39891
noncomputable def thin04 : ℕ := rawNat% "raw/thin04.bin" 39891
noncomputable def thin05 : ℕ := rawNat% "raw/thin05.bin" 39891
noncomputable def thin06 : ℕ := rawNat% "raw/thin06.bin" 39891
noncomputable def thin07 : ℕ := rawNat% "raw/thin07.bin" 39891
noncomputable def thin08 : ℕ := rawNat% "raw/thin08.bin" 39891
noncomputable def thin09 : ℕ := rawNat% "raw/thin09.bin" 39891
noncomputable def thin10 : ℕ := rawNat% "raw/thin10.bin" 39891
noncomputable def thin11 : ℕ := rawNat% "raw/thin11.bin" 39891
noncomputable def thin12 : ℕ := rawNat% "raw/thin12.bin" 39891
noncomputable def thin13 : ℕ := rawNat% "raw/thin13.bin" 39891
noncomputable def thin14 : ℕ := rawNat% "raw/thin14.bin" 39891
noncomputable def thin15 : ℕ := rawNat% "raw/thin15.bin" 39891
noncomputable def thin16 : ℕ := rawNat% "raw/thin16.bin" 39891
noncomputable def thin17 : ℕ := rawNat% "raw/thin17.bin" 39891
noncomputable def thin18 : ℕ := rawNat% "raw/thin18.bin" 39891
noncomputable def thin19 : ℕ := rawNat% "raw/thin19.bin" 39891
noncomputable def thin20 : ℕ := rawNat% "raw/thin20.bin" 39891
noncomputable def thin21 : ℕ := rawNat% "raw/thin21.bin" 39891
noncomputable def thin22 : ℕ := rawNat% "raw/thin22.bin" 39891
noncomputable def thin23 : ℕ := rawNat% "raw/thin23.bin" 39891
noncomputable def thin24 : ℕ := rawNat% "raw/thin24.bin" 39891
noncomputable def thin25 : ℕ := rawNat% "raw/thin25.bin" 39891
noncomputable def wide00 : ℕ := rawNat% "raw/wide00.bin" 125970
noncomputable def wide01 : ℕ := rawNat% "raw/wide01.bin" 125970
noncomputable def wide02 : ℕ := rawNat% "raw/wide02.bin" 125970
noncomputable def wide03 : ℕ := rawNat% "raw/wide03.bin" 125970
noncomputable def wide04 : ℕ := rawNat% "raw/wide04.bin" 125970
noncomputable def wide05 : ℕ := rawNat% "raw/wide05.bin" 125970
noncomputable def wide06 : ℕ := rawNat% "raw/wide06.bin" 125970
noncomputable def wide07 : ℕ := rawNat% "raw/wide07.bin" 125970
noncomputable def wide08 : ℕ := rawNat% "raw/wide08.bin" 125970
noncomputable def wide09 : ℕ := rawNat% "raw/wide09.bin" 125970
noncomputable def wide10 : ℕ := rawNat% "raw/wide10.bin" 125970
noncomputable def wide11 : ℕ := rawNat% "raw/wide11.bin" 125970
noncomputable def wide12 : ℕ := rawNat% "raw/wide12.bin" 125970
noncomputable def wide13 : ℕ := rawNat% "raw/wide13.bin" 125970
noncomputable def wide14 : ℕ := rawNat% "raw/wide14.bin" 125970
noncomputable def wide15 : ℕ := rawNat% "raw/wide15.bin" 125970
noncomputable def wide16 : ℕ := rawNat% "raw/wide16.bin" 125970
noncomputable def wide17 : ℕ := rawNat% "raw/wide17.bin" 125970
noncomputable def wide18 : ℕ := rawNat% "raw/wide18.bin" 125970
noncomputable def wide19 : ℕ := rawNat% "raw/wide19.bin" 125970
noncomputable def wide20 : ℕ := rawNat% "raw/wide20.bin" 125970
noncomputable def wide21 : ℕ := rawNat% "raw/wide21.bin" 125970
noncomputable def wide22 : ℕ := rawNat% "raw/wide22.bin" 125970
noncomputable def wide23 : ℕ := rawNat% "raw/wide23.bin" 125970
noncomputable def wide24 : ℕ := rawNat% "raw/wide24.bin" 125970
noncomputable def wide25 : ℕ := rawNat% "raw/wide25.bin" 125970

noncomputable def thinT : Tab PayPack.Cell :=
  (N (N (N (N (N (L (Int.ofNat thin00,1099511627776)) (L (Int.ofNat thin01,556410450713))) (N (L
    (Int.ofNat thin02,238365852622)) (L (Int.ofNat thin03,74778475974)))) (N (N (L (Int.ofNat
    thin04,49872289356)) (L (Int.ofNat thin05,48800207104))) (N (L (Int.ofNat
    thin06,52058101827)) (L (Int.ofNat thin07,33626873470))))) (N (N (N (L (Int.ofNat
    thin08,15961550391)) (L (Int.ofNat thin09,33935033387))) (N (L (Int.ofNat thin10,8241063997))
    (L (Int.ofNat thin11,15901526717)))) (N (N (L (Int.ofNat thin12,4594139552)) (L (Int.ofNat
    thin13,7524623158))) (N (L (Int.ofNat thin14,7708878221)) (L (Int.ofNat
    thin15,5451668019)))))) (N (N (N (N (L (Int.ofNat thin16,3457313293)) (L (Int.ofNat
    thin17,3857213769))) (N (L (Int.ofNat thin18,1786414312)) (L (Int.ofNat thin19,1290247698))))
    (N (N (L (Int.ofNat thin20,1099511627776)) (L (Int.ofNat thin21,1099511627776))) (N (L
    (Int.ofNat thin22,1099511627776)) (L (Int.ofNat thin23,1099511627776))))) (N (N (N (L
    (Int.ofNat thin24,1099511627776)) (L (Int.ofNat thin25,1099511627776))) (L (0,0))) (L
    (0,0)))))

noncomputable def wideT : Tab PayPack.Cell :=
  (N (N (N (N (N (L (Int.ofNat wide00,1099511627776)) (L (Int.ofNat wide01,556410450713))) (N (L
    (Int.ofNat wide02,238365852622)) (L (Int.ofNat wide03,74778475974)))) (N (N (L (Int.ofNat
    wide04,49872289356)) (L (Int.ofNat wide05,48800207104))) (N (L (Int.ofNat
    wide06,52058101827)) (L (Int.ofNat wide07,33626873470))))) (N (N (N (L (Int.ofNat
    wide08,15961550391)) (L (Int.ofNat wide09,33935033387))) (N (L (Int.ofNat wide10,8241063997))
    (L (Int.ofNat wide11,15901526717)))) (N (N (L (Int.ofNat wide12,4594139552)) (L (Int.ofNat
    wide13,7524623158))) (N (L (Int.ofNat wide14,7708878221)) (L (Int.ofNat
    wide15,5451668019)))))) (N (N (N (N (L (Int.ofNat wide16,3457313293)) (L (Int.ofNat
    wide17,3857213769))) (N (L (Int.ofNat wide18,1786414312)) (L (Int.ofNat wide19,1290247698))))
    (N (N (L (Int.ofNat wide20,1099511627776)) (L (Int.ofNat wide21,1099511627776))) (N (L
    (Int.ofNat wide22,1099511627776)) (L (Int.ofNat wide23,1099511627776))))) (N (N (N (L
    (Int.ofNat wide24,1099511627776)) (L (Int.ofNat wide25,1099511627776))) (L (0,0))) (L
    (0,0)))))

noncomputable def psiT : Tab PayPack.Cell :=
  (N (N (N (N (N (L (Int.ofNat
    psi00,949938502805282587771391090721778746160062823884047382631053275413353138015736725045719717083850048231985643520)) (L (Int.ofNat psi01,802634060575554867338732764075628379651750665573105252431088860633232685603143280172119455222074825299032347648))) (N (L (Int.ofNat psi02,495830058248633972320546624355539850779060091054202123326490047233056052765290884814161444798902114225787291648)) (L (Int.ofNat psi03,92160879285598297251370031086227824155099245882316553343937650502938658480619573745585288291422797199251402240)))) (N (N (L (Int.ofNat psi04,98013284746939489277329731957759847495108889445403737806394137811027348585581988813860661466620644132303863808)) (L (Int.ofNat psi05,57723546212852691912770672721474397396379550620451527981411869111093443264814254290979390115465512900840313856))) (N (L (Int.ofNat psi06,79141177045599597699096496158328530405785740995233089052681985278027903260822429966522351800233802654889878016)) (L (Int.ofNat psi07,71775736128306654505306459422951174710845844424807425255212827373400136541794552567892312567127920730757121024))))) (N (N (N (L (Int.ofNat psi08,27430716397380028370396646294115612541835004228441869304556588341268250166221972707194066514219894415850461696)) (L (Int.ofNat psi09,52511631653240070214403631318410685106165101047114485417566097050222973537852000321599227336957395574840737152))) (N (L (Int.ofNat psi10,17532438986117584029873249114862763799881914638370049723035897032486650640478502679670549999165382750075570176)) (L (Int.ofNat psi11,36275429436552891812181665143256748772966010159178460445113149608985512822800036305700710430389293452216553984)))) (N (N (L (Int.ofNat psi12,9384282209055515765858819632062467310567193187812977371720010102724759988582468948604837736036066154880816576)) (L (Int.ofNat psi13,13273956194544923812399935674787833716138320156946744918951366674549264580628589265142617332618926576011983360))) (N (L (Int.ofNat psi14,16889565240812756503429065104298957302551467217999295368492332104549731563461034258943617161299818280946626176)) (L (Int.ofNat psi15,10915460117452429331924187560843846371418554432660675979817131730353140480372172976786473019065231253540418944)))))) (N (N (N (N (L (Int.ofNat psi16,8041450304552722559317531104339089900626321810034810596705651237936416831987976676880907998035290433292148736)) (L (Int.ofNat psi17,8977071775078525589004647790015640528418010813088962379510306937155312647421272067346028454394051105336360960))) (N (L (Int.ofNat psi18,3742376271288926673717803483385927637692946176542277671250089858235544806810863752245477674180916800072858624)) (L (Int.ofNat psi19,3104980881149372858832846673554043198180376648224714640865502987609277501601147749192143108949809215643911168)))) (N (N (L (Int.ofNat psi20,1805717207994601429064414681848054999448175136538214343851851708026676745912597364295385794789222987185324358656)) (L (Int.ofNat psi21,1714109320111524322733744382194252509050535829464669907601690164600973336447893350706948166847402885101702149120))) (N (L (Int.ofNat psi22,1857033015084384266214319562562809522131249815486982768166591567985965551031620683612824677199508437808095038464)) (L (Int.ofNat psi23,1827298987290086287980240994477768990708770172307566331535457315265175283329953316855443836082519093775589087744))))) (N (N (N (L (Int.ofNat psi24,1803384841423960583688063712540894983530536169639490058191548771292368671789457564945095297264897057711423330304)) (L (Int.ofNat psi25,1615925654346173284609383105301334772939198843433031671449247030759357064780424710343512635677491586576991081984))) (L (0,0))) (L (0,0)))))

noncomputable def columns : PayShare.Columns where
  wide := Int.ofNat ones480
  thin := Int.ofNat ones152
  phiWide j := wideT.get (0,0) 5 j.val
  phiThin j := thinT.get (0,0) 5 j.val
  psi j := psiT.get (0,0) 5 j.val

end PayOrig
