import Growth1324.Shared.TableCommands
import Growth1324.Upper.Check.Payments.Codes.SingleCode

/-! The words of the labels that the sixteen codes use, over all 16,796 states at stride 152.
-/
noncomputable section
namespace PayOrig
open PayTab PayPack
local notation "N" => Tab.node
local notation "L" => Tab.leaf

noncomputable def label0001 : ℕ := rawNat% "raw/label0001.bin" 39891
noncomputable def label0002 : ℕ := rawNat% "raw/label0002.bin" 39891
noncomputable def label0003 : ℕ := rawNat% "raw/label0003.bin" 39891
noncomputable def label0004 : ℕ := rawNat% "raw/label0004.bin" 39891
noncomputable def label0005 : ℕ := rawNat% "raw/label0005.bin" 39891
noncomputable def label0006 : ℕ := rawNat% "raw/label0006.bin" 39891
noncomputable def label0007 : ℕ := rawNat% "raw/label0007.bin" 39891
noncomputable def label0008 : ℕ := rawNat% "raw/label0008.bin" 39891
noncomputable def label0009 : ℕ := rawNat% "raw/label0009.bin" 39891
noncomputable def label0010 : ℕ := rawNat% "raw/label0010.bin" 39891
noncomputable def label0011 : ℕ := rawNat% "raw/label0011.bin" 39891
noncomputable def label0019 : ℕ := rawNat% "raw/label0019.bin" 39891
noncomputable def label0021 : ℕ := rawNat% "raw/label0021.bin" 39891
noncomputable def label0061 : ℕ := rawNat% "raw/label0061.bin" 39891
noncomputable def label0062 : ℕ := rawNat% "raw/label0062.bin" 39891
noncomputable def label0063 : ℕ := rawNat% "raw/label0063.bin" 39891
noncomputable def label0204 : ℕ := rawNat% "raw/label0204.bin" 39891
noncomputable def label0205 : ℕ := rawNat% "raw/label0205.bin" 39891
noncomputable def label0215 : ℕ := rawNat% "raw/label0215.bin" 39891
noncomputable def label0219 : ℕ := rawNat% "raw/label0219.bin" 39891
noncomputable def label0579 : ℕ := rawNat% "raw/label0579.bin" 39891
noncomputable def label0825 : ℕ := rawNat% "raw/label0825.bin" 39891
noncomputable def label0884 : ℕ := rawNat% "raw/label0884.bin" 39891
noncomputable def label0885 : ℕ := rawNat% "raw/label0885.bin" 39891
noncomputable def label1382 : ℕ := rawNat% "raw/label1382.bin" 39891
noncomputable def label1383 : ℕ := rawNat% "raw/label1383.bin" 39891
noncomputable def label1528 : ℕ := rawNat% "raw/label1528.bin" 39891
noncomputable def label1608 : ℕ := rawNat% "raw/label1608.bin" 39891
noncomputable def label1618 : ℕ := rawNat% "raw/label1618.bin" 39891
noncomputable def label1619 : ℕ := rawNat% "raw/label1619.bin" 39891
noncomputable def label1759 : ℕ := rawNat% "raw/label1759.bin" 39891
noncomputable def label1861 : ℕ := rawNat% "raw/label1861.bin" 39891
noncomputable def label1888 : ℕ := rawNat% "raw/label1888.bin" 39891
noncomputable def label1895 : ℕ := rawNat% "raw/label1895.bin" 39891
noncomputable def label1897 : ℕ := rawNat% "raw/label1897.bin" 39891
noncomputable def label2810 : ℕ := rawNat% "raw/label2810.bin" 39891
noncomputable def label2811 : ℕ := rawNat% "raw/label2811.bin" 39891
noncomputable def label2812 : ℕ := rawNat% "raw/label2812.bin" 39891
noncomputable def label2813 : ℕ := rawNat% "raw/label2813.bin" 39891
noncomputable def label2814 : ℕ := rawNat% "raw/label2814.bin" 39891
noncomputable def label2850 : ℕ := rawNat% "raw/label2850.bin" 39891
noncomputable def label2851 : ℕ := rawNat% "raw/label2851.bin" 39891
noncomputable def label3166 : ℕ := rawNat% "raw/label3166.bin" 39891
noncomputable def label3180 : ℕ := rawNat% "raw/label3180.bin" 39891
noncomputable def label3185 : ℕ := rawNat% "raw/label3185.bin" 39891
noncomputable def label3186 : ℕ := rawNat% "raw/label3186.bin" 39891
noncomputable def label3615 : ℕ := rawNat% "raw/label3615.bin" 39891
noncomputable def label3616 : ℕ := rawNat% "raw/label3616.bin" 39891
noncomputable def label3617 : ℕ := rawNat% "raw/label3617.bin" 39891
noncomputable def label3618 : ℕ := rawNat% "raw/label3618.bin" 39891
noncomputable def label3627 : ℕ := rawNat% "raw/label3627.bin" 39891
noncomputable def label3629 : ℕ := rawNat% "raw/label3629.bin" 39891
noncomputable def label4043 : ℕ := rawNat% "raw/label4043.bin" 39891
noncomputable def label4175 : ℕ := rawNat% "raw/label4175.bin" 39891
noncomputable def label4176 : ℕ := rawNat% "raw/label4176.bin" 39891
noncomputable def label4177 : ℕ := rawNat% "raw/label4177.bin" 39891
noncomputable def label4178 : ℕ := rawNat% "raw/label4178.bin" 39891
noncomputable def label4179 : ℕ := rawNat% "raw/label4179.bin" 39891
noncomputable def label4239 : ℕ := rawNat% "raw/label4239.bin" 39891
noncomputable def label4668 : ℕ := rawNat% "raw/label4668.bin" 39891
noncomputable def label4800 : ℕ := rawNat% "raw/label4800.bin" 39891
noncomputable def label4842 : ℕ := rawNat% "raw/label4842.bin" 39891
noncomputable def label4856 : ℕ := rawNat% "raw/label4856.bin" 39891
noncomputable def label4861 : ℕ := rawNat% "raw/label4861.bin" 39891
noncomputable def label4863 : ℕ := rawNat% "raw/label4863.bin" 39891
noncomputable def label4864 : ℕ := rawNat% "raw/label4864.bin" 39891
noncomputable def label4865 : ℕ := rawNat% "raw/label4865.bin" 39891
noncomputable def label5670 : ℕ := rawNat% "raw/label5670.bin" 39891
noncomputable def label5903 : ℕ := rawNat% "raw/label5903.bin" 39891
noncomputable def label5971 : ℕ := rawNat% "raw/label5971.bin" 39891
noncomputable def label5972 : ℕ := rawNat% "raw/label5972.bin" 39891
noncomputable def label5979 : ℕ := rawNat% "raw/label5979.bin" 39891
noncomputable def label5980 : ℕ := rawNat% "raw/label5980.bin" 39891
noncomputable def label6294 : ℕ := rawNat% "raw/label6294.bin" 39891
noncomputable def label6295 : ℕ := rawNat% "raw/label6295.bin" 39891
noncomputable def label6659 : ℕ := rawNat% "raw/label6659.bin" 39891
noncomputable def label6660 : ℕ := rawNat% "raw/label6660.bin" 39891
noncomputable def label6661 : ℕ := rawNat% "raw/label6661.bin" 39891
noncomputable def label6677 : ℕ := rawNat% "raw/label6677.bin" 39891
noncomputable def label6678 : ℕ := rawNat% "raw/label6678.bin" 39891

noncomputable def wordT : Tab PayPack.Cell :=
  (N (N (N (N (N (N (N (N (N (N (N (N (N (L (0,0)) (L (Int.ofNat
    label0001,1634002444275027998790201))) (N (L (Int.ofNat label0002,1717483337358012783612090))
    (L (Int.ofNat label0003,1769704115288860363701173)))) (N (N (L (Int.ofNat
    label0004,1842815073050766322760111)) (L (Int.ofNat label0005,1888370066857139504219591))) (N
    (L (Int.ofNat label0006,1896582820529291648572244)) (L (Int.ofNat
    label0007,1882276677345229062656273))))) (N (N (N (L (Int.ofNat
    label0008,1894900704030317443087375)) (L (Int.ofNat label0009,1902194578060271936401924))) (N
    (L (Int.ofNat label0010,1912793434879069224385357)) (L (Int.ofNat
    label0011,1917795859651305033605794)))) (L (0,0)))) (N (N (N (L (0,0)) (N (L (0,0)) (L
    (Int.ofNat label0019,1904513362903108185567081)))) (N (N (L (0,0)) (L (Int.ofNat
    label0021,1936294813699957692199578))) (L (0,0)))) (L (0,0)))) (N (L (0,0)) (N (L (0,0)) (N
    (L (0,0)) (N (N (L (0,0)) (L (Int.ofNat label0061,1899128584110830461368925))) (N (L
    (Int.ofNat label0062,1903980096140460510246699)) (L (Int.ofNat
    label0063,1917491253022179593848004)))))))) (L (0,0))) (N (L (0,0)) (N (N (N (L (0,0)) (N (L
    (0,0)) (N (N (L (Int.ofNat label0204,1885776681740702733789018)) (L (Int.ofNat
    label0205,1897324688232564043973557))) (L (0,0))))) (N (N (L (0,0)) (N (L (0,0)) (N (L (0,0))
    (L (Int.ofNat label0215,1907030481459702480748776))))) (N (N (L (0,0)) (N (L (0,0)) (L
    (Int.ofNat label0219,1931444585439275968218649)))) (L (0,0))))) (L (0,0))))) (L (0,0))) (N (N
    (N (L (0,0)) (N (N (N (N (N (L (0,0)) (N (L (0,0)) (L (Int.ofNat
    label0579,1894993768224878508284218)))) (L (0,0))) (L (0,0))) (L (0,0))) (L (0,0)))) (L
    (0,0))) (N (N (N (L (0,0)) (N (L (0,0)) (N (L (0,0)) (N (N (N (L (0,0)) (L (Int.ofNat
    label0825,1898035837503273029219073))) (L (0,0))) (L (0,0)))))) (N (L (0,0)) (N (L (0,0)) (N
    (N (L (0,0)) (N (N (L (Int.ofNat label0884,1907752578275472531811223)) (L (Int.ofNat
    label0885,1887874409576726794042261))) (L (0,0)))) (L (0,0)))))) (L (0,0))))) (N (N (L (0,0))
    (N (N (L (0,0)) (N (L (0,0)) (N (N (N (L (0,0)) (N (L (0,0)) (N (L (Int.ofNat
    label1382,1886640809030384694106083)) (L (Int.ofNat label1383,1891116490505604546045691)))))
    (L (0,0))) (L (0,0))))) (N (L (0,0)) (N (L (0,0)) (N (L (0,0)) (N (L (0,0)) (N (N (N (L
    (Int.ofNat label1528,1886183614920318116686691)) (L (0,0))) (L (0,0))) (L (0,0))))))))) (N (N
    (N (L (0,0)) (N (N (N (L (0,0)) (N (N (N (L (Int.ofNat label1608,1908026847284710878556045))
    (L (0,0))) (L (0,0))) (L (0,0)))) (N (N (N (L (0,0)) (N (L (Int.ofNat
    label1618,1899238445961721951647568)) (L (Int.ofNat label1619,1873867568202001811982679))))
    (L (0,0))) (L (0,0)))) (L (0,0)))) (N (L (0,0)) (N (N (L (0,0)) (N (L (0,0)) (N (L (0,0)) (N
    (L (0,0)) (N (L (0,0)) (L (Int.ofNat label1759,1884237946390085760046957))))))) (L (0,0)))))
    (N (N (L (0,0)) (N (N (N (N (L (0,0)) (N (N (L (0,0)) (L (Int.ofNat
    label1861,1905502501231707589834886))) (L (0,0)))) (L (0,0))) (L (0,0))) (N (N (N (N (N (L
    (Int.ofNat label1888,1908577506344256938286391)) (L (0,0))) (L (0,0))) (N (L (0,0)) (N (L
    (0,0)) (L (Int.ofNat label1895,1904080322467238277326974))))) (N (N (N (L (0,0)) (L
    (Int.ofNat label1897,1899985158237632658493214))) (L (0,0))) (L (0,0)))) (L (0,0))))) (L
    (0,0)))))) (N (N (L (0,0)) (N (N (L (0,0)) (N (L (0,0)) (N (L (0,0)) (N (L (0,0)) (N (L
    (0,0)) (N (N (L (0,0)) (N (L (Int.ofNat label2810,1844935474356429982719792)) (L (Int.ofNat
    label2811,1878818283860959890354496)))) (N (N (L (Int.ofNat
    label2812,1884671602697803708922022)) (L (Int.ofNat label2813,1877340767430830191283251))) (N
    (L (Int.ofNat label2814,1887015809710041750015491)) (L (0,0)))))))))) (N (N (N (L (0,0)) (N
    (N (N (N (L (0,0)) (N (L (Int.ofNat label2850,1907278397042638635846996)) (L (Int.ofNat
    label2851,1889098669132444181484376)))) (L (0,0))) (L (0,0))) (L (0,0)))) (L (0,0))) (L
    (0,0))))) (N (N (N (N (L (0,0)) (N (N (L (0,0)) (N (L (0,0)) (N (L (0,0)) (N (L (0,0)) (N (L
    (Int.ofNat label3166,1884632173082323222738054)) (L (0,0))))))) (N (N (L (0,0)) (N (L (0,0))
    (N (N (L (Int.ofNat label3180,1893741067036033466795996)) (L (0,0))) (L (0,0))))) (N (N (N (N
    (L (0,0)) (L (Int.ofNat label3185,1887443795407037792394606))) (N (L (Int.ofNat
    label3186,1863609711087186892639662)) (L (0,0)))) (L (0,0))) (L (0,0)))))) (L (0,0))) (L
    (0,0))) (N (N (N (N (N (L (0,0)) (N (L (0,0)) (N (L (0,0)) (N (L (0,0)) (N (L (0,0)) (L
    (Int.ofNat label3615,1870809880492915706841429))))))) (N (N (N (N (N (L (Int.ofNat
    label3616,1870508435505584578254936)) (L (Int.ofNat label3617,1880542588437705066894257))) (N
    (L (Int.ofNat label3618,1888186174392999776914133)) (L (0,0)))) (L (0,0))) (N (N (L (0,0)) (N
    (L (0,0)) (L (Int.ofNat label3627,1891400780675690725974863)))) (N (N (L (0,0)) (L (Int.ofNat
    label3629,1901293600074214821035156))) (L (0,0))))) (L (0,0)))) (L (0,0))) (L (0,0))) (N (L
    (0,0)) (N (L (0,0)) (N (N (N (L (0,0)) (N (N (L (0,0)) (N (L (0,0)) (L (Int.ofNat
    label4043,1850068030695578247489487)))) (L (0,0)))) (L (0,0))) (L (0,0))))))))) (N (N (N (N
    (N (N (L (0,0)) (N (N (N (L (0,0)) (N (L (0,0)) (N (L (0,0)) (N (L (0,0)) (L (Int.ofNat
    label4175,1850896963449658830964358)))))) (N (N (N (N (L (Int.ofNat
    label4176,1884629471558398428814672)) (L (Int.ofNat label4177,1876771861591678478141023))) (N
    (L (Int.ofNat label4178,1860901423932577641407537)) (L (Int.ofNat
    label4179,1876086553155594100324527)))) (L (0,0))) (L (0,0)))) (L (0,0)))) (N (N (N (N (L
    (0,0)) (N (L (0,0)) (N (L (0,0)) (N (L (0,0)) (L (Int.ofNat
    label4239,1841523604202466077006870)))))) (L (0,0))) (L (0,0))) (L (0,0)))) (L (0,0))) (N (N
    (N (N (L (0,0)) (N (L (0,0)) (N (L (0,0)) (N (L (0,0)) (N (N (L (Int.ofNat
    label4668,1843566241611604909422374)) (L (0,0))) (L (0,0))))))) (L (0,0))) (N (L (0,0)) (N (N
    (N (N (N (N (L (Int.ofNat label4800,1848765351267939892717283)) (L (0,0))) (L (0,0))) (L
    (0,0))) (L (0,0))) (L (0,0))) (N (N (L (0,0)) (N (N (L (0,0)) (N (L (Int.ofNat
    label4842,1873672601968344144478501)) (L (0,0)))) (L (0,0)))) (N (L (0,0)) (N (N (N (L
    (Int.ofNat label4856,1878734233324870150817220)) (L (0,0))) (L (0,0))) (N (N (L (0,0)) (L
    (Int.ofNat label4861,1875571823179184337271696))) (N (L (0,0)) (L (Int.ofNat
    label4863,1854990029965935885766906)))))))))) (N (N (N (N (N (N (N (N (L (Int.ofNat
    label4864,1771492748847544175846433)) (L (Int.ofNat label4865,1827862214875266795731156))) (L
    (0,0))) (L (0,0))) (L (0,0))) (L (0,0))) (L (0,0))) (L (0,0))) (L (0,0))))) (N (L (0,0)) (N
    (N (N (N (L (0,0)) (N (N (N (L (0,0)) (N (L (0,0)) (N (L (Int.ofNat
    label5670,1861854314326785421680890)) (L (0,0))))) (L (0,0))) (L (0,0)))) (L (0,0))) (L
    (0,0))) (N (N (N (N (N (L (0,0)) (N (L (0,0)) (N (L (0,0)) (N (L (0,0)) (L (Int.ofNat
    label5903,1869651198715455523429622)))))) (L (0,0))) (L (0,0))) (N (N (L (0,0)) (N (N (N (L
    (0,0)) (N (L (0,0)) (L (Int.ofNat label5971,1898406911765483789919826)))) (N (N (L (Int.ofNat
    label5972,1888385061320766672959001)) (L (0,0))) (L (0,0)))) (N (N (L (0,0)) (N (L (0,0)) (L
    (Int.ofNat label5979,1897468296558909987059840)))) (N (N (L (Int.ofNat
    label5980,1881618534749132010861969)) (L (0,0))) (L (0,0)))))) (L (0,0)))) (L (0,0)))))) (N
    (N (N (N (L (0,0)) (N (N (N (L (0,0)) (N (N (L (0,0)) (N (L (0,0)) (N (L (Int.ofNat
    label6294,1810920918528115743534233)) (L (Int.ofNat label6295,1839502171740487768872935)))))
    (L (0,0)))) (L (0,0))) (L (0,0)))) (L (0,0))) (N (N (N (N (N (N (N (N (L (0,0)) (N (L (0,0))
    (L (Int.ofNat label6659,1847524150603787516101098)))) (N (N (L (Int.ofNat
    label6660,1881929720365189030046267)) (L (Int.ofNat label6661,1872568078151330109224113))) (L
    (0,0)))) (L (0,0))) (N (N (L (0,0)) (N (N (L (0,0)) (L (Int.ofNat
    label6677,1876612226922979947624132))) (N (L (Int.ofNat label6678,1877750846792177439920948))
    (L (0,0))))) (L (0,0)))) (L (0,0))) (L (0,0))) (L (0,0))) (L (0,0)))) (L (0,0)))))

noncomputable def lab (l : ℕ) : PayPack.Cell := wordT.get (0,0) 13 l

end PayOrig
