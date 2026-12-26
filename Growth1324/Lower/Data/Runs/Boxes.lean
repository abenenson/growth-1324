module

public import Growth1324.Lower.Finite.Runs.StoredTables
meta import Growth1324.Shared.TableCommands

/-! # The boxes of all 14,743 intervals

The words are read from checked bytes, one subtree for each page. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

noncomputable def run000 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 0 328
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run001 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 328 285
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run002 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 613 251
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run003 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 864 250
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run004 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 1114 250
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run005 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 1364 250
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run006 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 1614 250
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run007 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 1864 233
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run008 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 2097 222
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run009 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 2319 222
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run010 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 2541 222
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run011 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 2763 222
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run012 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 2985 222
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run013 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 3207 222
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run014 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 3429 222
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run015 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 3651 222
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run016 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 3873 222
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run017 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 4095 222
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run018 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 4317 214
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run019 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 4531 200
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run020 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 4731 200
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run021 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 4931 200
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run022 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 5131 200
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run023 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 5331 200
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run024 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 5531 200
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run025 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 5731 200
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run026 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 5931 200
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run027 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 6131 200
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run028 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 6331 200
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run029 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 6531 200
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run030 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 6731 200
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run031 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 6931 200
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run032 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 7131 191
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run033 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 7322 181
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run034 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 7503 181
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run035 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 7684 181
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run036 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 7865 181
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run037 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 8046 181
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run038 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 8227 181
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run039 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 8408 181
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run040 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 8589 181
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run041 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 8770 181
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run042 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 8951 181
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run043 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 9132 181
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run044 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 9313 181
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run045 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 9494 181
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run046 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 9675 181
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run047 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 9856 181
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run048 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 10037 172
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run049 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 10209 166
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run050 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 10375 166
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run051 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 10541 166
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run052 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 10707 166
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run053 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 10873 166
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run054 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 11039 166
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run055 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 11205 166
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run056 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 11371 166
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run057 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 11537 166
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run058 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 11703 166
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run059 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 11869 159
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run060 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 12028 153
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run061 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 12181 153
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run062 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 12334 153
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run063 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 12487 153
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run064 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 12640 153
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run065 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 12793 153
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run066 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 12946 153
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run067 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 13099 153
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run068 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 13252 153
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run069 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 13405 148
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run070 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 13553 142
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run071 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 13695 142
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run072 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 13837 142
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run073 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 13979 142
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run074 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 14121 135
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run075 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 14256 133
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run076 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 14389 133
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run077 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 14522 127
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def run078 : Bank := rawBank% "raw/keep-store/boxes.bin" 2 4 14743 14649 94
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf

/-- The boxes of all 14,743 intervals. -/
noncomputable def boxes : Bank :=
  .fork 2288193455073644 (.fork 36323814608203 (.fork 1137127398698 (.fork 35573138697 (.fork 2252375080 (.fork 1110477000 run000 run001) (.fork 35501708329 run002 run003)) (.fork 69828025385 (.fork 36613326089 run004 run005) (.fork 71975373961 run006 (.fork 1135080578346 run007 run008)))) (.fork 2234496616554 (.fork 1171491365162 (.fork 1169340735786 run009 run010) (.fork 1203699287338 run011 (.fork 1206920512682 run012 run013))) (.fork 2235699364938 (.fork 2234630834218 run014 run015) (.fork 2303210947786 run016 (.fork 2303350309994 run017 run018))))) (.fork 73702814516555 (.fork 38625750321259 (.fork 37423332493419 (.fork 36422433252683 run019 run020) (.fork 37522116748619 run021 (.fork 38522671334731 run022 run023))) (.fork 71538119549995 (.fork 71504871065931 run024 run025) (.fork 71542546402635 run026 (.fork 71611099227467 run027 run028)))) (.fork 1165660802549100 (.fork 73805827507531 (.fork 73703988725067 run029 run030) (.fork 73810121395339 run031 (.fork 1163391993686380 run032 run033))) (.fork 1232624618088812 (.fork 1199745670359084 run034 run035) (.fork 1235891906708844 run036 (.fork 1236029546726508 run037 run038)))))) (.fork 75581742514504749 (.fork 37301145925125165 (.fork 2358527839732780 (.fork 2291418975741996 (.fork 2289290757580844 run039 run040) (.fork 2291560509375564 run041 (.fork 2358493278415212 run042 run043))) (.fork 2361787588585516 (.fork 2358630926025772 run044 run045) (.fork 2361923884689772 run046 (.fork 2361929253300268 run047 run048)))) (.fork 75471619787926925 (.fork 39552939088752013 (.fork 39444094079282573 run049 run050) (.fork 73224389827529101 run051 (.fork 73325544888937869 run052 run053))) (.fork 75577167543577997 (.fork 75476011227360653 run054 run055) (.fork 75577344469042573 run056 (.fork 75581570716871725 run057 run058))))) (.fork 2418615760732925998 (.fork 2346558173934039470 (.fork 1265549128107405742 (.fork 1228503248473010606 run059 run060) (.fork 1265694263642260910 run061 (.fork 2346411733006266798 run062 run063))) (.fork 2418469361135497646 (.fork 2415132515411986862 run064 run065) (.fork 2418475030751020462 run066 (.fork 2418615554339287470 run067 run068)))) (.fork 77395704583960955343 (.fork 75089861334239950287 (.fork 40497712836925338671 run069 run070) (.fork 77391055848809215439 run071 (.fork 77395697772153681359 run072 run073))) (.fork 2476518423802440759792 (.fork 2402869940892390046192 run074 run075) (.fork 2476662546686750931440 run076 (.fork 79253201484881805655569 run077 run078))))))

end Domino.Motif.Bind.KeepStore
