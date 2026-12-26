module
meta import Growth1324.Shared.TableCommands

/-! One 256-bit record for each contour state. Bit 255 marks a stored record. -/

@[expose] public section
namespace WalkTables

noncomputable def node0 : Nat := rawNat% "raw/walk/node0.bin" 1024
noncomputable def node1 : Nat := rawNat% "raw/walk/node1.bin" 1024
noncomputable def node2 : Nat := rawNat% "raw/walk/node2.bin" 1024
noncomputable def node3 : Nat := rawNat% "raw/walk/node3.bin" 1024
noncomputable def node4 : Nat := rawNat% "raw/walk/node4.bin" 1024
noncomputable def node5 : Nat := rawNat% "raw/walk/node5.bin" 1024
noncomputable def node6 : Nat := rawNat% "raw/walk/node6.bin" 1024
noncomputable def node7 : Nat := rawNat% "raw/walk/node7.bin" 1024
noncomputable def node8 : Nat := rawNat% "raw/walk/node8.bin" 1024
noncomputable def node9 : Nat := rawNat% "raw/walk/node9.bin" 1024
noncomputable def node10 : Nat := rawNat% "raw/walk/node10.bin" 1024
noncomputable def node11 : Nat := rawNat% "raw/walk/node11.bin" 1024
noncomputable def node12 : Nat := rawNat% "raw/walk/node12.bin" 1024
noncomputable def node13 : Nat := rawNat% "raw/walk/node13.bin" 1024
noncomputable def node14 : Nat := rawNat% "raw/walk/node14.bin" 1024
noncomputable def node15 : Nat := rawNat% "raw/walk/node15.bin" 1024
noncomputable def node16 : Nat := rawNat% "raw/walk/node16.bin" 1024
noncomputable def node17 : Nat := rawNat% "raw/walk/node17.bin" 1024
noncomputable def node18 : Nat := rawNat% "raw/walk/node18.bin" 1024
noncomputable def node19 : Nat := rawNat% "raw/walk/node19.bin" 1024
noncomputable def node20 : Nat := rawNat% "raw/walk/node20.bin" 1024
noncomputable def node21 : Nat := rawNat% "raw/walk/node21.bin" 1024
noncomputable def node22 : Nat := rawNat% "raw/walk/node22.bin" 1024
noncomputable def node23 : Nat := rawNat% "raw/walk/node23.bin" 1024
noncomputable def node24 : Nat := rawNat% "raw/walk/node24.bin" 1024
noncomputable def node25 : Nat := rawNat% "raw/walk/node25.bin" 1024
noncomputable def node26 : Nat := rawNat% "raw/walk/node26.bin" 1024
noncomputable def node27 : Nat := rawNat% "raw/walk/node27.bin" 1024
noncomputable def node28 : Nat := rawNat% "raw/walk/node28.bin" 1024
noncomputable def node29 : Nat := rawNat% "raw/walk/node29.bin" 1024
noncomputable def node30 : Nat := rawNat% "raw/walk/node30.bin" 1024
noncomputable def node31 : Nat := rawNat% "raw/walk/node31.bin" 1024
noncomputable def node32 : Nat := rawNat% "raw/walk/node32.bin" 1024
noncomputable def node33 : Nat := rawNat% "raw/walk/node33.bin" 1024
noncomputable def node34 : Nat := rawNat% "raw/walk/node34.bin" 1024
noncomputable def node35 : Nat := rawNat% "raw/walk/node35.bin" 1024
noncomputable def node36 : Nat := rawNat% "raw/walk/node36.bin" 1024
noncomputable def node37 : Nat := rawNat% "raw/walk/node37.bin" 1024
noncomputable def node38 : Nat := rawNat% "raw/walk/node38.bin" 1024
noncomputable def node39 : Nat := rawNat% "raw/walk/node39.bin" 1024
noncomputable def node40 : Nat := rawNat% "raw/walk/node40.bin" 1024
noncomputable def node41 : Nat := rawNat% "raw/walk/node41.bin" 1024
noncomputable def node42 : Nat := rawNat% "raw/walk/node42.bin" 1024
noncomputable def node43 : Nat := rawNat% "raw/walk/node43.bin" 1024
noncomputable def node44 : Nat := rawNat% "raw/walk/node44.bin" 1024
noncomputable def node45 : Nat := rawNat% "raw/walk/node45.bin" 1024
noncomputable def node46 : Nat := rawNat% "raw/walk/node46.bin" 1024
noncomputable def node47 : Nat := rawNat% "raw/walk/node47.bin" 1024
noncomputable def node48 : Nat := rawNat% "raw/walk/node48.bin" 1024
noncomputable def node49 : Nat := rawNat% "raw/walk/node49.bin" 1024
noncomputable def node50 : Nat := rawNat% "raw/walk/node50.bin" 1024
noncomputable def node51 : Nat := rawNat% "raw/walk/node51.bin" 1024
noncomputable def node52 : Nat := rawNat% "raw/walk/node52.bin" 1024
noncomputable def node53 : Nat := rawNat% "raw/walk/node53.bin" 1024
noncomputable def node54 : Nat := rawNat% "raw/walk/node54.bin" 1024
noncomputable def node55 : Nat := rawNat% "raw/walk/node55.bin" 1024
noncomputable def node56 : Nat := rawNat% "raw/walk/node56.bin" 1024
noncomputable def node57 : Nat := rawNat% "raw/walk/node57.bin" 1024
noncomputable def node58 : Nat := rawNat% "raw/walk/node58.bin" 1024
noncomputable def node59 : Nat := rawNat% "raw/walk/node59.bin" 1024
noncomputable def node60 : Nat := rawNat% "raw/walk/node60.bin" 1024
noncomputable def node61 : Nat := rawNat% "raw/walk/node61.bin" 1024
noncomputable def node62 : Nat := rawNat% "raw/walk/node62.bin" 1024
noncomputable def node63 : Nat := rawNat% "raw/walk/node63.bin" 1024
noncomputable def node64 : Nat := rawNat% "raw/walk/node64.bin" 1024
noncomputable def node65 : Nat := rawNat% "raw/walk/node65.bin" 1024
noncomputable def node66 : Nat := rawNat% "raw/walk/node66.bin" 1024
noncomputable def node67 : Nat := rawNat% "raw/walk/node67.bin" 1024
noncomputable def node68 : Nat := rawNat% "raw/walk/node68.bin" 1024
noncomputable def node69 : Nat := rawNat% "raw/walk/node69.bin" 1024
noncomputable def node70 : Nat := rawNat% "raw/walk/node70.bin" 1024
noncomputable def node71 : Nat := rawNat% "raw/walk/node71.bin" 1024
noncomputable def node72 : Nat := rawNat% "raw/walk/node72.bin" 1024
noncomputable def node73 : Nat := rawNat% "raw/walk/node73.bin" 1024
noncomputable def node74 : Nat := rawNat% "raw/walk/node74.bin" 1024
noncomputable def node75 : Nat := rawNat% "raw/walk/node75.bin" 1024
noncomputable def node76 : Nat := rawNat% "raw/walk/node76.bin" 1024
noncomputable def node77 : Nat := rawNat% "raw/walk/node77.bin" 1024
noncomputable def node78 : Nat := rawNat% "raw/walk/node78.bin" 1024
noncomputable def node79 : Nat := rawNat% "raw/walk/node79.bin" 1024
noncomputable def node80 : Nat := rawNat% "raw/walk/node80.bin" 1024
noncomputable def node81 : Nat := rawNat% "raw/walk/node81.bin" 1024
noncomputable def node82 : Nat := rawNat% "raw/walk/node82.bin" 1024
noncomputable def node83 : Nat := rawNat% "raw/walk/node83.bin" 1024
noncomputable def node84 : Nat := rawNat% "raw/walk/node84.bin" 1024
noncomputable def node85 : Nat := rawNat% "raw/walk/node85.bin" 1024
noncomputable def node86 : Nat := rawNat% "raw/walk/node86.bin" 1024
noncomputable def node87 : Nat := rawNat% "raw/walk/node87.bin" 1024
noncomputable def node88 : Nat := rawNat% "raw/walk/node88.bin" 1024
noncomputable def node89 : Nat := rawNat% "raw/walk/node89.bin" 1024
noncomputable def node90 : Nat := rawNat% "raw/walk/node90.bin" 1024
noncomputable def node91 : Nat := rawNat% "raw/walk/node91.bin" 1024
noncomputable def node92 : Nat := rawNat% "raw/walk/node92.bin" 1024

end WalkTables
