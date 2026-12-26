module
meta import Growth1324.Shared.TableCommands

/-! The coefficient file in 43 chunks of 1024 fields of 64 bits, each one little-endian number
read from checked bytes. The last chunk has 188 fields. -/

@[expose] public section
namespace PacketRaw

noncomputable def mapsPart00 : Nat := rawNat% "raw/maps/part00.bin" 1024
noncomputable def mapsPart01 : Nat := rawNat% "raw/maps/part01.bin" 1024
noncomputable def mapsPart02 : Nat := rawNat% "raw/maps/part02.bin" 1024
noncomputable def mapsPart03 : Nat := rawNat% "raw/maps/part03.bin" 1024
noncomputable def mapsPart04 : Nat := rawNat% "raw/maps/part04.bin" 1024
noncomputable def mapsPart05 : Nat := rawNat% "raw/maps/part05.bin" 1024
noncomputable def mapsPart06 : Nat := rawNat% "raw/maps/part06.bin" 1024
noncomputable def mapsPart07 : Nat := rawNat% "raw/maps/part07.bin" 1024
noncomputable def mapsPart08 : Nat := rawNat% "raw/maps/part08.bin" 1024
noncomputable def mapsPart09 : Nat := rawNat% "raw/maps/part09.bin" 1024
noncomputable def mapsPart10 : Nat := rawNat% "raw/maps/part10.bin" 1024
noncomputable def mapsPart11 : Nat := rawNat% "raw/maps/part11.bin" 1024
noncomputable def mapsPart12 : Nat := rawNat% "raw/maps/part12.bin" 1024
noncomputable def mapsPart13 : Nat := rawNat% "raw/maps/part13.bin" 1024
noncomputable def mapsPart14 : Nat := rawNat% "raw/maps/part14.bin" 1024
noncomputable def mapsPart15 : Nat := rawNat% "raw/maps/part15.bin" 1024
noncomputable def mapsPart16 : Nat := rawNat% "raw/maps/part16.bin" 1024
noncomputable def mapsPart17 : Nat := rawNat% "raw/maps/part17.bin" 1024
noncomputable def mapsPart18 : Nat := rawNat% "raw/maps/part18.bin" 1024
noncomputable def mapsPart19 : Nat := rawNat% "raw/maps/part19.bin" 1024
noncomputable def mapsPart20 : Nat := rawNat% "raw/maps/part20.bin" 1024
noncomputable def mapsPart21 : Nat := rawNat% "raw/maps/part21.bin" 1024
noncomputable def mapsPart22 : Nat := rawNat% "raw/maps/part22.bin" 1024
noncomputable def mapsPart23 : Nat := rawNat% "raw/maps/part23.bin" 1024
noncomputable def mapsPart24 : Nat := rawNat% "raw/maps/part24.bin" 1024
noncomputable def mapsPart25 : Nat := rawNat% "raw/maps/part25.bin" 1024
noncomputable def mapsPart26 : Nat := rawNat% "raw/maps/part26.bin" 1024
noncomputable def mapsPart27 : Nat := rawNat% "raw/maps/part27.bin" 1024
noncomputable def mapsPart28 : Nat := rawNat% "raw/maps/part28.bin" 1024
noncomputable def mapsPart29 : Nat := rawNat% "raw/maps/part29.bin" 1024
noncomputable def mapsPart30 : Nat := rawNat% "raw/maps/part30.bin" 1024
noncomputable def mapsPart31 : Nat := rawNat% "raw/maps/part31.bin" 1024
noncomputable def mapsPart32 : Nat := rawNat% "raw/maps/part32.bin" 1024
noncomputable def mapsPart33 : Nat := rawNat% "raw/maps/part33.bin" 1024
noncomputable def mapsPart34 : Nat := rawNat% "raw/maps/part34.bin" 1024
noncomputable def mapsPart35 : Nat := rawNat% "raw/maps/part35.bin" 1024
noncomputable def mapsPart36 : Nat := rawNat% "raw/maps/part36.bin" 1024
noncomputable def mapsPart37 : Nat := rawNat% "raw/maps/part37.bin" 1024
noncomputable def mapsPart38 : Nat := rawNat% "raw/maps/part38.bin" 1024
noncomputable def mapsPart39 : Nat := rawNat% "raw/maps/part39.bin" 1024
noncomputable def mapsPart40 : Nat := rawNat% "raw/maps/part40.bin" 1024
noncomputable def mapsPart41 : Nat := rawNat% "raw/maps/part41.bin" 1024
noncomputable def mapsPart42 : Nat := rawNat% "raw/maps/part42.bin" 188

end PacketRaw
