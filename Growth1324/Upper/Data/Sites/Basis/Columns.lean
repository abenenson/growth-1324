module
meta import Growth1324.Shared.TableCommands

/-! The 26 thin feature columns and the unit word at stride 152, the reserve weights, and the
stored major column of reserve 7 and output 47. One bare literal each. -/

@[expose] public section
namespace Tables

noncomputable def thinOnes : Nat := rawNat% "raw/ones152.bin" 39891
noncomputable def phiThin0 : Nat := rawNat% "raw/thin00.bin" 39891
noncomputable def phiThin1 : Nat := rawNat% "raw/thin01.bin" 39891
noncomputable def phiThin2 : Nat := rawNat% "raw/thin02.bin" 39891
noncomputable def phiThin3 : Nat := rawNat% "raw/thin03.bin" 39891
noncomputable def phiThin4 : Nat := rawNat% "raw/thin04.bin" 39891
noncomputable def phiThin5 : Nat := rawNat% "raw/thin05.bin" 39891
noncomputable def phiThin6 : Nat := rawNat% "raw/thin06.bin" 39891
noncomputable def phiThin7 : Nat := rawNat% "raw/thin07.bin" 39891
noncomputable def phiThin8 : Nat := rawNat% "raw/thin08.bin" 39891
noncomputable def phiThin9 : Nat := rawNat% "raw/thin09.bin" 39891
noncomputable def phiThin10 : Nat := rawNat% "raw/thin10.bin" 39891
noncomputable def phiThin11 : Nat := rawNat% "raw/thin11.bin" 39891
noncomputable def phiThin12 : Nat := rawNat% "raw/thin12.bin" 39891
noncomputable def phiThin13 : Nat := rawNat% "raw/thin13.bin" 39891
noncomputable def phiThin14 : Nat := rawNat% "raw/thin14.bin" 39891
noncomputable def phiThin15 : Nat := rawNat% "raw/thin15.bin" 39891
noncomputable def phiThin16 : Nat := rawNat% "raw/thin16.bin" 39891
noncomputable def phiThin17 : Nat := rawNat% "raw/thin17.bin" 39891
noncomputable def phiThin18 : Nat := rawNat% "raw/thin18.bin" 39891
noncomputable def phiThin19 : Nat := rawNat% "raw/thin19.bin" 39891
noncomputable def phiThin20 : Nat := rawNat% "raw/thin20.bin" 39891
noncomputable def phiThin21 : Nat := rawNat% "raw/thin21.bin" 39891
noncomputable def phiThin22 : Nat := rawNat% "raw/thin22.bin" 39891
noncomputable def phiThin23 : Nat := rawNat% "raw/thin23.bin" 39891
noncomputable def phiThin24 : Nat := rawNat% "raw/thin24.bin" 39891
noncomputable def phiThin25 : Nat := rawNat% "raw/thin25.bin" 39891

noncomputable def reservePart0 : Nat := rawNat% "raw/price/reserve.bin" 2688
noncomputable def majorColumn : Nat := rawNat% "raw/price/majorCol.bin" 27294

end Tables
