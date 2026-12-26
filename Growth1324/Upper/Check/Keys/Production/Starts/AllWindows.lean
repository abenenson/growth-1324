import Growth1324.Upper.Data.Facts.Payments.Seeds.Part000
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part001
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part002
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part003
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part004
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part005
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part006
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part007
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part008
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part009
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part010
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part011
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part012
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part013
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part014
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part015
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part016
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part017
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part018
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part019
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part020
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part021
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part022
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part023
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part024
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part025
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part026
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part027
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part028
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part029
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part030
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part031
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part032
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part033
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part034
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part035
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part036
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part037
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part038
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part039
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part040
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part041
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part042
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part043
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part044
import Growth1324.Upper.Data.Facts.Payments.Seeds.Part045

/-! The kernel accepts all six payment start windows on the packet's bare key words. -/
namespace PriceKey
open Graph.Binding Word22

/-- Codes 23552 to 23713. -/
theorem seed_last : checkRange (fun i => strict i fun i => Nat.beq i 0 || lightM seedJoint i) 8 23552 162 = true := by
  decide +kernel

theorem seed_full : ∀ m, m < 46 → ∀ k, k < 2 → stretch (lightM seedJoint) (512*m+256*k) = true
  | 0, _ => seed_00
  | 1, _ => seed_01
  | 2, _ => seed_02
  | 3, _ => seed_03
  | 4, _ => seed_04
  | 5, _ => seed_05
  | 6, _ => seed_06
  | 7, _ => seed_07
  | 8, _ => seed_08
  | 9, _ => seed_09
  | 10, _ => seed_10
  | 11, _ => seed_11
  | 12, _ => seed_12
  | 13, _ => seed_13
  | 14, _ => seed_14
  | 15, _ => seed_15
  | 16, _ => seed_16
  | 17, _ => seed_17
  | 18, _ => seed_18
  | 19, _ => seed_19
  | 20, _ => seed_20
  | 21, _ => seed_21
  | 22, _ => seed_22
  | 23, _ => seed_23
  | 24, _ => seed_24
  | 25, _ => seed_25
  | 26, _ => seed_26
  | 27, _ => seed_27
  | 28, _ => seed_28
  | 29, _ => seed_29
  | 30, _ => seed_30
  | 31, _ => seed_31
  | 32, _ => seed_32
  | 33, _ => seed_33
  | 34, _ => seed_34
  | 35, _ => seed_35
  | 36, _ => seed_36
  | 37, _ => seed_37
  | 38, _ => seed_38
  | 39, _ => seed_39
  | 40, _ => seed_40
  | 41, _ => seed_41
  | 42, _ => seed_42
  | 43, _ => seed_43
  | 44, _ => seed_44
  | 45, _ => seed_45
  | m+46, h => absurd h (by omega)

/-- All six windows. -/
theorem light_all : ∀ j, j < 6 → light seedJoint j = true :=
  all_sweeps (all_codes seed_full seed_last)

end PriceKey
