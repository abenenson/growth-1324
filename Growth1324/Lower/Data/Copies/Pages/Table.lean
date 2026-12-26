module

public import Growth1324.Lower.Data.Copies.Pages.Part000
public import Growth1324.Lower.Data.Copies.Pages.Part001
public import Growth1324.Lower.Data.Copies.Pages.Part002
public import Growth1324.Lower.Data.Copies.Pages.Part003
public import Growth1324.Lower.Data.Copies.Pages.Part004
public import Growth1324.Lower.Data.Copies.Pages.Part005
public import Growth1324.Lower.Data.Copies.Pages.Part006
public import Growth1324.Lower.Data.Copies.Pages.Part007
public import Growth1324.Lower.Data.Copies.Pages.Part008
public import Growth1324.Lower.Data.Copies.Pages.Part009
public import Growth1324.Lower.Data.Copies.Pages.Part010
public import Growth1324.Lower.Data.Copies.Pages.Part011
public import Growth1324.Lower.Data.Copies.Pages.Part012
public import Growth1324.Lower.Data.Copies.Pages.Part013
public import Growth1324.Lower.Data.Copies.Pages.Part014
public import Growth1324.Lower.Data.Copies.Pages.Part015
public import Growth1324.Lower.Data.Copies.Pages.Part016
public import Growth1324.Lower.Data.Copies.Pages.Part017
public import Growth1324.Lower.Data.Copies.Pages.Part018
public import Growth1324.Lower.Data.Copies.Pages.Part019
public import Growth1324.Lower.Data.Copies.Pages.Part020
public import Growth1324.Lower.Data.Copies.Pages.Part021
public import Growth1324.Lower.Data.Copies.Pages.Part022
public import Growth1324.Lower.Data.Copies.Pages.Part023
public import Growth1324.Lower.Data.Copies.Pages.Part024
public import Growth1324.Lower.Data.Copies.Pages.Part025
public import Growth1324.Lower.Data.Copies.Pages.Part026
public import Growth1324.Lower.Data.Copies.Pages.Part027
public import Growth1324.Lower.Data.Copies.Pages.Part028
public import Growth1324.Lower.Data.Copies.Pages.Part029

/-! # The table of all copies

30 parts in the order of their keys, joined at 29 places. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def table : Rope :=
  .fork 32768
    (.fork 16384
      (.fork 8192
        (.fork 4096
          (.fork 2048
            (part0)
            (part1))
          (.fork 2048
            (part2)
            (part3)))
        (.fork 4096
          (.fork 2048
            (part4)
            (part5))
          (.fork 2048
            (part6)
            (part7))))
      (.fork 8192
        (.fork 4096
          (.fork 2048
            (part8)
            (part9))
          (.fork 2048
            (part10)
            (part11)))
        (.fork 4096
          (.fork 2048
            (part12)
            (part13))
          (.fork 2048
            (part14)
            (part15)))))
    (.fork 16384
      (.fork 8192
        (.fork 4096
          (.fork 2048
            (part16)
            (part17))
          (.fork 2048
            (part18)
            (part19)))
        (.fork 4096
          (.fork 2048
            (part20)
            (part21))
          (.fork 2048
            (part22)
            (part23))))
      (.fork 8192
        (.fork 4096
          (.fork 2048
            (part24)
            (part25))
          (.fork 2048
            (part26)
            (part27)))
        (.fork 2048
          (part28)
          (part29))))

/-- **All 59649 copies pass**, and their keys increase. -/
theorem table_law : Law table 59649 (first word0) (next word116 257) :=
  Rope.join
    (Rope.join
      (Rope.join
        (Rope.join
          (Rope.join
            (part0_law)
            (part1_law)
            (by decide +kernel) rfl)
          (Rope.join
            (part2_law)
            (part3_law)
            (by decide +kernel) rfl)
          (by decide +kernel) rfl)
        (Rope.join
          (Rope.join
            (part4_law)
            (part5_law)
            (by decide +kernel) rfl)
          (Rope.join
            (part6_law)
            (part7_law)
            (by decide +kernel) rfl)
          (by decide +kernel) rfl)
        (by decide +kernel) rfl)
      (Rope.join
        (Rope.join
          (Rope.join
            (part8_law)
            (part9_law)
            (by decide +kernel) rfl)
          (Rope.join
            (part10_law)
            (part11_law)
            (by decide +kernel) rfl)
          (by decide +kernel) rfl)
        (Rope.join
          (Rope.join
            (part12_law)
            (part13_law)
            (by decide +kernel) rfl)
          (Rope.join
            (part14_law)
            (part15_law)
            (by decide +kernel) rfl)
          (by decide +kernel) rfl)
        (by decide +kernel) rfl)
      (by decide +kernel) rfl)
    (Rope.join
      (Rope.join
        (Rope.join
          (Rope.join
            (part16_law)
            (part17_law)
            (by decide +kernel) rfl)
          (Rope.join
            (part18_law)
            (part19_law)
            (by decide +kernel) rfl)
          (by decide +kernel) rfl)
        (Rope.join
          (Rope.join
            (part20_law)
            (part21_law)
            (by decide +kernel) rfl)
          (Rope.join
            (part22_law)
            (part23_law)
            (by decide +kernel) rfl)
          (by decide +kernel) rfl)
        (by decide +kernel) rfl)
      (Rope.join
        (Rope.join
          (Rope.join
            (part24_law)
            (part25_law)
            (by decide +kernel) rfl)
          (Rope.join
            (part26_law)
            (part27_law)
            (by decide +kernel) rfl)
          (by decide +kernel) rfl)
        (Rope.join
          (part28_law)
          (part29_law)
          (by decide +kernel) rfl)
        (by decide +kernel) rfl)
      (by decide +kernel) rfl)
    (by decide +kernel) rfl

end Domino.Motif.Bind.Ticks.Full
