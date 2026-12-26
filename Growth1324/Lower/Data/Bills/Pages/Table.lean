module

public import Growth1324.Lower.Data.Bills.Pages.Part000
public import Growth1324.Lower.Data.Bills.Pages.Part001
public import Growth1324.Lower.Data.Bills.Pages.Part002
public import Growth1324.Lower.Data.Bills.Pages.Part003
public import Growth1324.Lower.Data.Bills.Pages.Part004
public import Growth1324.Lower.Data.Bills.Pages.Part005
public import Growth1324.Lower.Data.Bills.Pages.Part006
public import Growth1324.Lower.Data.Bills.Pages.Part007
public import Growth1324.Lower.Data.Bills.Pages.Part008
public import Growth1324.Lower.Data.Bills.Pages.Part009
public import Growth1324.Lower.Data.Bills.Pages.Part010
public import Growth1324.Lower.Data.Bills.Pages.Part011
public import Growth1324.Lower.Data.Bills.Pages.Part012
public import Growth1324.Lower.Data.Bills.Pages.Part013
public import Growth1324.Lower.Data.Bills.Pages.Part014
public import Growth1324.Lower.Data.Bills.FirstPage
public import Growth1324.Lower.Data.Sites.Discounts

/-! # The store of all 59,649 paid labels

117 files of bills and 15 of copies and cuts, joined in order. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store
open Rule SiteWords SiteWords.Real

noncomputable def bills : Bank :=
  .fork 29695 (.fork 14847 (.fork 7167 (.fork 3583 (.fork 1535 (.fork 511 bills0 (.fork 1023 bills1 bills2)) (.fork 2559 (.fork 2047 bills3 bills4) (.fork 3071 bills5 bills6))) (.fork 5119 (.fork 4095 bills7 (.fork 4607 bills8 bills9)) (.fork 6143 (.fork 5631 bills10 bills11) (.fork 6655 bills12 bills13)))) (.fork 10751 (.fork 8703 (.fork 7679 bills14 (.fork 8191 bills15 bills16)) (.fork 9727 (.fork 9215 bills17 bills18) (.fork 10239 bills19 bills20))) (.fork 12799 (.fork 11775 (.fork 11263 bills21 bills22) (.fork 12287 bills23 bills24)) (.fork 13823 (.fork 13311 bills25 bills26) (.fork 14335 bills27 bills28))))) (.fork 22015 (.fork 18431 (.fork 16383 (.fork 15359 bills29 (.fork 15871 bills30 bills31)) (.fork 17407 (.fork 16895 bills32 bills33) (.fork 17919 bills34 bills35))) (.fork 19967 (.fork 18943 bills36 (.fork 19455 bills37 bills38)) (.fork 20991 (.fork 20479 bills39 bills40) (.fork 21503 bills41 bills42)))) (.fork 25599 (.fork 23551 (.fork 22527 bills43 (.fork 23039 bills44 bills45)) (.fork 24575 (.fork 24063 bills46 bills47) (.fork 25087 bills48 bills49))) (.fork 27647 (.fork 26623 (.fork 26111 bills50 bills51) (.fork 27135 bills52 bills53)) (.fork 28671 (.fork 28159 bills54 bills55) (.fork 29183 bills56 bills57)))))) (.fork 44543 (.fork 36863 (.fork 33279 (.fork 31231 (.fork 30207 bills58 (.fork 30719 bills59 bills60)) (.fork 32255 (.fork 31743 bills61 bills62) (.fork 32767 bills63 bills64))) (.fork 34815 (.fork 33791 bills65 (.fork 34303 bills66 bills67)) (.fork 35839 (.fork 35327 bills68 bills69) (.fork 36351 bills70 bills71)))) (.fork 40447 (.fork 38399 (.fork 37375 bills72 (.fork 37887 bills73 bills74)) (.fork 39423 (.fork 38911 bills75 bills76) (.fork 39935 bills77 bills78))) (.fork 42495 (.fork 41471 (.fork 40959 bills79 bills80) (.fork 41983 bills81 bills82)) (.fork 43519 (.fork 43007 bills83 bills84) (.fork 44031 bills85 bills86))))) (.fork 52223 (.fork 48127 (.fork 46079 (.fork 45055 bills87 (.fork 45567 bills88 bills89)) (.fork 47103 (.fork 46591 bills90 bills91) (.fork 47615 bills92 bills93))) (.fork 50175 (.fork 49151 (.fork 48639 bills94 bills95) (.fork 49663 bills96 bills97)) (.fork 51199 (.fork 50687 bills98 bills99) (.fork 51711 bills100 bills101)))) (.fork 55807 (.fork 53759 (.fork 52735 bills102 (.fork 53247 bills103 bills104)) (.fork 54783 (.fork 54271 bills105 bills106) (.fork 55295 bills107 bills108))) (.fork 57855 (.fork 56831 (.fork 56319 bills109 bills110) (.fork 57343 bills111 bills112)) (.fork 58879 (.fork 58367 bills113 bills114) (.fork 59391 bills115 bills116))))))

noncomputable def rowBank : Bank :=
  .fork 55 (.fork 23 (.fork 7 rowBank0 (.fork 15 rowBank1 rowBank2)) (.fork 39 (.fork 31 rowBank3 rowBank4) (.fork 47 rowBank5 rowBank6))) (.fork 87 (.fork 71 (.fork 63 rowBank7 rowBank8) (.fork 79 rowBank9 rowBank10)) (.fork 103 (.fork 95 rowBank11 rowBank12) (.fork 111 rowBank13 rowBank14)))

noncomputable def pageBank : Bank :=
  .fork 223 (.fork 95 (.fork 31 pageBank0 (.fork 63 pageBank1 pageBank2)) (.fork 159 (.fork 127 pageBank3 pageBank4) (.fork 191 pageBank5 pageBank6))) (.fork 351 (.fork 287 (.fork 255 pageBank7 pageBank8) (.fork 319 pageBank9 pageBank10)) (.fork 415 (.fork 383 pageBank11 pageBank12) (.fork 447 pageBank13 pageBank14)))

theorem holds_fork {ok : ℕ → Bool} {l r : Bank} {p a b : ℕ} (hl : l.holds ok a (p+1) = true)
    (hr : r.holds ok (p+1) b = true) : (Bank.fork p l r).holds ok a b = true := by
  rw [Bank.holds,hl,hr]
  rfl

/-- **Exactly the 59,649 words are there.** Each is a bill word, and its lower bills have 64 bits. -/
theorem bills_ok : bills.holds (fun z ↦ billWord z && fits z) 0 59649 = true :=
  holds_fork (holds_fork (holds_fork (holds_fork (holds_fork (holds_fork bills0_ok (holds_fork bills1_ok bills2_ok)) (holds_fork (holds_fork bills3_ok bills4_ok) (holds_fork bills5_ok bills6_ok))) (holds_fork (holds_fork bills7_ok (holds_fork bills8_ok bills9_ok)) (holds_fork (holds_fork bills10_ok bills11_ok) (holds_fork bills12_ok bills13_ok)))) (holds_fork (holds_fork (holds_fork bills14_ok (holds_fork bills15_ok bills16_ok)) (holds_fork (holds_fork bills17_ok bills18_ok) (holds_fork bills19_ok bills20_ok))) (holds_fork (holds_fork (holds_fork bills21_ok bills22_ok) (holds_fork bills23_ok bills24_ok)) (holds_fork (holds_fork bills25_ok bills26_ok) (holds_fork bills27_ok bills28_ok))))) (holds_fork (holds_fork (holds_fork (holds_fork bills29_ok (holds_fork bills30_ok bills31_ok)) (holds_fork (holds_fork bills32_ok bills33_ok) (holds_fork bills34_ok bills35_ok))) (holds_fork (holds_fork bills36_ok (holds_fork bills37_ok bills38_ok)) (holds_fork (holds_fork bills39_ok bills40_ok) (holds_fork bills41_ok bills42_ok)))) (holds_fork (holds_fork (holds_fork bills43_ok (holds_fork bills44_ok bills45_ok)) (holds_fork (holds_fork bills46_ok bills47_ok) (holds_fork bills48_ok bills49_ok))) (holds_fork (holds_fork (holds_fork bills50_ok bills51_ok) (holds_fork bills52_ok bills53_ok)) (holds_fork (holds_fork bills54_ok bills55_ok) (holds_fork bills56_ok bills57_ok)))))) (holds_fork (holds_fork (holds_fork (holds_fork (holds_fork bills58_ok (holds_fork bills59_ok bills60_ok)) (holds_fork (holds_fork bills61_ok bills62_ok) (holds_fork bills63_ok bills64_ok))) (holds_fork (holds_fork bills65_ok (holds_fork bills66_ok bills67_ok)) (holds_fork (holds_fork bills68_ok bills69_ok) (holds_fork bills70_ok bills71_ok)))) (holds_fork (holds_fork (holds_fork bills72_ok (holds_fork bills73_ok bills74_ok)) (holds_fork (holds_fork bills75_ok bills76_ok) (holds_fork bills77_ok bills78_ok))) (holds_fork (holds_fork (holds_fork bills79_ok bills80_ok) (holds_fork bills81_ok bills82_ok)) (holds_fork (holds_fork bills83_ok bills84_ok) (holds_fork bills85_ok bills86_ok))))) (holds_fork (holds_fork (holds_fork (holds_fork bills87_ok (holds_fork bills88_ok bills89_ok)) (holds_fork (holds_fork bills90_ok bills91_ok) (holds_fork bills92_ok bills93_ok))) (holds_fork (holds_fork (holds_fork bills94_ok bills95_ok) (holds_fork bills96_ok bills97_ok)) (holds_fork (holds_fork bills98_ok bills99_ok) (holds_fork bills100_ok bills101_ok)))) (holds_fork (holds_fork (holds_fork bills102_ok (holds_fork bills103_ok bills104_ok)) (holds_fork (holds_fork bills105_ok bills106_ok) (holds_fork bills107_ok bills108_ok))) (holds_fork (holds_fork (holds_fork bills109_ok bills110_ok) (holds_fork bills111_ok bills112_ok)) (holds_fork (holds_fork bills113_ok bills114_ok) (holds_fork bills115_ok bills116_ok))))))

theorem rowBank_ok : rowBank.holds (fun _ ↦ true) 0 117 = true :=
  holds_fork (holds_fork (holds_fork rowBank0_ok (holds_fork rowBank1_ok rowBank2_ok)) (holds_fork (holds_fork rowBank3_ok rowBank4_ok) (holds_fork rowBank5_ok rowBank6_ok))) (holds_fork (holds_fork (holds_fork rowBank7_ok rowBank8_ok) (holds_fork rowBank9_ok rowBank10_ok)) (holds_fork (holds_fork rowBank11_ok rowBank12_ok) (holds_fork rowBank13_ok rowBank14_ok)))

theorem pageBank_ok : pageBank.holds (fun _ ↦ true) 0 467 = true :=
  holds_fork (holds_fork (holds_fork pageBank0_ok (holds_fork pageBank1_ok pageBank2_ok)) (holds_fork (holds_fork pageBank3_ok pageBank4_ok) (holds_fork pageBank5_ok pageBank6_ok))) (holds_fork (holds_fork (holds_fork pageBank7_ok pageBank8_ok) (holds_fork pageBank9_ok pageBank10_ok)) (holds_fork (holds_fork pageBank11_ok pageBank12_ok) (holds_fork pageBank13_ok pageBank14_ok)))

/-! ## Rows -/

/-- Each word holds 512 copies except the last, which holds 257. Missing words read as zero. -/
noncomputable def rowWord (k : ℕ) : ℕ := (rowBank.find k).getD 0

noncomputable def cell : ℕ → Ticks.Cell := Ticks.paged rowWord 512

/-- The pick table of all paid labels. -/
noncomputable def index : PickTable ℕ := Ticks.tableOf cell 0 59649 16

/-- A page indexes up to 128 labels in its first 512 bytes. Only one label occupies the last page. -/
noncomputable def rows (j : ℕ) : Option BillRow :=
  bif Nat.blt j 59649 then (pageBank.find (j/128)).map fun w ↦ rowAt (cell j) w w (j%128) else none

/-- The columns of all sites. -/
noncomputable def lanes : BillLanes := lanesOf bills.find fees.find Real.seedWord

end Domino.Motif.Bind.BillTest.Store
