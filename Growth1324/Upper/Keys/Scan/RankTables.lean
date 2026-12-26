import Growth1324.Upper.Keys.Scan.ScanPlan

/-! The rank tables for the key check (`Graph.Binding.check`).

An eighteen-bit format cannot hold the `wide` table, because field 216 is
308864. `Grid` stores five numerals. `Grid.OK` records their packing and bounds, and `Grid.memo_ok` proves agreement at
every argument. It gives `wide`, `lay` and `grp` 20-bit fields, so five hexadecimal
digits are one field. `cat` and `conv` keep the original 16-bit format. -/
namespace Graph.Binding.KeyPack
open Word22
open Packed (digits)

/-- Kind zero, weight ten: `8 * 38608`. -/
theorem wide_big : wideF 216 = 308864 := by
  decide +kernel

/-- Eighteen bits do not hold every `wide` field, whatever the numeral. -/
theorem narrow_false : ¬ ∀ i, i < 220 → wideF i < 2^18 := by
  intro h
  have lt := h 216 (by decide)
  rw [wide_big] at lt
  exact absurd lt (by decide)

structure Grid where
  cat : Nat
  conv : Nat
  wide : Nat
  lay : Nat
  grp : Nat

structure Grid.OK (w : Grid) : Prop where
  cat : w.cat = digits 16 11 catalan
  catLt : ∀ i, i < 11 → catalan i < 2^16
  conv : w.conv = digits 16 110 convF
  convLt : ∀ i, i < 110 → convF i < 2^16
  wide : w.wide = digits 20 220 wideF
  wideLt : ∀ i, i < 220 → wideF i < 2^20
  lay : w.lay = digits 20 24 layF
  layLt : ∀ i, i < 24 → layF i < 2^20
  grp : w.grp = digits 20 11 (total groupWidth)
  grpLt : ∀ i, i < 11 → total groupWidth i < 2^20

def Grid.memo (w : Grid) : Memo where
  cat := look 16 11 w.cat catalan
  conv s i := if i < 11 then look 16 110 w.conv convF (11*s+i)
    else total (convolution catalan s) i
  wide j s i := if j < 2 ∧ i < 11 then look 20 220 w.wide wideF (j+2*(11*s+i))
    else total (widths (layer j) s) i
  lay j m := if j < 2 then look 20 24 w.lay layF (j+2*m) else total (layer j) m
  grp := look 20 11 w.grp (total groupWidth)

theorem Grid.memo_ok {w : Grid} (h : w.OK) : w.memo.OK where
  cat := look_eq h.cat h.catLt
  conv s i := by
    simp only [Grid.memo,look_eq h.conv h.convLt]
    split
    next hi => rw [convF,show (11*s+i)/11 = s by omega,show (11*s+i)%11 = i by omega]
    next => rfl
  wide j s i := by
    simp only [Grid.memo,look_eq h.wide h.wideLt]
    split
    next hi =>
      obtain ⟨hj,hi⟩ := hi
      rw [wideF,show (j+2*(11*s+i))%2 = j by omega,
        show (j+2*(11*s+i))/2/11 = s by omega,show (j+2*(11*s+i))/2%11 = i by omega]
    next => rfl
  lay j m := by
    simp only [Grid.memo,look_eq h.lay h.layLt]
    split
    next hj => rw [layF,show (j+2*m)%2 = j by omega,show (j+2*m)/2 = m by omega]
    next => rfl
  grp m := congrFun (look_eq h.grp h.grpLt) m

/- `conv`: rows `s` = 9 to 0, entries `i` = 10 to 0, four digits each.
Field `11*s+i` is the sum of `catalan k * catalan (s-k)` over `k < i`.
419C 2E9E 2908 25AE 231A 20CE 1E82 1BEE 1894 12FE 0000
25FC 12FE 0D68 0BBB 0AB3 09E1 091D 084B 0743 0596 0000
1E2A 0B2C 0596 03E9 0365 0311 02CB 0285 0231 01AD 0000
1BEE 08F0 035A 01AD 0129 00FF 00E3 00CA 00AE 0084 0000
1B49 084B 02B5 0108 0084 005A 004C 0042 0038 002A 0000
1B19 081B 0285 00D8 0054 002A 001C 0017 0013 000E 0000
1B0B 080D 0277 00CA 0046 001C 000E 0009 0007 0005 0000
1B07 0809 0273 00C6 0042 0018 000A 0005 0003 0002 0000
1B06 0808 0272 00C5 0041 0017 0009 0004 0002 0001 0000
1B06 0808 0272 00C5 0041 0017 0009 0004 0002 0001 0000 -/
def convWord : Nat := 0x419C2E9E290825AE231A20CE1E821BEE189412FE000025FC12FE0D680BBB0AB309E1091D084B0743059600001E2A0B2C059603E90365031102CB0285023101AD00001BEE08F0035A01AD012900FF00E300CA00AE008400001B49084B02B501080084005A004C00420038002A00001B19081B028500D80054002A001C00170013000E00001B0B080D027700CA0046001C000E00090007000500001B070809027300C600420018000A00050003000200001B060808027200C500410017000900040002000100001B060808027200C50041001700090004000200010000

/- `wide`: rows `s` = 9 to 0, entries `i` = 10 to 0, five digits for kind 1 then
five for kind 0. Field `j+2*(11*s+i)` is `total (widths (layer j) s) i`.
329804B680 329804B680 329804B680 2FCD0489D0 2EF6846F00 2C62843960 2A0183FD00 25E7839DA0 202E831100 15DA8217B0 0000000000
0BA08111D0 0BA08111D0 0BA08111D0 0BA08111D0 0ACA010468 0A8800FC28 09B600EB18 08EB00D6F8 077400B4E8 052A007CA8 0000000000
02A0803D60 02A0803D60 02A0803D60 02A0803D60 02A0803D60 025E803940 02498036A0 02038030F0 01BB0029C0 0125001C20 0000000000
009D000DE8 009D000DE8 009D000DE8 009D000DE8 009D000DE8 009D000DE8 0088000C98 0081000BB8 00680009B0 004B0006D0 0000000000
0022000300 0022000300 0022000300 0022000300 0022000300 0022000300 0022000300 001B000290 0018800240 000E800170 0000000000
00088000B0 00088000B0 00088000B0 00088000B0 00088000B0 00088000B0 00088000B0 00088000B0 0006000088 0005000068 0000000000
0001800020 0001800020 0001800020 0001800020 0001800020 0001800020 0001800020 0001800020 0001800020 0000800010 0000000000
0000800008 0000800008 0000800008 0000800008 0000800008 0000800008 0000800008 0000800008 0000800008 0000800008 0000000000
0000000000 0000000000 0000000000 0000000000 0000000000 0000000000 0000000000 0000000000 0000000000 0000000000 0000000000
0000000000 0000000000 0000000000 0000000000 0000000000 0000000000 0000000000 0000000000 0000000000 0000000000 0000000000 -/
def wideWord : Nat := 0x329804B680329804B680329804B6802FCD0489D02EF6846F002C628439602A0183FD0025E7839DA0202E83110015DA8217B000000000000BA08111D00BA08111D00BA08111D00BA08111D00ACA0104680A8800FC2809B600EB1808EB00D6F8077400B4E8052A007CA8000000000002A0803D6002A0803D6002A0803D6002A0803D6002A0803D60025E80394002498036A002038030F001BB0029C00125001C200000000000009D000DE8009D000DE8009D000DE8009D000DE8009D000DE8009D000DE80088000C980081000BB800680009B0004B0006D000000000000022000300002200030000220003000022000300002200030000220003000022000300001B0002900018800240000E800170000000000000088000B000088000B000088000B000088000B000088000B000088000B000088000B000088000B000060000880005000068000000000000018000200001800020000180002000018000200001800020000180002000018000200001800020000180002000008000100000000000000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/- `lay`: entries `m` = 11 to 0, kind 1 then kind 0. Field `j+2*m` is
`total (layer j) m`.
4352E67411 0F8B017BF5 0391205727 00D5D01431 003090049C 000BF00118
000290003E 0000C00010 0000200003 0000100001 0000000000 0000000000 -/
def layWord : Nat := 0x4352E674110F8B017BF5039120572700D5D01431003090049C000BF00118000290003E0000C000100000200003000010000100000000000000000000

/- `grp`: entries 10 to 0 of `total groupWidth`.
67411 66113 655E7 641CB 62CA7 60D51 5E2D3 5A002 52DDE 4352E 00000 -/
def grpWord : Nat := 0x6741166113655E7641CB62CA760D515E2D35A00252DDE4352E00000

theorem convWord_ok : convWord = digits 16 110 convF := by
  decide +kernel

theorem wideWord_ok : wideWord = digits 20 220 wideF := by
  decide +kernel

theorem layWord_ok : layWord = digits 20 24 layF := by
  decide +kernel

theorem grpWord_ok : grpWord = digits 20 11 (total groupWidth) := by
  decide +kernel

theorem Grid.OK.memo_ok {w : Grid} (h : w.OK) : w.memo.OK := Grid.memo_ok h

def grid : Grid := ⟨catWord,convWord,wideWord,layWord,grpWord⟩
/-- The five stored numerals pack the specified entries, each within its allotted field width. -/
theorem grid_ok : grid.OK where
  cat := catWord_ok
  catLt := by decide +kernel
  conv := convWord_ok
  convLt := by decide +kernel
  wide := wideWord_ok
  wideLt := by decide +kernel
  lay := layWord_ok
  layLt := by decide +kernel
  grp := grpWord_ok
  grpLt := by decide +kernel

/-- The complete scan with these five numerals. No table hypothesis remains. -/
theorem grid_scan {S : Store} (cs : List Nat) :
    (∀ x, x ∈ Tile.pieces cs 0 Tile.canon →
      Tile.scan (operandsM grid.memo) (withinM grid.memo) S x.1 x.2 = true) ↔
      check (tables S) = true :=
  Tile.shard_memo grid_ok.memo_ok cs

/-- A `wide` word different from `digits 20 220 wideF` rules out `Grid.OK`. -/
theorem wrong_grid {w : Grid} (bad : w.wide ≠ digits 20 220 wideF) : ¬ w.OK :=
  fun h => bad h.wide

end Graph.Binding.KeyPack
