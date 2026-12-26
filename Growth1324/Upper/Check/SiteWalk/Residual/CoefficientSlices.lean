import Growth1324.Upper.Check.Contours.Close.CloseChecks
import Growth1324.Upper.Keys.Scan.Fields
import Growth1324.Upper.Check.Production.CoefficientFile

/-! Tables that are part of the coefficient file. The file is stored once, in chunks of 1024
entries of 64 bits in two's complement. A table is a run of entries. It is not stored again: the
kernel computes its packed form from the chunks. -/
namespace PacketFields
open Packed Word22
open TableCodec (Bank)
open CloseRule (pile fill)

/-- Entry `a` of a coefficient file. For the file of a packet this is `Decode.mapZ`. -/
def entry (F : Decode.File) (a : ℕ) : ℤ := Decode.two 64 (F.get 8 a)

/-- For `a%1024+n ≤ 1024*p` and `n ≤ 2^h`, pack entries `a` to `a+n-1` with bias `2^63`. -/
def slice (c : ℕ → ℕ) (a n p h : ℕ) : ℕ :=
  ((digits 65536 p (fun i => c (a/1024+i) % 2^65536) >>> (64*(a%1024))) % 2^(64*n)) ^^^
    pile 64 (fill n fun _ => 2^63) h 0

def sliceBank (F : Decode.File) (a n p h : ℕ) : Bank :=
  ⟨64,131072,n,2^63,0,.leaf (slice F.chunk a n p h)⟩

theorem digit_bit {s n j b : ℕ} {f : ℕ → ℕ} (h : ∀ i, i < n → f i < 2^s) (hj : j < n)
    (hb : b < s) : (digits s n f).testBit (s*j+b) = (f j).testBit b := by
  rw [← digits_read h hj,← Nat.shiftRight_eq_div_pow,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]
  simp only [hb,decide_true,Bool.true_and]

theorem slice_field {c : ℕ → ℕ} {a n p h i : ℕ} (tall : n ≤ 2^h) (room : a%1024+n ≤ 1024*p)
    (hi : i < n) : (slice c a n p h >>> (64*i)) % 2^64 =
      ((c ((a+i)/1024) >>> (64*((a+i)%1024))) % 2^64) ^^^ 2^63 := by
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [slice,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_xor]
  by_cases hb : b < 64
  · have inn : 64*i+b < 64*n := by omega
    have top : (pile 64 (fill n fun _ => 2^63) h 0).testBit (64*i+b) = (2^63).testBit b := by
      rw [CloseRule.fill_eq tall]
      exact digit_bit (f := fun _ => 2^63) (fun _ _ => by norm_num) hi hb
    have at' : 64*(a%1024)+(64*i+b) =
        65536*((a%1024+i)/1024) + (64*((a+i)%1024)+b) := by omega
    have q : (a%1024+i)/1024 < p := by omega
    have e : a/1024+(a%1024+i)/1024 = (a+i)/1024 := by omega
    have low : 64*((a+i)%1024)+b < 65536 := by omega
    rw [top,at',digit_bit (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _)) q low,e,
      Nat.testBit_mod_two_pow]
    simp only [hb,inn,low,decide_true,Bool.true_and]
  · have big : (2^63).testBit b = false := by
      rw [Nat.testBit_two_pow]
      exact decide_eq_false (by omega)
    simp only [hb,big,decide_false,Bool.false_and,Bool.xor_false]

/-- A computed table reads the entries of the file. -/
theorem slice_int {F : Decode.File} {a n p h i : ℕ} (per : F.per = 1024) (tall : n ≤ 2^h)
    (room : a%1024+n ≤ 1024*p) (one : n ≤ 131072) (size : a+n ≤ F.n) (hi : i < n) :
    (sliceBank F a n p h).int i = entry F (a+i) := by
  have lt : i < 131072 := hi.trans_le one
  have part : (sliceBank F a n p h).part i = slice F.chunk a n p h := by
    rw [Bank.part]
    change (PayTab.Tab.leaf (slice F.chunk a n p h)).get 0 0 (i/131072) = _
    rw [Nat.div_eq_of_lt lt]
    rfl
  have got : F.get 8 (a+i) = (F.chunk ((a+i)/1024) >>> (64*((a+i)%1024))) % 2^64 := by
    unfold Decode.File.get
    rw [(Nat.blt_eq.mpr (by omega) : Nat.blt (a+i) F.n = true),per]
    rfl
  rw [Bank.int,part]
  change (if i < n then valueAt 64 (i % 131072) (2^63) (slice F.chunk a n p h) else 0) = _
  rw [ite_eq_left hi,Nat.mod_eq_of_lt lt,valueAt,slice_field tall room hi,entry,got]
  change _ = Int.subNatNat _ (2^63)
  rw [Int.subNatNat_eq_coe]
  push_cast
  rfl

end PacketFields
