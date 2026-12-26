import Growth1324.Upper.Check.Payments.Ranges.OneSlot
import Growth1324.Upper.Check.Contours.Close.CloseChecks

/-! One packed test for all slots of a site.

A site is one word of `8*(2*m+1)` fields of 128 bits. For each reserve these are `m` tokens, one
upward digit and `m` outputs. The test compares outputs with rounded tokens plus rounded direct
products, all slots at once. The general bound before rounding exceeds 128 bits, so even
and odd fields are compared separately, with lanes of 256 bits. -/
namespace PriceSlots
open Packed Word22 CloseRule PriceRange
open TableCodec (Bank phi dotAt field)

/-- The factor of a token. -/
abbrev D : ℕ := 2^30-424128020

/-- Coefficient of feature `q` in field `f` of a site. Only the first `m` fields of a reserve
carry a product. -/
def coefAt (d : Bank) (k m q f : ℕ) : ℤ :=
  if f % (2*m+1) < m then d.int (8*k*(f % (2*m+1)) + (k*(f / (2*m+1))+q)) else 0

/-- The constants of one parity. `keep` selects the lanes with a product, and `plus` moves an
output to the bias of a token plus a product. -/
structure Half where
  kit : Kit
  keep : ℕ
  plus : ℕ

structure Half.Is (h : Half) (d : Bank) (k m e : ℕ) : Prop where
  kit : h.kit.Is 60 k 256 (4*(2*m+1)) (2^42) (2^127) (2^131) (2^131) (fun _ => .nearest)
    fun q j => coefAt d k m q (2*j+e)
  keep : h.keep = digits 256 (4*(2*m+1)) fun j =>
    if (2*j+e) % (2*m+1) < m then 2^128-1 else 0
  plus : h.plus = digits 256 (4*(2*m+1)) fun j =>
    if (2*j+e) % (2*m+1) < m then 2^131+2^90-2^127 else 2^131

/-! ## The test -/

/-- Every field of the site is at least `-2^89` and below `2^90-2^89`. -/
def small (ones Z : ℕ) : Bool :=
  decide ((2^127-2^89)*ones ≤ Z) &&
    decide (((Z-(2^127-2^89)*ones) &&& ((2^128-2^90)*ones)) = 0)

/-- Every field times `D`, rounded, with bias `2^90`. -/
def tokens (ones Z : ℕ) : ℕ :=
  masked 30 (D*(Z-(2^127-2^89)*ones) + (2^29+2^120-D*2^89)*ones) ((2^30-1)*ones)

def half (h : Half) (k m e Z T : ℕ) (x : ℕ → ℕ) : Bool :=
  decide (((Z >>> (128*(m+1+e))) &&& h.keep) + h.plus =
    ((T >>> (128*e)) &&& h.keep) + word h.kit 60 k x)

/-- All `8*m` slots of the site whose record is `Z` and whose features are `x`. -/
def site (a b : Half) (ones k m Z : ℕ) (x : ℕ → ℕ) : Bool :=
  small ones Z && strict (tokens ones Z) fun T => half a k m 0 Z T x && half b k m 1 Z T x

/-! ## Lanes -/

theorem and_high {v : ℕ} (h : v < 2^128) (z : (v &&& (2^128-2^90)) = 0) : v < 2^90 := by
  have e := congrArg (· / 2^90) z
  simp only [Nat.and_div_two_pow,Nat.zero_div] at e
  rw [show (2^128-2^90)/2^90 = 2^38-1 by norm_num,Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact h))] at e
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp e

theorem shift_field (W a j : ℕ) :
    ((W >>> (128*a)) >>> (256*j)) % 2^128 = (W >>> (128*(2*j+a))) % 2^128 := by
  rw [← Nat.shiftRight_add]
  congr 2
  ring

/-- Selecting lanes reads the low half of each selected lane. -/
theorem pick (p : ℕ → Prop) [DecidablePred p] (n X : ℕ) :
    (X &&& digits 256 n fun j => if p j then 2^128-1 else 0) =
      digits 256 n fun j => if p j then (X >>> (256*j)) % 2^128 else 0 := by
  induction n generalizing X p with
  | zero => simp [digits]
  | succ n ih =>
    have next := ih (fun j => p (j+1)) (X / 2^256)
    have small : (if p 0 then 2^128-1 else 0) < 2^256 := by split_ifs <;> norm_num
    have cutX : X = X % 2^256 + 2^256*(X / 2^256) := (Nat.mod_add_div _ _).symm
    rw [digits,digits]
    conv_lhs => rw [cutX]
    rw [split_and (Nat.mod_lt _ (Nat.two_pow_pos _)) small,next]
    congr 1
    · split_ifs
      · rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mul_zero,Nat.shiftRight_zero,
          Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 128 ≤ 256))]
      · exact Nat.and_zero _
    · congr 1
      refine digits_congr fun j _ => ?_
      rw [← Nat.shiftRight_eq_div_pow,← Nat.shiftRight_add,
        show 256+256*j = 256*(j+1) by ring]

theorem pack_inj {s n : ℕ} {f g : Vec} (hf : Fits s n f) (hg : Fits s n g)
    (e : pack s n f = pack s n g) {j : ℕ} (hj : j < n) : f j = g j := by
  rw [← digit_at hj hf,e,digit_at hj hg]

/-- What the size test says. The fields are read back with the smaller bias `2^89`. -/
theorem small_fields {ones Z n : ℕ} (one : ones = digits 128 n fun _ => 1) (hZ : Z < 2^(128*n))
    (ok : small ones Z = true) : ∃ v : ℕ → ℕ, (∀ f, f < n → v f < 2^90) ∧
      Z = digits 128 n (fun f => v f + (2^127-2^89)) ∧
      Z - (2^127-2^89)*ones = digits 128 n v := by
  rw [small,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  obtain ⟨le,zero⟩ := ok
  have shift : (2^127-2^89)*ones = digits 128 n fun _ => 2^127-2^89 := by
    rw [one,← digits_const]
  have mask : (2^128-2^90)*ones = digits 128 n fun _ => 2^128-2^90 := by
    rw [one,← digits_const]
  rw [mask] at zero
  generalize hV : Z - (2^127-2^89)*ones = V at zero ⊢
  have back : digits 128 n (fun j => V / 2^(128*j) % 2^128) = V := by
    rw [digits_fields,Nat.mod_eq_of_lt (hV ▸ (Nat.sub_le _ _).trans_lt hZ)]
  refine ⟨fun j => V / 2^(128*j) % 2^128,fun f hf => ?_,?_,back.symm⟩
  · refine and_high (Nat.mod_lt _ (Nat.two_pow_pos 128)) ?_
    rw [← back,digits_and (fun i _ => Nat.mod_lt _ (Nat.two_pow_pos 128))
      (fun i _ => by norm_num)] at zero
    have r := digits_read (s := 128) (n := n) (j := f)
      (f := fun i => (V / 2^(128*i) % 2^128) &&& (2^128-2^90))
      (fun i _ => Nat.and_lt_two_pow _ (by norm_num)) hf
    rw [zero,Nat.zero_div,Nat.zero_mod] at r
    exact r.symm
  · have sum : digits 128 n (fun f => V / 2^(128*f) % 2^128 + (2^127-2^89)) =
        V + (2^127-2^89)*ones := by
      conv_rhs => rw [← back,shift]
      zify
      rw [cast_digits,cast_digits,cast_digits,← pack_add]
      exact pack_eq fun i _ => by push_cast; ring
    rw [sum]
    omega

/-- The token word, field by field. -/
theorem tokens_read {ones Z n : ℕ} (one : ones = digits 128 n fun _ => 1) {v : ℕ → ℕ}
    (hv : ∀ f, f < n → v f < 2^90) (e : Z - (2^127-2^89)*ones = digits 128 n v) {f : ℕ}
    (hf : f < n) : (((tokens ones Z >>> (128*f)) % 2^128 : ℕ) : ℤ) =
      rd 30 .nearest ((D : ℤ)*((v f : ℤ)-2^89)) + 2^90 := by
  have lane (x : ℤ) : ((D : ℤ)*x + (2^29+2^120-D*2^89 : ℕ)) / base 30 =
      rd 30 .nearest ((D : ℤ)*(x-2^89)) + 2^90 := by
    unfold rd
    rw [← Int.add_mul_ediv_left _ _ (Int.ne_of_gt (base_pos 30))]
    congr 1
    norm_num [delta,base]
    ring
  have sum : ((D*(Z-(2^127-2^89)*ones) + (2^29+2^120-D*2^89)*ones : ℕ) : ℤ) =
      pack 128 n fun f => (D : ℤ)*(v f : ℤ) + (2^29+2^120-D*2^89 : ℕ) := by
    rw [e,one,← digits_const,Nat.cast_add,Nat.cast_mul,cast_digits,cast_digits,← pack_mul,
      ← pack_add]
  have fit : Fits 128 n fun f => (D : ℤ)*(v f : ℤ) + (2^29+2^120-D*2^89 : ℕ) := fun i hi => by
    have up : (v i : ℤ) < 2^90 := by exact_mod_cast hv i hi
    have lo := Int.natCast_nonneg (v i)
    norm_num [base] at *
    constructor <;> linarith
  have enc : Encodes 128 n (2^90)
      (fun f => rd 30 .nearest ((D : ℤ)*((v f : ℤ)-2^89))) (tokens ones Z) := by
    unfold Encodes tokens
    rw [show (2^30-1)*ones = low 128 n 30 by rw [one,← digits_const]; rfl,
      signed (by decide) fit sum]
    exact pack_eq fun i _ => lane _
  have room : Fits 128 n fun f => rd 30 .nearest ((D : ℤ)*((v f : ℤ)-2^89)) + 2^90 :=
    fun i hi => by
      have a := fit i hi
      dsimp only
      rw [← lane]
      exact ⟨Int.ediv_nonneg a.1 (base_pos 30).le,
        (Int.ediv_le_self _ a.1).trans_lt a.2⟩
  have r := Packed.read enc room hf
  rw [valueAt,sub_eq_iff_eq_add] at r
  exact r

/-! ## One parity -/

variable {h : Half} {d φ F : Bank} {k m e i : ℕ} {x : ℕ → ℕ}

theorem coef_small (hs : d.stride = 128) (hb : d.bias = 2^127) (q f : ℕ) :
    |coefAt d k m q f| ≤ 2^127 := by
  unfold coefAt
  split_ifs
  · exact int_range d (s := 127) hs hb _
  · norm_num

/-- One selected lane of one parity. -/
theorem half_lane (g : h.Is d k m e) (hs : d.stride = 128) (hb : d.bias = 2^127) (hk : k ≤ 26)
    (hx : ∀ q, q < k → x q < 2^44) {Z T : ℕ} (ok : half h k m e Z T x = true) {j : ℕ}
    (hj : j < 4*(2*m+1)) (live : (2*j+e) % (2*m+1) < m) :
    (((Z >>> (128*(2*j+(m+1+e)))) % 2^128 : ℕ) : ℤ) + (2^90-2^127) =
      (((T >>> (128*(2*j+e))) % 2^128 : ℕ) : ℤ) +
        rd 60 .nearest (total k fun q => ((x q : ℤ)-2^42) * coefAt d k m q (2*j+e)) := by
  have near (l : ℕ) : |exact k x (2^42) (fun q j => coefAt d k m q (2*j+e)) l| + base 60 ≤
      base 60 * 2^131 := by
    have a := bound (K := k) (x := x) (p := 2^42) (X := 2^44) (C := 2^127)
      (c := fun q j => coefAt d k m q (2*j+e)) l (fun q hq => by
        have up : (x q : ℤ) < 2^44 := by exact_mod_cast hx q hq
        have lo := Int.natCast_nonneg (x q)
        rw [abs_le]
        constructor <;> linarith) (by positivity) fun q _ => coef_small hs hb q _
    have b : ((k : ℕ) : ℤ) * (2^44*2^127) ≤ 26*(2^44*2^127) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
    have c : (26 : ℤ)*(2^44*2^127) + base 60 ≤ base 60*2^131 := by norm_num [base]
    linarith
  have enc := encodes (by decide) g.kit (fits (fun l _ => near l) (by norm_num [base]))
  have eq := congrArg (Nat.cast : ℕ → ℤ) (of_decide_eq_true ok)
  unfold Encodes at enc
  rw [Nat.cast_add,Nat.cast_add,enc,g.keep,g.plus,pick,pick,cast_digits,cast_digits,cast_digits,
    ← pack_add,← pack_add] at eq
  have big (y : ℕ) : ((y % 2^128 : ℕ) : ℤ) < 2^128 := by
    exact_mod_cast Nat.mod_lt y (Nat.two_pow_pos 128)
  have one : ((2^131+2^90-2^127 : ℕ) : ℤ) = 2^131+2^90-2^127 := by norm_num
  have two : ((2^131 : ℕ) : ℤ) = 2^131 := by norm_num
  have lane := pack_inj ?_ ?_ eq hj
  · simp only [ite_eq_left live,shift_field] at lane
    rw [one] at lane
    unfold exact at lane
    linarith
  · intro l _
    have a := big ((Z >>> (128*(m+1+e))) >>> (256*l))
    have b := Int.natCast_nonneg ((Z >>> (128*(m+1+e))) >>> (256*l) % 2^128)
    dsimp only
    split_ifs
    · rw [one]
      have r : (0 : ℤ) ≤ 2^131+2^90-2^127 := by norm_num
      have w : (2 : ℤ)^128 + (2^131+2^90-2^127) ≤ base 256 := by norm_num [base]
      constructor <;> linarith
    · rw [two]
      norm_num [base]
  · intro l _
    have a := big ((T >>> (128*e)) >>> (256*l))
    have b := Int.natCast_nonneg ((T >>> (128*e)) >>> (256*l) % 2^128)
    have c := out (a := 132) (o := .nearest) (near l) le_rfl (by norm_num [base])
    have w : base 132 + 2^128 ≤ base 256 := by norm_num [base]
    dsimp only
    split_ifs
    · constructor <;> linarith [c.1,c.2]
    · rw [Nat.cast_zero]
      constructor <;> linarith [c.1,c.2]

/-! ## One site -/

/-- What ties a record, its features and the two banks together. -/
structure Reads (φ F : Bank) (k m i Z : ℕ) (x : ℕ → ℕ) : Prop where
  room : Z < 2^(128*(8*(2*m+1)))
  fields : ∀ f, f < 8*(2*m+1) →
    F.int (8*(2*m+1)*i+f) = (((Z >>> (128*f)) % 2^128 : ℕ) : ℤ) - 2^127
  narrow : ∀ q, q < k → x q < 2^44
  features : ∀ q, q < k → phi φ i q = (x q : ℤ) - 2^42

/-- **One test gives the rule of all `8*m` slots of a site.** -/
theorem site_rule {a b : Half} {ones Z : ℕ} (one : ones = digits 128 (8*(2*m+1)) fun _ => 1)
    (ha : a.Is d k m 0) (hb : b.Is d k m 1) (hs : d.stride = 128) (bias : d.bias = 2^127)
    (hk : k ≤ 26) (g : Reads φ F k m i Z x) (ok : site a b ones k m Z x = true) {r l : ℕ}
    (hr : r < 8) (hl : l < m) : Rule φ d F k m (8*i+r) l := by
  rw [site,Bool.and_eq_true,strict_eq,Bool.and_eq_true] at ok
  obtain ⟨sm,even,odd⟩ := ok
  obtain ⟨v,hv,eZ,eV⟩ := small_fields one g.room sm
  have ground : (2*m+1)*r + (2*m+1) ≤ 8*(2*m+1) := by nlinarith
  have read (f : ℕ) (hf : f < 8*(2*m+1)) : (Z >>> (128*f)) % 2^128 = v f + (2^127-2^89) := by
    rw [Nat.shiftRight_eq_div_pow]
    conv_lhs => rw [eZ]
    exact digits_read (fun j hj => by have := hv j hj; omega) hf
  have value (f : ℕ) (hf : f < 2*m+1) :
      TableCodec.field F m i r f = (v ((2*m+1)*r+f) : ℤ) - 2^89 := by
    have at_ : (2*m+1)*(8*i+r)+f = 8*(2*m+1)*i+((2*m+1)*r+f) := by ring
    rw [TableCodec.field,at_,g.fields _ (by omega),read _ (by omega)]
    norm_num
    ring
  have low_ : ((2*m+1)*r+l) % (2*m+1) = l := by
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  have high : ((2*m+1)*r+l) / (2*m+1) = r := by
    rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),Nat.add_zero]
  have dots : (total k fun q => ((x q : ℤ)-2^42) * coefAt d k m q ((2*m+1)*r+l)) =
      dotAt φ d k i r l := by
    refine total_congr fun q hq => ?_
    rw [coefAt,low_,high,ite_eq_left hl,g.features q hq]
  have lane (c : Half) (e j : ℕ) (hc : c.Is d k m e) (ok : half c k m e Z (tokens ones Z) x = true)
      (hf : 2*j+e = (2*m+1)*r+l) :
      (v ((2*m+1)*r+(m+1+l)) : ℤ) - 2^89 =
        rd 30 .nearest ((D : ℤ)*((v ((2*m+1)*r+l) : ℤ)-2^89)) +
          rd 60 .nearest (dotAt φ d k i r l) := by
    have s := half_lane hc hs bias hk g.narrow ok (j := j) (by omega) (by rw [hf,low_]; exact hl)
    rw [show 2*j+(m+1+e) = (2*m+1)*r+(m+1+l) by omega,read _ (by omega),hf,
      tokens_read one hv eV (by omega),dots] at s
    rw [Nat.cast_add,show ((2^127-2^89 : ℕ) : ℤ) = 2^127-2^89 by norm_num] at s
    linarith
  have main : (v ((2*m+1)*r+(m+1+l)) : ℤ) - 2^89 =
      rd 30 .nearest ((D : ℤ)*((v ((2*m+1)*r+l) : ℤ)-2^89)) +
        rd 60 .nearest (dotAt φ d k i r l) := by
    rcases Nat.mod_two_eq_zero_or_one ((2*m+1)*r+l) with z | z
    · exact lane a 0 (((2*m+1)*r+l)/2) ha even (by omega)
    · exact lane b 1 (((2*m+1)*r+l)/2) hb odd (by omega)
  have i8 : (8*i+r)/8 = i := by omega
  have r8 : (8*i+r)%8 = r := by omega
  have factor : (2^30-424128020 : ℤ) = (D : ℤ) := by norm_num
  rw [Rule,i8,r8,value _ (by omega),value _ (by omega),factor]
  refine ⟨main,?_⟩
  have := hv ((2*m+1)*r+(m+1+l)) (by omega)
  omega

/-! ## All windows from all sites -/

/-- The rule at every slot of every site gives every slot window of the tier. -/
theorem windows_of_sites {p : Gauge.Packet} {t : Bool} {M c : Bank} (f : Form p t φ M d c F)
    (v : PayTab.TreeCache (Gauge.input p)) (o : Outputs F) (cells : Cells p v t φ M d F)
    (all : ∀ i, i < 16796 → ∀ r l, r < 8 → l < (p.sheets t).m →
      Rule φ d F (p.sheets t).k (p.sheets t).m (8*i+r) l) :
    ∀ j, Graph.Binding.Mask.start j < 16796*8*(p.sheets t).m →
      PayBranch.run (Gauge.bundle p) v t (.points .slots) j = true := by
  intro j live
  refine slots_window f v o cells j live fun q hq _ => ?_
  have pos : 0 < (p.sheets t).m := by
    rcases Nat.eq_zero_or_pos (p.sheets t).m with z | z
    · rw [z,Nat.mul_zero] at live
      exact absurd live (Nat.not_lt_zero _)
    · exact z
  have row : q/(p.sheets t).m < 16796*8 :=
    Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hq)
  have s := all (q/(p.sheets t).m/8) (by omega) (q/(p.sheets t).m%8) (q%(p.sheets t).m)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ pos)
  rwa [Nat.div_add_mod] at s

end PriceSlots
