import Growth1324.Upper.Check.Payments.Ranges.Slots.SiteWord
import Growth1324.Upper.Check.Contours.Close.ProductionBanks

/-! The constants of a tier, checked once, and a block of sites read out of the banks. -/
namespace PriceSlots
open Packed Word22 CloseRule PriceRange
open TableCodec (Bank phi)

/-! ## Records of a bank -/

theorem cut_field (W s n l i : ℕ) (hi : i < n) :
    (cut W (s*n) l >>> (s*i)) % 2^s = (W >>> (s*(n*l+i))) % 2^s := by
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [cut,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases hb : b < s
  · have a : s*i+b < s*n := by nlinarith
    have e : s*n*l+(s*i+b) = s*(n*l+i)+b := by ring
    simp only [hb,a,e,decide_true,Bool.true_and]
  · simp only [hb,decide_false,Bool.false_and]

/-- Record `l` of a bank with `n` fields a record and `c` whole records a part. -/
def record (parts : ℕ → ℕ) (n c l : ℕ) : ℕ := cut (parts (l/c)) (128*n) (l%c)

theorem record_read {b : Bank} {n c l i : ℕ} {parts : ℕ → ℕ} (hs : b.stride = 128)
    (hb : b.bias = 2^127) (per : b.per = n*c)
    (here : b.parts.get 0 b.depth (l/c) = parts (l/c)) (hi : i < n) (lt : n*l+i < b.total) :
    b.int (n*l+i) = (((record parts n c l >>> (128*i)) % 2^128 : ℕ) : ℤ) - 2^127 := by
  have q : (n*l+i)/(n*c) = l/c := by
    rw [← Nat.div_div_eq_div_mul,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hi,Nat.add_zero]
  have r : (n*l+i)%(n*c) = n*(l%c)+i := by
    rw [Nat.mod_mul,Nat.mul_add_mod,Nat.mod_eq_of_lt hi,Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt hi,Nat.add_zero,Nat.add_comm]
  rw [Bank.int,ite_eq_left lt,Bank.part,per,q,r,here,valueAt,hs,hb,record,cut_field _ _ _ _ _ hi]

/-- A feature that lies in the first part of the feature bank. -/
theorem feature_read {i j : ℕ} (lt : 26*i+j < 190650) :
    phi Tables.phi i j = (((Tables.phiPart0 >>> (44*(26*i+j))) % 2^44 : ℕ) : ℤ) - 2^42 := by
  have part : Tables.phi.part (26*i+j) = Tables.phiPart0 := by
    change Tables.phi.parts.get 0 2 ((26*i+j)/190650) = _
    rw [Nat.div_eq_of_lt lt]
    rfl
  rw [phi,Bank.nat,part]
  change (((if 26*i+j < 436696 then
    (Tables.phiPart0 >>> (44*((26*i+j)%190650))) % 2^44 else 0 : ℕ) : ℤ)) - 2^42 = _
  rw [ite_eq_left (by omega),Nat.mod_eq_of_lt lt]

/-! ## Constants of a tier -/

def leafAt (lanes : ℕ → ℕ) (k m e q j : ℕ) : ℕ :=
  strict ((2*j+e) % (2*m+1)) fun l => strict ((2*j+e) / (2*m+1)) fun r =>
    if l < m then (lanes l >>> (128*(k*r+q))) % 2^128 else 2^127

/-- The packed column of feature `q`, for one parity. -/
def column (lanes : ℕ → ℕ) (k m e h q : ℕ) : ℕ :=
  pile 256 (fill (4*(2*m+1)) (leafAt lanes k m e q)) h 0

/-- `x` in the lanes with a product and `y` in the others. -/
def choose (m e x y h : ℕ) : ℕ :=
  pile 256 (fill (4*(2*m+1)) fun j => if (2*j+e) % (2*m+1) < m then x else y) h 0

def kitOf (col : List ℕ) (fix rep : ℕ) : Kit := ⟨col,fix,2^127*rep,(2^60-1)*rep,0⟩

theorem ones_of {s n rep : ℕ} (hs : 0 < s) (h : rep*(2^s-1) = 2^(s*n)-1) :
    rep = digits s n fun _ => 1 := by
  have e : digits s n (fun _ => 1) * (2^s-1) = 2^(s*n)-1 :=
    (Fused.geometric s 1 n).trans (Nat.mul_one _)
  have pos : 0 < 2^s-1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  exact Nat.eq_of_mul_eq_mul_right pos (h.trans e.symm)

variable {d : Bank} {k m e h : ℕ} {lanes : ℕ → ℕ}

theorem leaf_eq (read : ∀ l i, l < m → i < 8*k →
      d.int (8*k*l+i) = (((lanes l >>> (128*i)) % 2^128 : ℕ) : ℤ) - 2^127)
    {j : ℕ} (hj : j < 4*(2*m+1)) (he : e < 2) {q : ℕ} (hq : q < k) :
    (leafAt lanes k m e q j : ℤ) = coefAt d k m q (2*j+e) + 2^127 := by
  have hr : (2*j+e)/(2*m+1) < 8 := Nat.div_lt_of_lt_mul (by omega)
  rw [leafAt,strict_eq,strict_eq,coefAt]
  split_ifs with hl
  · have a : k*((2*j+e)/(2*m+1))+q < 8*k := by nlinarith
    rw [read _ _ hl a]
    ring
  · norm_num

/-- The column equalities of one parity, three masks and one sum certify its constants. -/
theorem half_is {col : List ℕ} {fix rep keep plus : ℕ} (he : e < 2)
    (read : ∀ l i, l < m → i < 8*k →
      d.int (8*k*l+i) = (((lanes l >>> (128*i)) % 2^128 : ℕ) : ℤ) - 2^127)
    (tall : 4*(2*m+1) ≤ 2^h) (hrep : rep*(2^256-1) = 2^(256*(4*(2*m+1)))-1)
    (hcol : ∀ q, q < k → col.getD q 0 = column lanes k m e h q)
    (hfix : fix + 2^42 * dot (fun _ => 1) (fun q => col.getD q 0) k =
      (2^191+2^59+2^42*(k*2^127))*rep)
    (hkeep : keep = choose m e (2^128-1) 0 h)
    (hplus : plus = choose m e (2^131+2^90-2^127) (2^131) h) :
    Half.Is ⟨kitOf col fix rep,keep,plus⟩ d k m e := by
  have ones := ones_of (by decide) hrep
  have scale (z : ℕ) : ((z*rep : ℕ) : ℤ) = pack 256 (4*(2*m+1)) fun _ => (z : ℤ) := by
    rw [ones,← digits_const,cast_digits]
  have cols (q : ℕ) (hq : q < k) : ((col.getD q 0 : ℕ) : ℤ) =
      pack 256 (4*(2*m+1)) fun j => coefAt d k m q (2*j+e) + 2^127 := by
    rw [hcol q hq,column,fill_eq tall,cast_digits]
    exact pack_eq fun j hj => leaf_eq read hj he hq
  refine ⟨⟨cols,?_,?_,?_,?_⟩,?_,?_⟩
  · have sum : ((dot (fun _ => 1) (fun q => col.getD q 0) k : ℕ) : ℤ) =
        pack 256 (4*(2*m+1)) fun j => total k fun q => 1 * (coefAt d k m q (2*j+e) + 2^127) := by
      rw [dot_cast,linear 256 _ k (fun _ => 1) (fun q j => coefAt d k m q (2*j+e) + 2^127)]
      refine total_congr fun q hq => ?_
      rw [← cols q hq]
      rfl
    have x := congrArg (Nat.cast : ℕ → ℤ) hfix
    rw [Nat.cast_add,Nat.cast_mul,sum,scale] at x
    rw [show ((2^42 : ℕ) : ℤ) = 2^42 by norm_num,← pack_mul] at x
    have goal : pack 256 (4*(2*m+1)) (fun l => base 60 * 2^131 + delta 60 .nearest -
          2^42 * total k fun q => coefAt d k m q (2*l+e)) +
        pack 256 (4*(2*m+1)) (fun j => 2^42 * total k fun q =>
          1 * (coefAt d k m q (2*j+e) + 2^127)) =
        pack 256 (4*(2*m+1)) fun _ => ((2^191+2^59+2^42*(k*2^127) : ℕ) : ℤ) := by
      rw [← pack_add]
      refine pack_eq fun j _ => ?_
      rw [total_ones]
      push_cast
      norm_num [base,delta]
      ring
    exact add_right_cancel (x.trans goal.symm)
  · exact (scale (2^127)).trans (pack_eq fun _ _ => by norm_num)
  · change (2^60-1)*rep = low 256 _ 60
    rw [ones,← digits_const]
    rfl
  · change ((0 : ℕ) : ℤ) = _
    simp only [sub_self,pack_zero,Nat.cast_zero]
  · rw [hkeep,choose,fill_eq tall]
  · rw [hplus,choose,fill_eq tall]

/-! ## A block of sites -/

/-- The packed test of site `j` of a block. `parts` are its records and `S` its features. -/
def siteAt (a b : Half) (ones k m c : ℕ) (parts : ℕ → ℕ) (features j : ℕ) : Bool :=
  strict (record parts (8*(2*m+1)) c j) fun Z => strict (cut features (44*26) j) fun S =>
    site a b ones k m Z fun q => (S >>> (44*q)) % 2^44

/-- `n` sites, after their features have been cut out of the feature part. -/
def block (a b : Half) (ones k m c : ℕ) (parts : ℕ → ℕ) (features n : ℕ) : Bool :=
  strict (cut features (44*(26*n)) 0) fun S => each (siteAt a b ones k m c parts S) n

/-- A store of the outputs of a tier whose first `n` parts are given. The others are free. -/
structure Stores (F : Bank) (m c n : ℕ) (parts : ℕ → ℕ) : Prop where
  stride : F.stride = 128
  bias : F.bias = 2^127
  per : F.per = 8*(2*m+1)*c
  total : F.total = 8*(2*m+1)*16796
  here : ∀ p, p < n → F.parts.get 0 F.depth p = parts p

theorem Stores.outputs {F : Bank} {c n : ℕ} {parts : ℕ → ℕ} (s : Stores F m c n parts) :
    Outputs F := ⟨s.stride,s.bias⟩

/-- **A block test gives the rule of every slot of its sites.** -/
theorem block_rule {φ F : Bank} {a b : Half} {ones c n s features : ℕ} {parts : ℕ → ℕ}
    (one : ones*(2^128-1) = 2^(128*(8*(2*m+1)))-1) (ha : a.Is d k m 0) (hb : b.Is d k m 1)
    (hs : d.stride = 128) (bias : d.bias = 2^127) (hk : k ≤ 26) (f : Stores F m c n parts)
    (size : s = c*n) (small : s ≤ 16796)
    (read : ∀ i j, i < s → j < 26 →
      phi φ i j = (((features >>> (44*(26*i+j))) % 2^44 : ℕ) : ℤ) - 2^42)
    (ok : block a b ones k m c parts features s = true) {i r l : ℕ} (hi : i < s) (hr : r < 8)
    (hl : l < m) : Rule φ d F k m (8*i+r) l := by
  rw [block,strict_eq,each_iff] at ok
  have t := ok i hi
  rw [siteAt,strict_eq,strict_eq] at t
  refine site_rule (i := i) (ones_of (by decide) one) ha hb hs bias hk ⟨?_,?_,?_,?_⟩ t hr hl
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · intro g hg
    refine record_read f.stride f.bias f.per (f.here _ ?_) hg ?_
    · exact Nat.div_lt_of_lt_mul (size ▸ hi)
    · rw [f.total]
      have := Nat.mul_le_mul_left (8*(2*m+1)) (show i+1 ≤ 16796 by omega)
      rw [Nat.mul_succ] at this
      omega
  · exact fun q _ => Nat.mod_lt _ (Nat.two_pow_pos _)
  · intro q hq
    have in_ : 26*i+q < 26*s := by omega
    have inner : (cut (cut features (44*(26*s)) 0) (44*26) i >>> (44*q)) % 2^44 =
        (features >>> (44*(26*i+q))) % 2^44 := by
      rw [cut_field _ _ _ _ _ (by omega : q < 26),cut_field _ _ _ _ _ in_,Nat.mul_zero,
        Nat.zero_add]
    rw [read i q hi (by omega)]
    exact congrArg (fun z : ℕ => (z : ℤ) - 2^42) inner.symm

end PriceSlots
