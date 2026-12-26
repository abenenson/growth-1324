import Growth1324.Upper.Check.Payments.Ranges.BankPresence

/-! Site records cut out of a fold bank whose parts do not follow the sites.

The packet stores its fold tables in parts of 65536 fields of 128 bits. The price tests read whole
sites, and a site may cross from one part into the next. `slab` cuts any run of fields out of the
stored parts, over one border at most. `cuts` is the bank of the same numbers in parts of whole
sites. Its parts are computed, so no number is stored twice. The rule and the test of the price
modules are used as they stand. -/

namespace RealTables
open PriceSlots
open Word22 (strict strict_eq)
open TableCodec (Bank)
open PayTab (Tab)

/-! ## One run of fields -/

/-- `n` fields of 128 bits from field `a` on, as one word. A part that is not stored reads as 0. -/
def slab (F : Bank) (n a : ℕ) : ℕ :=
  strict (a / F.per) fun q => strict (a % F.per) fun r =>
    cond (Nat.ble (r+n) F.per) ((F.parts.get 0 F.depth q >>> (128*r)) % 2^(128*n))
      (strict (F.per-r) fun c => (F.parts.get 0 F.depth q >>> (128*r)) % 2^(128*c) +
        2^(128*c) * (F.parts.get 0 F.depth (q+1) % 2^(128*(n-c))))

theorem shift_read (W r : ℕ) {n x : ℕ} (hx : x < n) :
    (((W >>> (128*r)) % 2^(128*n)) >>> (128*x)) % 2^128 = (W >>> (128*(r+x))) % 2^128 := by
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases hb : b < 128
  · have a : 128*x+b < 128*n := by omega
    have e : 128*r+(128*x+b) = 128*(r+x)+b := by omega
    simp only [hb,a,e,decide_true,Bool.true_and]
  · simp only [hb,decide_false,Bool.false_and]

theorem mod_read (W : ℕ) {n x : ℕ} (hx : x < n) :
    ((W % 2^(128*n)) >>> (128*x)) % 2^128 = (W >>> (128*x)) % 2^128 := by
  have s := shift_read W 0 hx
  rwa [Nat.mul_zero,Nat.shiftRight_zero,Nat.zero_add] at s

theorem spot {n s : ℕ} (q : ℕ) (h : s < n) : (n*q+s)/n = q ∧ (n*q+s)%n = s := by
  constructor
  · rw [Nat.mul_add_div (Nat.zero_lt_of_lt h),Nat.div_eq_of_lt h,Nat.add_zero]
  · rw [Nat.mul_add_mod,Nat.mod_eq_of_lt h]

/-- **Field `j` of a slab is field `a+j` of the bank,** also behind a border. -/
theorem slab_read {F : Bank} {n a j : ℕ} (hn : n ≤ F.per) (hj : j < n) :
    (slab F n a >>> (128*j)) % 2^128 =
      (F.parts.get 0 F.depth ((a+j)/F.per) >>> (128*((a+j)%F.per))) % 2^128 := by
  obtain ⟨q,r,lt,rfl⟩ : ∃ q r, r < F.per ∧ a = F.per*q+r :=
    ⟨a/F.per,a%F.per,Nat.mod_lt _ (by omega),(Nat.div_add_mod _ _).symm⟩
  have at_ := spot q lt
  rw [slab,strict_eq,strict_eq,at_.1,at_.2]
  by_cases h : r+n ≤ F.per
  · have at2 := spot q (show r+j < F.per by omega)
    rw [Nat.ble_eq_true_of_le h,Bool.cond_true,shift_read _ _ hj,Nat.add_assoc,at2.1,at2.2]
  · have b : Nat.ble (r+n) F.per = false :=
      Bool.eq_false_iff.mpr fun c => h (Nat.le_of_ble_eq_true c)
    obtain ⟨c,hc⟩ : ∃ c, F.per-r = c := ⟨_,rfl⟩
    rw [b,Bool.cond_false,strict_eq,hc]
    have low := Nat.mod_lt (F.parts.get 0 F.depth q >>> (128*r)) (Nat.two_pow_pos (128*c))
    rcases Nat.lt_or_ge j c with y | y
    · have at2 := spot q (show r+j < F.per by omega)
      rw [low_read low y,shift_read _ _ y,Nat.add_assoc,at2.1,at2.2]
    · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le y
      have e : F.per*q+r+(c+x) = F.per*(q+1)+x := by
        rw [Nat.mul_add,Nat.mul_one]
        omega
      have at2 := spot (q+1) (show x < F.per by omega)
      rw [high_read low,mod_read _ (show x < n-c by omega),e,at2.1,at2.2]

/-! ## The bank in parts of whole sites -/

/-- Part `p` of `s` sites, with `m` outputs a row. -/
def piece (F : Bank) (m s p : ℕ) : ℕ := slab F (8*(2*m+1)*s) (8*(2*m+1)*s*p)

/-- The same numbers, `s` sites to a part. -/
def cuts (F : Bank) (m s : ℕ) : Bank :=
  ⟨128,8*(2*m+1)*s,8*(2*m+1)*16796,2^127,15,Tab.fill (piece F m s) 15 0⟩

theorem cuts_part (F : Bank) (m s : ℕ) {p : ℕ} (hp : p < 2^15) :
    (cuts F m s).parts.get 0 (cuts F m s).depth p = piece F m s p := by
  change (Tab.fill (piece F m s) 15 0).get 0 15 p = _
  rw [Tab.read,ite_eq_left hp,Nat.zero_add]

/-- What the cut asks of a fold bank: its header, and room for a part of `s` sites. -/
structure Fits (F : Bank) (m s : ℕ) : Prop where
  stride : F.stride = 128
  bias : F.bias = 2^127
  total : F.total = 8*(2*m+1)*16796
  live : 0 < s
  room : 8*(2*m+1)*s ≤ F.per

/-- **Both banks hold the same numbers at every place.** -/
theorem cuts_int {F : Bank} {m s : ℕ} (f : Fits F m s) : (cuts F m s).int = F.int := by
  funext i
  have pos : 0 < 8*(2*m+1)*s := Nat.mul_pos (by omega) f.live
  unfold Bank.int
  rw [show (cuts F m s).total = F.total from f.total.symm]
  split
  · next lt =>
    have p : i/(8*(2*m+1)*s) < 2^15 := by
      refine Nat.div_lt_of_lt_mul ?_
      rw [f.total] at lt
      refine lt.trans_le ?_
      rw [Nat.mul_assoc (8*(2*m+1))]
      have := f.live
      exact Nat.mul_le_mul_left _ (by omega)
    have g : (cuts F m s).part i = piece F m s (i/(8*(2*m+1)*s)) := cuts_part F m s p
    have r := slab_read (F := F) (a := 8*(2*m+1)*s*(i/(8*(2*m+1)*s))) f.room (Nat.mod_lt i pos)
    rw [Nat.div_add_mod] at r
    rw [g,Packed.valueAt,Packed.valueAt,f.stride,f.bias]
    exact congrArg (fun z : ℕ => (z : ℤ) - 2^127) r
  · rfl

theorem cuts_group (F : Bank) (m s : ℕ) : Group (cuts F m s) m s 0 (2^15) (piece F m s) :=
  ⟨rfl,rfl,rfl,rfl,fun p hp => by rw [Nat.zero_add]; exact cuts_part F m s hp⟩

/-! ## The rule of a site -/

/-- The rule of a site reads a fold bank only through its numbers. -/
theorem rule_same {φ d c V F : Bank} {k m i : ℕ} (e : V.int = F.int) :
    SiteRule φ d c V k m i = SiteRule φ d c F k m i := by
  have f : TableCodec.field V = TableCodec.field F := by
    funext a b x y
    exact congrFun e _
  have o : PriceSlots.output V = PriceSlots.output F := by
    funext a b x
    unfold PriceSlots.output
    rw [f]
  unfold SiteRule PriceRange.Rule RowRule slack
  rw [f,o]

/-- **All sites of a tier** from the unchanged span test on the cut parts, 32 sites a test. -/
theorem sites_of {d c F : Bank} {k m h ones s : ℕ} {a b : Half} {g : Turns}
    (t : Tools d c k m h ones a b g) (f : Fits F m s)
    (ok : ∀ q, 32*q < 16796 →
      span a b g c ones k m h s (piece F m s) q (32*q) (min 32 (16796-32*q)) = true)
    (i : ℕ) (hi : i < 16796) : SiteRule _root_.Tables.phi d c F k m i := by
  have pos := f.live
  rw [← rule_same (cuts_int f)]
  have e := group_rule (B := 0) (size := 16796) t (cuts_group F m s) pos rfl (by omega)
    (by omega) (fun q hq => by rw [Nat.zero_add]; exact ok q hq) hi
  rwa [Nat.mul_zero,Nat.zero_add] at e

end RealTables
