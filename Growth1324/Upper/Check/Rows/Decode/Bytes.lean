import Growth1324.Upper.Check.Rows.Dense.StoreTest

/-! Little-endian records inside numerals. Core Lean only.

A file is cut into chunks of `per` whole records, and one chunk is one numeral: byte `b` of the
chunk has weight `256^b`. `file_field` says at which byte a field sits, so a stride is part of a
statement. Every read is total. Past the last record a record is zero.

The files hold two's complement, while the row test reads fields with bias `2^(b-1)`. The two
differ in the top bit of each field, so one exclusive or converts a word: `lift`. The word 0
lifts to a nonzero word, so a stored zero vector is not the word 0, which stands for a missing
one. Fields are read by `P9Leaf.field` and `P9Leaf.fld` throughout. -/
namespace Decode
open P9Leaf (force each field fld used)

theorem force_eq {α : Type} (k : Nat) (f : Nat → α) : force k f = f k := by
  cases k <;> rfl

theorem each_iff {p : Nat → Bool} : ∀ {n : Nat}, each p n = true ↔ ∀ i, i < n → p i = true
  | 0 => ⟨fun _ i hi => absurd hi (Nat.not_lt_zero i),fun _ => rfl⟩
  | n+1 => by
      change (p n && each p n) = true ↔ _
      rw [Bool.and_eq_true,each_iff (n := n)]
      constructor
      · rintro ⟨a,c⟩ i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with g | g
        · exact c i g
        · exact g ▸ a
      · exact fun a => ⟨a n (Nat.lt_succ_self n),fun i hi => a i (Nat.lt_succ_of_lt hi)⟩

/-! ### Fields -/

theorem field_def (b w i : Nat) : field b w i = (w >>> (b*i)) % 2^b := rfl

theorem lane_lt (b w i : Nat) : field b w i < 2^b := Nat.mod_lt _ (Nat.two_pow_pos b)

theorem lane_zero (b i : Nat) : field b 0 i = 0 := by
  rw [field_def,Nat.zero_shiftRight,Nat.zero_mod]

/-- A lane of a lane. `S` is the outer width and `t` the inner one, both in bits. -/
theorem nested {S t w a j : Nat} (h : t*j + t ≤ S) :
    field t (field S w a) j = (w >>> (S*a + t*j)) % 2^t := by
  rw [field_def,field_def]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases hi : i < t
  · have g : t*j + i < S := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) h
    simp only [decide_eq_true hi,decide_eq_true g,Bool.true_and,Nat.add_assoc]
  · simp only [decide_eq_false hi,Bool.false_and]

/-- Cutting a word above a field does not change the field. -/
theorem field_cut {S t w j : Nat} (h : t*j + t ≤ S) : field t (Nat.mod w (2^S)) j = field t w j := by
  have e := nested (w := w) (a := 0) h
  rw [Nat.mul_zero,Nat.zero_add] at e
  exact e

theorem field_shift (b w a i : Nat) : field b (Nat.shiftRight w (b*a)) i = field b w (a+i) := by
  change ((w >>> (b*a)) >>> (b*i)) % 2^b = (w >>> (b*(a+i))) % 2^b
  rw [← Nat.shiftRight_add,Nat.mul_add]

/-! ### Words made of lanes -/

noncomputable section

/-- `f 0` in the lowest lane. -/
def join (b : Nat) (f : Nat → Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun i w => Nat.add w (Nat.mul (f i) (Nat.pow 2 (Nat.mul b i)))) n

theorem join_succ (b : Nat) (f : Nat → Nat) (n : Nat) :
    join b f (n+1) = join b f n + f n * 2^(b*n) := rfl

theorem join_lt {b : Nat} {f : Nat → Nat} : ∀ {n : Nat}, (∀ i, i < n → f i < 2^b) →
    join b f n < 2^(b*n)
  | 0, _ => Nat.two_pow_pos _
  | n+1, h => by
      have a : join b f n < 2^(b*n) := join_lt fun i hi => h i (Nat.lt_succ_of_lt hi)
      have c : (f n + 1)*2^(b*n) ≤ 2^b*2^(b*n) :=
        Nat.mul_le_mul_right _ (h n (Nat.lt_succ_self n))
      have e : 2^(b*(n+1)) = 2^b*2^(b*n) := by
        rw [Nat.mul_succ,Nat.pow_add,Nat.mul_comm]
      rw [Nat.add_mul,Nat.one_mul] at c
      rw [join_succ,e]
      omega

theorem field_join {b : Nat} {f : Nat → Nat} : ∀ {n : Nat}, (∀ i, i < n → f i < 2^b) →
    ∀ {i : Nat}, i < n → field b (join b f n) i = f i
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n+1, h, i, hi => by
      have low : ∀ i, i < n → f i < 2^b := fun i hi => h i (Nat.lt_succ_of_lt hi)
      rw [field_def,join_succ,Nat.shiftRight_eq_div_pow]
      by_cases g : i < n
      · obtain ⟨k,rfl⟩ : ∃ k, n = i+1+k := ⟨n-(i+1),by omega⟩
        have p : 2^(b*(i+1+k)) = 2^(b*i)*(2^b*2^(b*k)) := by
          rw [← Nat.pow_add,← Nat.pow_add]
          exact congrArg _ (by rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.add_assoc])
        have e : f (i+1+k)*2^(b*(i+1+k)) = 2^(b*i)*(2^b*(2^(b*k)*f (i+1+k))) := by
          rw [p,Nat.mul_comm,Nat.mul_assoc,Nat.mul_assoc]
        rw [e,Nat.add_mul_div_left _ _ (Nat.two_pow_pos (b*i)),Nat.add_mul_mod_self_left,
          ← Nat.shiftRight_eq_div_pow]
        exact field_join low g
      · obtain rfl : i = n := by omega
        rw [Nat.mul_comm (f i),Nat.add_mul_div_left _ _ (Nat.two_pow_pos (b*i)),
          Nat.div_eq_of_lt (join_lt low),Nat.zero_add,Nat.mod_eq_of_lt (h i hi)]

/-! ### Two's complement to bias -/

/-- The integer of a raw `b`-bit field in two's complement. -/
def two (b u : Nat) : Int :=
  Int.subNatNat (Nat.xor u (Nat.pow 2 (Nat.pred b))) (Nat.pow 2 (Nat.pred b))

def tops (b n : Nat) : Nat := join b (fun _ => Nat.pow 2 (Nat.pred b)) n

/-- Flip the top bit of each of the `n` fields. -/
def lift (b n w : Nat) : Nat := Nat.xor w (tops b n)

theorem field_lift {b n i : Nat} (hb : 0 < b) (hi : i < n) (w : Nat) :
    field b (lift b n w) i = Nat.xor (field b w i) (2^(b-1)) := by
  have lt : 2^(b-1) < 2^b := Nat.pow_lt_pow_right (by decide) (by omega)
  have t : (tops b n >>> (b*i)) % 2^b = 2^(b-1) :=
    field_join (f := fun _ => 2^(b-1)) (fun _ _ => lt) hi
  change ((w ^^^ tops b n) >>> (b*i)) % 2^b = ((w >>> (b*i)) % 2^b) ^^^ 2^(b-1)
  rw [Nat.shiftRight_xor_distrib,Nat.xor_mod_two_pow,t]

/-- **Conversion.** The biased field of the lifted word is the integer that the file stores. -/
theorem fld_lift {b n i : Nat} (hb : 0 < b) (hi : i < n) (w : Nat) :
    fld b (lift b n w) i = two b (field b w i) := by
  unfold fld
  rw [field_lift hb hi]
  rfl

theorem xor_top {b u : Nat} (h : u < 2^b) : u ^^^ 2^b = 2^b + u := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  rcases Nat.lt_trichotomy i b with g | g | g
  · rw [Nat.testBit_two_pow_add_gt g,Nat.testBit_two_pow_of_ne (by omega),Bool.xor_false]
  · subst g
    rw [Nat.testBit_two_pow_add_eq,Nat.testBit_two_pow_self,Nat.testBit_lt_two_pow h]
    rfl
  · have p : 2^(b+1) ≤ 2^i := Nat.pow_le_pow_right (by decide) g
    have q : 2^(b+1) = 2*2^b := by rw [Nat.pow_succ,Nat.mul_comm]
    rw [Nat.testBit_lt_two_pow (show u < 2^i by omega),
      Nat.testBit_lt_two_pow (show 2^b < 2^i by have := Nat.two_pow_pos b; omega),
      Nat.testBit_lt_two_pow (show 2^b + u < 2^i by omega)]
    rfl

/-- What `two` is, in ordinary terms. -/
theorem two_val {b u : Nat} (h : u < 2^(b+1)) :
    two (b+1) u = if u < 2^b then (u : Int) else (u : Int) - ((2^(b+1) : Nat) : Int) := by
  have q : 2^(b+1) = 2*2^b := by rw [Nat.pow_succ,Nat.mul_comm]
  change Int.subNatNat (u ^^^ 2^b) (2^b) = _
  rw [Int.subNatNat_eq_coe]
  by_cases g : u < 2^b
  · rw [ite_eq_left g,xor_top g]
    omega
  · have v : u - 2^b < 2^b := by omega
    have e : u ^^^ 2^b = u - 2^b := by
      have a : u = (u - 2^b) ^^^ 2^b := by
        rw [xor_top v]
        omega
      calc u ^^^ 2^b = ((u - 2^b) ^^^ 2^b) ^^^ 2^b := congrArg (· ^^^ 2^b) a
        _ = u - 2^b := by rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
    rw [ite_eq_right g,e]
    omega

def i32 (r j : Nat) : Int := two 32 (field 32 r j)
def i64 (r j : Nat) : Int := two 64 (field 64 r j)

/-- A stored 64-bit integer comes back, sign included. -/
theorem two64_encode {v : Int} (lo : -2^63 ≤ v) (hi : v < 2^63) :
    two 64 (v % 2^64).toNat = v := by
  have h : (v % 2^64).toNat < 2^64 := by omega
  rw [two_val (b := 63) h]
  split <;> omega

theorem two32_encode {v : Int} (lo : -2^31 ≤ v) (hi : v < 2^31) :
    two 32 (v % 2^32).toNat = v := by
  have h : (v % 2^32).toNat < 2^32 := by omega
  rw [two_val (b := 31) h]
  split <;> omega

theorem i64_absent (j : Nat) : i64 0 j = 0 := by
  rw [i64,lane_zero]
  decide +kernel

/-- **A stored zero vector is not a missing one.** -/
theorem zero_word : lift 64 26 0 ≠ 0 ∧ ∀ j, j < 26 → fld 64 (lift 64 26 0) j = 0 :=
  ⟨by decide +kernel,fun j hj => by rw [fld_lift (by decide) hj]; exact i64_absent j⟩

/-! ### Files -/

/-- `n` records, cut into chunks of `per`. -/
structure File where
  n : Nat
  per : Nat
  chunk : Nat → Nat

/-- Record `a` of `bytes` bytes. Zero past the end, whatever the last chunk holds there. -/
def File.get (f : File) (bytes a : Nat) : Nat :=
  cond (Nat.blt a f.n)
    (field (Nat.mul 8 bytes) (f.chunk (Nat.div a f.per)) (Nat.mod a f.per)) 0

theorem File.get_lt (f : File) (bytes a : Nat) : f.get bytes a < 2^(8*bytes) := by
  unfold File.get
  cases Nat.blt a f.n with
  | true => exact lane_lt _ _ _
  | false => exact Nat.two_pow_pos _

theorem File.absent {f : File} {a : Nat} (h : f.n ≤ a) (bytes : Nat) : f.get bytes a = 0 := by
  have b : Nat.blt a f.n = false := by
    rw [← Bool.not_eq_true,Nat.blt_eq]
    exact Nat.not_lt.mpr h
  rw [File.get,b]
  rfl

/-- Field `j` (of `T` bytes) of record `a` (of `B` bytes) starts at byte `B*(a % per) + T*j` of
chunk `a / per`. -/
theorem file_field {f : File} {B T a j : Nat} (ha : a < f.n) (h : T*j + T ≤ B) :
    field (8*T) (f.get B a) j =
      (f.chunk (a / f.per) >>> (8*(B*(a % f.per) + T*j))) % 2^(8*T) := by
  have b : Nat.blt a f.n = true := by rw [Nat.blt_eq]; exact ha
  have w : 8*T*j + 8*T ≤ 8*B := by
    rw [Nat.mul_assoc,← Nat.mul_add]
    exact Nat.mul_le_mul_left 8 h
  have e : 8*(B*(a % f.per) + T*j) = 8*B*(a % f.per) + 8*T*j := by
    rw [Nat.mul_add,Nat.mul_assoc,Nat.mul_assoc]
  rw [File.get,b,e]
  exact nested w

/-- The same byte counted from the start of the file. -/
theorem file_byte (B T a j per : Nat) :
    per*B*(a / per) + (B*(a % per) + T*j) = B*a + T*j := by
  have e : per*B*(a / per) = B*(per*(a / per)) := by
    rw [Nat.mul_comm per B,Nat.mul_assoc]
  rw [e,← Nat.add_assoc,← Nat.mul_add,Nat.div_add_mod]

/-! ### Dense tables

`outputs` and `copies` hold used slots only. The record of slot `s` of block `b` is
`st b + low (m b) s`: the first record of the block plus the number of used slots below `s`. -/

def bit (m s : Nat) : Nat := Nat.mod (Nat.shiftRight m s) 2

theorem used_bit (m s : Nat) : used m s = Nat.beq (bit m s) 1 := rfl

theorem used_none (s : Nat) : used 0 s = false := by
  rw [used_bit,bit]
  change Nat.beq ((0 >>> s) % 2) 1 = false
  rw [Nat.zero_shiftRight]
  rfl

def low (m s : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i n => Nat.add n (bit m i)) s

theorem low_succ (m s : Nat) : low m (s+1) = low m s + bit m s := rfl

theorem low_mono {m s t : Nat} (h : s ≤ t) : low m s ≤ low m t := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem low_strict {m s t : Nat} (u : used m s = true) (h : s < t) : low m s < low m t := by
  have e : bit m s = 1 := Nat.eq_of_beq_eq_true u
  have a := low_succ m s
  have g : low m (s+1) ≤ low m t := low_mono h
  omega

theorem low_onto {m : Nat} : ∀ n a : Nat, a < low m n →
    ∃ s, s < n ∧ used m s = true ∧ low m s = a
  | 0, a, h => absurd h (Nat.not_lt_zero a)
  | n+1, a, h => by
      by_cases g : a < low m n
      · obtain ⟨s,hs,u,e⟩ := low_onto n a g
        exact ⟨s,Nat.lt_succ_of_lt hs,u,e⟩
      · have b : bit m n < 2 := Nat.mod_lt _ (by decide)
        have c := low_succ m n
        have o : bit m n = 1 := by omega
        refine ⟨n,Nat.lt_succ_self n,?_,by omega⟩
        rw [used_bit,o]
        rfl

/-- `st` is the running count of used slots over the first `N` blocks. -/
structure Dense (st m : Nat → Nat) (N : Nat) : Prop where
  first : st 0 = 0
  next : ∀ b, b < N → st (b+1) = st b + low (m b) 8

namespace Dense
variable {st m : Nat → Nat} {N : Nat} (h : Dense st m N)
include h

theorem mono {b c : Nat} (bc : b ≤ c) (hc : c ≤ N) : st b ≤ st c := by
  induction bc with
  | refl => exact Nat.le_refl _
  | @step c _ ih =>
    have e := h.next c hc
    have i := ih (Nat.le_of_lt hc)
    change st b ≤ st (c+1)
    omega

/-- Every used slot has a stored record. -/
theorem inside {b s : Nat} (hb : b < N) (hs : s < 8) (u : used (m b) s = true) :
    st b + low (m b) s < st N := by
  have a := low_strict u hs
  have e := h.next b hb
  have g : st (b+1) ≤ st N := h.mono hb (Nat.le_refl N)
  omega

/-- **No alias.** Two used slots never share a record. -/
theorem inj {b c s t : Nat} (hb : b < N) (hc : c < N) (hs : s < 8) (ht : t < 8)
    (u : used (m b) s = true) (v : used (m c) t = true)
    (e : st b + low (m b) s = st c + low (m c) t) : b = c ∧ s = t := by
  have a := low_strict u hs
  have d := low_strict v ht
  have nb := h.next b hb
  have nc := h.next c hc
  rcases Nat.lt_trichotomy b c with g | g | g
  · have i : st (b+1) ≤ st c := h.mono g (Nat.le_of_lt hc)
    omega
  · subst g
    refine ⟨rfl,?_⟩
    rcases Nat.lt_trichotomy s t with w | w | w
    · have := low_strict u w; omega
    · exact w
    · have := low_strict v w; omega
  · have i : st (c+1) ≤ st b := h.mono g (Nat.le_of_lt hb)
    omega

/-- **No leftover.** Every stored record belongs to a used slot. -/
theorem onto : ∀ n : Nat, n ≤ N → ∀ a, a < st n →
    ∃ b s, b < n ∧ s < 8 ∧ used (m b) s = true ∧ st b + low (m b) s = a
  | 0, _, a, ha => by
      rw [h.first] at ha
      exact absurd ha (Nat.not_lt_zero a)
  | n+1, hn, a, ha => by
      by_cases g : a < st n
      · obtain ⟨b,s,hb,r⟩ := onto n (Nat.le_of_lt hn) a g
        exact ⟨b,s,Nat.lt_succ_of_lt hb,r⟩
      · have e := h.next n hn
        obtain ⟨s,hs,u,w⟩ := low_onto (m := m n) 8 (a - st n) (by omega)
        exact ⟨n,s,Nat.lt_succ_self n,hs,u,by omega⟩
end Dense

end

end Decode
