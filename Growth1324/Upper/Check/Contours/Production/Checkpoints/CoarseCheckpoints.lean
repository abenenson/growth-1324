import Growth1324.Upper.Check.Contours.Production.Checkpoints.FineCheckpoints

/-! The checkpoint word of a coarse site from its stored record of 1480 fields, as in the fine tier. -/
namespace RealWalk.Coarse
open Packed Word22
open TableCodec (Bank)

/-! ## The stored record -/

/-- Fields `a` to `a+1479`. They lie in one part or in two neighbouring parts. -/
def record (P : ℕ → ℕ) (a : ℕ) : ℕ :=
  strict (a/65536) fun p => strict (a%65536) fun o =>
    if o+1480 ≤ 65536 then (P p >>> (128*o)) % 2^(128*1480)
    else ((P p >>> (128*o)) % 2^(128*(65536-o)) |||
      ((P (p+1) % 2^(128*1480)) <<< (128*(65536-o)))) % 2^(128*1480)

theorem record_lt (P : ℕ → ℕ) (a : ℕ) : record P a < 2^(128*1480) := by
  rw [record,strict_eq,strict_eq]
  generalize 128*1480 = m
  split <;> exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem lt_wider {x m n : ℕ} (h : x < 2^m) (l : m ≤ n) : x < 2^n :=
  h.trans_le (Nat.pow_le_pow_right (by decide) l)

theorem record_field (P : ℕ → ℕ) (a : ℕ) {j : ℕ} (hj : j < 1480) :
    record P a / 2^(128*j) % 2^128 = (P ((a+j)/65536) >>> (128*((a+j)%65536))) % 2^128 := by
  obtain ⟨p,o,ho,rfl⟩ : ∃ p o, o < 65536 ∧ a = 65536*p+o :=
    ⟨a/65536,a%65536,Nat.mod_lt _ (by decide),(Nat.div_add_mod a 65536).symm⟩
  have d : (65536*p+o)/65536 = p := by omega
  have m : (65536*p+o)%65536 = o := by omega
  rw [record,strict_eq,strict_eq,d,m,← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases hb : b < 128
  swap
  · simp only [hb,decide_false,Bool.false_and]
  simp only [hb,decide_true,Bool.true_and,Nat.testBit_shiftRight]
  split
  · next h =>
    rw [Nat.testBit_mod_two_pow,show (65536*p+o+j)/65536 = p by omega,
      show (65536*p+o+j)%65536 = o+j by omega,
      decide_eq_true (show 128*j+b < 128*1480 by omega),Bool.true_and,Nat.testBit_shiftRight]
    exact congrArg _ (by omega)
  · next h =>
    rw [Nat.testBit_mod_two_pow,decide_eq_true (show 128*j+b < 128*1480 by omega),Bool.true_and,
      Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
      Nat.testBit_mod_two_pow]
    by_cases c : o+j < 65536
    · rw [show (65536*p+o+j)/65536 = p by omega,show (65536*p+o+j)%65536 = o+j by omega,
        decide_eq_true (show 128*j+b < 128*(65536-o) by omega),
        decide_eq_false (show ¬ (128*j+b ≥ 128*(65536-o)) by omega)]
      simp only [Bool.true_and,Bool.false_and,Bool.or_false]
      exact congrArg _ (by omega)
    · rw [show (65536*p+o+j)/65536 = p+1 by omega,show (65536*p+o+j)%65536 = o+j-65536 by omega,
        decide_eq_false (show ¬ 128*j+b < 128*(65536-o) by omega),
        decide_eq_true (show 128*j+b ≥ 128*(65536-o) by omega),
        decide_eq_true (show 128*j+b-128*(65536-o) < 128*1480 by omega)]
      simp only [Bool.true_and,Bool.false_and,Bool.false_or]
      exact congrArg _ (by omega)

/-! ## The checkpoint word of the coarse tier -/

/-- Lanes 0 to 91 and lane 184 of every block carry stored numbers. -/
def low92 (j : ℕ) : Bool := Nat.blt (j%185) 92
def last (j : ℕ) : Bool := Nat.beq (j%185) 184

def block : ℕ := (2^(192*1480)-1)/(2^(192*185)-1)
def keep : ℕ := (2^(192*92)-1) * block
def high : ℕ := (2^192-1) * 2^(192*184) * block
def rest : ℕ := 2^161 * ones 192 1480 - 2^127 * ((ones 192 92 + 2^(192*184)) * block)

/-- One comparison with 1480 computed lanes for each constant. -/
theorem keep_eq : keep = CloseRule.pile 192 (CloseRule.fill 1480 fun j =>
    if low92 j then 2^192-1 else 0) 12 0 := by decide +kernel
theorem high_eq : high = CloseRule.pile 192 (CloseRule.fill 1480 fun j =>
    if last j then 2^192-1 else 0) 12 0 := by decide +kernel
theorem rest_eq : rest = CloseRule.pile 192 (CloseRule.fill 1480 fun j =>
    if low92 j || last j then 2^161-2^127 else 2^161) 12 0 := by decide +kernel

/-- The checkpoint word at record address `a`. -/
def point (P : ℕ → ℕ) (a : ℕ) : ℕ :=
  strict (widen (record P a)) fun w => rest + (w &&& keep) + ((w <<< (192*92)) &&& high)

theorem point_digits (P : ℕ → ℕ) (a : ℕ) : point P a = digits 192 1480 fun j =>
    (if low92 j || last j then 2^161-2^127 else 2^161) +
    (if low92 j then (P ((a+j)/65536) >>> (128*((a+j)%65536))) % 2^128 else 0) +
    (if last j then (P ((a+(j-92))/65536) >>> (128*((a+(j-92))%65536))) % 2^128 else 0) := by
  have size : record P a < 2^(128*4096) :=
    lt_wider (record_lt P a) (by decide)
  have small (i : ℕ) (_ : i < 4096) : record P a / 2^(128*i) % 2^128 < 2^192 :=
    (Nat.mod_lt _ (Nat.two_pow_pos _)).trans (by decide)
  have lane {j : ℕ} (hj : j < 1480) : widen (record P a) / 2^(192*j) % 2^192 =
      (P ((a+j)/65536) >>> (128*((a+j)%65536))) % 2^128 := by
    rw [widen_eq size,digits_read small (by omega),record_field P a hj]
  rw [point,strict_eq,keep_eq,high_eq,rest_eq,CloseRule.fill_eq (by decide),
    CloseRule.fill_eq (by decide),CloseRule.fill_eq (by decide),pick,pick,digits_plus,digits_plus]
  refine digits_congr fun j hj => ?_
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
  · split
    · exact lane hj
    · rfl
  · split
    · next h =>
      have l : j%185 = 184 := Nat.eq_of_beq_eq_true h
      obtain ⟨i,rfl⟩ : ∃ i, j = 92+i := ⟨j-92,by omega⟩
      rw [lane_shift,lane (by omega),Nat.add_sub_cancel_left]
    · rfl

/-- The header that every coarse fold bank must have. -/
structure Fold (F : Bank) : Prop where
  stride : F.stride = 128
  per : F.per = 65536
  total : F.total = 24858080
  bias : F.bias = 2^127

theorem int_read {F : Bank} (h : Fold F) {i : ℕ} (hi : i < 24858080) :
    F.int i = (((F.parts.get 0 F.depth (i/65536) >>> (128*(i%65536))) % 2^128 : ℕ) : ℤ) - 2^127 := by
  rw [Bank.int,ite_eq_left (by rw [h.total]; exact hi),valueAt,Bank.part,h.stride,h.per,h.bias]

/-- The packed word is the production checkpoint of the site, for the parts that its record uses. -/
theorem point_eq {F : Bank} (h : Fold F) {P : ℕ → ℕ} {r : ℕ} (hr : r < 16796)
    (parts : ∀ j, j < 1480 → F.parts.get 0 F.depth ((1480*r+j)/65536) = P ((1480*r+j)/65536)) :
    TableCodec.checkpoint F 92 r = point P (1480*r) := by
  rw [TableCodec.checkpoint]
  have e : (pack 192 (8*(2*92+1)) fun j =>
      let l := j % (2*92+1)
      let r' := j / (2*92+1)
      (if l < 92 then TableCodec.field F 92 r r' l
        else if l = 2*92 then TableCodec.field F 92 r r' 92 else 0) + 2^161) =
      (point P (1480*r) : ℤ) := by
    rw [point_digits,cast_digits]
    refine pack_eq fun j hj => ?_
    have hj : j < 1480 := hj
    change (if j % 185 < 92 then F.int (185*(8*r+j/185)+j%185)
      else if j % 185 = 184 then F.int (185*(8*r+j/185)+92) else 0) + 2^161 = _
    by_cases a : j % 185 < 92
    · have s : low92 j = true := by rw [low92,Nat.blt_eq]; exact a
      have n : last j = false := Bool.eq_false_of_not_eq_true fun u => by
        have := Nat.eq_of_beq_eq_true u
        omega
      rw [ite_eq_left a,show 185*(8*r+j/185)+j%185 = 1480*r+j by omega,int_read h (by omega),
        parts j hj,s,n]
      simp only [Bool.true_or,ite_true,Bool.false_eq_true,ite_false]
      push_cast
      omega
    have s : low92 j = false := Bool.eq_false_of_not_eq_true fun u => a (by
      rw [low92,Nat.blt_eq] at u
      exact u)
    by_cases b : j % 185 = 184
    · have n : last j = true := by rw [last,b]; rfl
      rw [ite_eq_right a,ite_eq_left b,show 185*(8*r+j/185)+92 = 1480*r+(j-92) by omega,
        int_read h (by omega),parts (j-92) (by omega),s,n]
      simp only [Bool.or_true,ite_true,Bool.false_eq_true,ite_false]
      push_cast
      omega
    · have n : last j = false := Bool.eq_false_of_not_eq_true fun u => b (Nat.eq_of_beq_eq_true u)
      rw [ite_eq_right a,ite_eq_right b,s,n]
      norm_num
  rw [e,Int.toNat_natCast]

end RealWalk.Coarse
