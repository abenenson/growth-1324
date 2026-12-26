import Growth1324.Upper.Check.Contours.Close.ProductionBanks

/-! The checkpoint word of a fine site from its stored record of 2792 fields.

The record has fields of 128 bits and the word has lanes of 192 bits. Twelve masked shifts move all
fields at once, so the kernel makes about sixty numbers for a site instead of thousands. -/
namespace RealWalk
open Packed Word22
open TableCodec (Bank)

/-! ## Digits -/

/-- For s > 0, a one in each of n lanes of s bits. -/
def ones (s n : ℕ) : ℕ := (2^(s*n)-1)/(2^s-1)

theorem ones_eq {s : ℕ} (hs : 0 < s) (n : ℕ) : ones s n = digits s n fun _ => 1 := by
  have e : digits s n (fun _ => 1) * (2^s-1) = 2^(s*n)-1 :=
    (Fused.geometric s 1 n).trans (Nat.mul_one _)
  have pos : 0 < 2^s-1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  rw [ones,← e,Nat.mul_div_cancel _ pos]

theorem digits_plus (s n : ℕ) (f g : ℕ → ℕ) :
    digits s n f + digits s n g = digits s n fun i => f i + g i := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [digits,digits,digits,← ih (fun i => f (i+1)) (fun i => g (i+1))]
    ring

theorem digits_times (s n c : ℕ) (f : ℕ → ℕ) :
    c * digits s n f = digits s n fun i => c * f i := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [digits,digits,← ih (fun i => f (i+1))]
    ring

/-- Two neighbouring lanes make one lane of twice the width. -/
theorem digits_pair (s k : ℕ) (g : ℕ → ℕ) :
    digits (s+s) k (fun t => g (2*t) + 2^s * g (2*t+1)) = digits s (2*k) g := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 from rfl,digits,digits,digits,← ih (fun i => g (i+1+1)),pow_add]
    ring_nf

/-! ## Widening -/

/-- Lanes hold two blocks of `b` fields. Move the upper block up by `64*b` bits. -/
def stage (b k w : ℕ) : ℕ :=
  strict w fun w => strict (w &&& ((2^(128*b)-1) * ones (192*b+192*b) k)) fun a =>
    a + ((w-a) <<< (64*b))

theorem stage_eq {b : ℕ} (hb : 0 < b) (k : ℕ) {lo hi : ℕ → ℕ} (hl : ∀ t, lo t < 2^(128*b))
    (hh : ∀ t, hi t < 2^(128*b)) :
    stage b k (digits (192*b+192*b) k fun t => lo t + 2^(128*b) * hi t) =
      digits (192*b+192*b) k fun t => lo t + 2^(192*b) * hi t := by
  have wide : 2^(128*b) * 2^(128*b) ≤ 2^(192*b+192*b) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have fit (t : ℕ) : lo t + 2^(128*b) * hi t < 2^(192*b+192*b) := by
    have a := hl t
    have c : 2^(128*b) * (hi t + 1) ≤ 2^(128*b) * 2^(128*b) := Nat.mul_le_mul_left _ (hh t)
    rw [Nat.mul_succ] at c
    omega
  have small : 2^(128*b)-1 < 2^(192*b+192*b) := by
    have a : 2^(128*b) ≤ 2^(192*b+192*b) := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.two_pow_pos (128*b)
    omega
  have low : (digits (192*b+192*b) k fun t => lo t + 2^(128*b) * hi t) &&&
      ((2^(128*b)-1) * ones (192*b+192*b) k) = digits (192*b+192*b) k lo := by
    rw [ones_eq (by omega),← digits_const,digits_and (fun i _ => fit i) (fun _ _ => small)]
    refine digits_congr fun t _ => ?_
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hl t)]
  have whole : (digits (192*b+192*b) k fun t => lo t + 2^(128*b) * hi t) =
      digits (192*b+192*b) k lo + 2^(128*b) * digits (192*b+192*b) k hi := by
    rw [digits_times,digits_plus]
  rw [stage,strict_eq,strict_eq,low,whole,Nat.add_sub_cancel_left,Nat.shiftLeft_eq,
    ← digits_plus,← digits_times,show 192*b = 128*b+64*b by omega,pow_add]
  ring

/-- Blocks of `b` narrow fields, one block to a wide lane. -/
def level (v : ℕ → ℕ) (b k : ℕ) : ℕ :=
  digits (192*b) k fun t => digits 128 b fun i => v (b*t+i)

theorem level_step {v : ℕ → ℕ} (hv : ∀ i, v i < 2^128) {b : ℕ} (hb : 0 < b) (k : ℕ) :
    stage b k (level v (2*b) k) = level v b (2*k) := by
  have fit (a : ℕ → ℕ) : digits 128 b (fun i => v (a i)) < 2^(128*b) := digits_lt fun _ _ => hv _
  have e : level v (2*b) k = digits (192*b+192*b) k fun t =>
      digits 128 b (fun i => v (b*(2*t)+i)) + 2^(128*b) * digits 128 b (fun i => v (b*(2*t+1)+i)) := by
    rw [level,show 192*(2*b) = 192*b+192*b by omega]
    refine digits_congr fun t _ => ?_
    rw [Nat.two_mul b,digits_split]
    refine congrArg₂ (fun x y => x + 2^(128*b) * y) (digits_congr fun i _ => ?_)
      (digits_congr fun i _ => ?_)
    · exact congrArg v (by ring)
    · exact congrArg v (by ring)
  rw [e,stage_eq hb k (fun _ => fit _) (fun _ => fit _)]
  exact digits_pair (192*b) k fun u => digits 128 b fun i => v (b*u+i)

def widen (x : ℕ) : ℕ :=
  stage 1 2048 <| stage 2 1024 <| stage 4 512 <| stage 8 256 <| stage 16 128 <| stage 32 64 <|
  stage 64 32 <| stage 128 16 <| stage 256 8 <| stage 512 4 <| stage 1024 2 <| stage 2048 1 x

theorem widen_eq {x : ℕ} (hx : x < 2^(128*4096)) :
    widen x = digits 192 4096 fun j => x / 2^(128*j) % 2^128 := by
  let v := fun j => x / 2^(128*j) % 2^128
  have hv (i : ℕ) : v i < 2^128 := Nat.mod_lt _ (Nat.two_pow_pos _)
  have one (s : ℕ) (f : ℕ → ℕ) : digits s 1 f = f 0 := by
    rw [digits,digits,Nat.mul_zero,Nat.add_zero]
  have top : x = level v 4096 1 := by
    have e : digits 128 4096 (fun i => v (4096*0+i)) = digits 128 4096 v :=
      digits_congr fun i _ => congrArg v (by omega)
    rw [level,one,e]
    exact ((digits_fields 128 4096 x).trans (Nat.mod_eq_of_lt hx)).symm
  have bottom : level v 1 4096 = digits 192 4096 v := by
    refine digits_congr fun t _ => ?_
    change v (1*t+0) + 2^128 * 0 = v t
    rw [Nat.mul_zero,Nat.add_zero,Nat.one_mul,Nat.add_zero]
  have s (b k : ℕ) (hb : 0 < b) := level_step hv hb k
  rw [widen]
  conv_lhs => rw [top]
  rw [s 2048 1 (by decide),s 1024 2 (by decide),s 512 4 (by decide),s 256 8 (by decide),
    s 128 16 (by decide),s 64 32 (by decide),s 32 64 (by decide),s 16 128 (by decide),
    s 8 256 (by decide),s 4 512 (by decide),s 2 1024 (by decide),s 1 2048 (by decide)]
  exact bottom

/-! ## Lane selection -/

theorem pick (w n : ℕ) (sel : ℕ → Bool) :
    w &&& digits 192 n (fun j => if sel j then 2^192-1 else 0) =
      digits 192 n fun j => if sel j then w / 2^(192*j) % 2^192 else 0 := by
  have mask (i : ℕ) (_ : i < n) : (if sel i then 2^192-1 else 0) < 2^192 := by split <;> decide
  have lt := digits_lt mask
  have cut : w &&& digits 192 n (fun j => if sel j then 2^192-1 else 0) =
      (w % 2^(192*n)) &&& digits 192 n (fun j => if sel j then 2^192-1 else 0) := by
    have e := Nat.and_mod_two_pow (a := w)
      (b := digits 192 n fun j => if sel j then 2^192-1 else 0) (n := 192*n)
    rw [Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right lt)] at e
    exact e
  rw [cut,← digits_fields,digits_and (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _)) mask]
  refine digits_congr fun j _ => ?_
  split
  · rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod]
  · exact Nat.and_zero _

theorem lane_shift (w m i : ℕ) : (w <<< (192*m)) / 2^(192*(m+i)) = w / 2^(192*i) := by
  rw [Nat.shiftLeft_eq,Nat.mul_add 192,pow_add,Nat.mul_comm w,
    Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _)]

/-! ## The stored record -/

/-- Fields `a` to `a+2791`. They lie in one part or in two neighbouring parts. -/
def record (P : ℕ → ℕ) (a : ℕ) : ℕ :=
  strict (a/65536) fun p => strict (a%65536) fun o =>
    if o+2792 ≤ 65536 then (P p >>> (128*o)) % 2^(128*2792)
    else ((P p >>> (128*o)) % 2^(128*(65536-o)) |||
      ((P (p+1) % 2^(128*2792)) <<< (128*(65536-o)))) % 2^(128*2792)

theorem record_lt (P : ℕ → ℕ) (a : ℕ) : record P a < 2^(128*2792) := by
  rw [record,strict_eq,strict_eq]
  generalize 128*2792 = m
  split <;> exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem lt_wider {x m n : ℕ} (h : x < 2^m) (l : m ≤ n) : x < 2^n :=
  h.trans_le (Nat.pow_le_pow_right (by decide) l)

theorem record_field (P : ℕ → ℕ) (a : ℕ) {j : ℕ} (hj : j < 2792) :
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
      decide_eq_true (show 128*j+b < 128*2792 by omega),Bool.true_and,Nat.testBit_shiftRight]
    exact congrArg _ (by omega)
  · next h =>
    rw [Nat.testBit_mod_two_pow,decide_eq_true (show 128*j+b < 128*2792 by omega),Bool.true_and,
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
        decide_eq_true (show 128*j+b-128*(65536-o) < 128*2792 by omega)]
      simp only [Bool.true_and,Bool.false_and,Bool.false_or]
      exact congrArg _ (by omega)

/-! ## The checkpoint word of the fine tier -/

/-- Lanes 0 to 173 and lane 348 of every block carry stored numbers. -/
def low174 (j : ℕ) : Bool := Nat.blt (j%349) 174
def last (j : ℕ) : Bool := Nat.beq (j%349) 348

def block : ℕ := (2^(192*2792)-1)/(2^(192*349)-1)
def keep : ℕ := (2^(192*174)-1) * block
def high : ℕ := (2^192-1) * 2^(192*348) * block
def rest : ℕ := 2^161 * ones 192 2792 - 2^127 * ((ones 192 174 + 2^(192*348)) * block)

/-- One comparison with 2792 computed lanes for each constant. -/
theorem keep_eq : keep = CloseRule.pile 192 (CloseRule.fill 2792 fun j =>
    if low174 j then 2^192-1 else 0) 12 0 := by decide +kernel
theorem high_eq : high = CloseRule.pile 192 (CloseRule.fill 2792 fun j =>
    if last j then 2^192-1 else 0) 12 0 := by decide +kernel
theorem rest_eq : rest = CloseRule.pile 192 (CloseRule.fill 2792 fun j =>
    if low174 j || last j then 2^161-2^127 else 2^161) 12 0 := by decide +kernel

/-- The checkpoint word at record address `a`. -/
def point (P : ℕ → ℕ) (a : ℕ) : ℕ :=
  strict (widen (record P a)) fun w => rest + (w &&& keep) + ((w <<< (192*174)) &&& high)

theorem point_digits (P : ℕ → ℕ) (a : ℕ) : point P a = digits 192 2792 fun j =>
    (if low174 j || last j then 2^161-2^127 else 2^161) +
    (if low174 j then (P ((a+j)/65536) >>> (128*((a+j)%65536))) % 2^128 else 0) +
    (if last j then (P ((a+(j-174))/65536) >>> (128*((a+(j-174))%65536))) % 2^128 else 0) := by
  have size : record P a < 2^(128*4096) :=
    lt_wider (record_lt P a) (by decide)
  have small (i : ℕ) (_ : i < 4096) : record P a / 2^(128*i) % 2^128 < 2^192 :=
    (Nat.mod_lt _ (Nat.two_pow_pos _)).trans (by decide)
  have lane {j : ℕ} (hj : j < 2792) : widen (record P a) / 2^(192*j) % 2^192 =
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
      have l : j%349 = 348 := Nat.eq_of_beq_eq_true h
      obtain ⟨i,rfl⟩ : ∃ i, j = 174+i := ⟨j-174,by omega⟩
      rw [lane_shift,lane (by omega),Nat.add_sub_cancel_left]
    · rfl

/-- The header that every fine fold bank must have. -/
structure Fold (F : Bank) : Prop where
  stride : F.stride = 128
  per : F.per = 65536
  total : F.total = 46894432
  bias : F.bias = 2^127

theorem int_read {F : Bank} (h : Fold F) {i : ℕ} (hi : i < 46894432) :
    F.int i = (((F.parts.get 0 F.depth (i/65536) >>> (128*(i%65536))) % 2^128 : ℕ) : ℤ) - 2^127 := by
  rw [Bank.int,ite_eq_left (by rw [h.total]; exact hi),valueAt,Bank.part,h.stride,h.per,h.bias]

/-- The packed word is the production checkpoint of the site, for the parts that its record uses. -/
theorem point_eq {F : Bank} (h : Fold F) {P : ℕ → ℕ} {r : ℕ} (hr : r < 16796)
    (parts : ∀ j, j < 2792 → F.parts.get 0 F.depth ((2792*r+j)/65536) = P ((2792*r+j)/65536)) :
    TableCodec.checkpoint F 174 r = point P (2792*r) := by
  rw [TableCodec.checkpoint]
  have e : (pack 192 (8*(2*174+1)) fun j =>
      let l := j % (2*174+1)
      let r' := j / (2*174+1)
      (if l < 174 then TableCodec.field F 174 r r' l
        else if l = 2*174 then TableCodec.field F 174 r r' 174 else 0) + 2^161) =
      (point P (2792*r) : ℤ) := by
    rw [point_digits,cast_digits]
    refine pack_eq fun j hj => ?_
    have hj : j < 2792 := hj
    change (if j % 349 < 174 then F.int (349*(8*r+j/349)+j%349)
      else if j % 349 = 348 then F.int (349*(8*r+j/349)+174) else 0) + 2^161 = _
    by_cases a : j % 349 < 174
    · have s : low174 j = true := by rw [low174,Nat.blt_eq]; exact a
      have n : last j = false := Bool.eq_false_of_not_eq_true fun u => by
        have := Nat.eq_of_beq_eq_true u
        omega
      rw [ite_eq_left a,show 349*(8*r+j/349)+j%349 = 2792*r+j by omega,int_read h (by omega),
        parts j hj,s,n]
      simp only [Bool.true_or,ite_true,Bool.false_eq_true,ite_false]
      push_cast
      omega
    have s : low174 j = false := Bool.eq_false_of_not_eq_true fun u => a (by
      rw [low174,Nat.blt_eq] at u
      exact u)
    by_cases b : j % 349 = 348
    · have n : last j = true := by rw [last,b]; rfl
      rw [ite_eq_right a,ite_eq_left b,show 349*(8*r+j/349)+174 = 2792*r+(j-174) by omega,
        int_read h (by omega),parts (j-174) (by omega),s,n]
      simp only [Bool.or_true,ite_true,Bool.false_eq_true,ite_false]
      push_cast
      omega
    · have n : last j = false := Bool.eq_false_of_not_eq_true fun u => b (Nat.eq_of_beq_eq_true u)
      rw [ite_eq_right a,ite_eq_right b,s,n]
      norm_num
  rw [e,Int.toNat_natCast]

end RealWalk
