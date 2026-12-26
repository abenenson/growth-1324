module

public import Growth1324.Lower.Finite.Sites.Replay.FourStepReplay
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! # Simultaneous linear comparisons

A proposed word already uses the wide layout. There is no trust in a narrow loader or
in a rounded reciprocal. Multiplication in a linear form is by a scalar only. A guard
bit per lane also allows each site to choose its own branch of a disjunction. -/
@[expose] public section
namespace Domino.Motif.Bind.PackedSite

def radix : ℕ := 2^192
def half : ℕ := 2^191

def digit (x i : ℕ) := x / radix^i % radix
def lane (x : ℕ) (a : Fin 80) := digit x a.val

private def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + radix * pack n (fun i ↦ f (i+1))

private theorem pack_add (n : ℕ) (f g : ℕ → ℕ) :
    pack n (fun i ↦ f i + g i) = pack n f + pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack,pack,pack,ih (fun i ↦ f (i+1)) (fun i ↦ g (i+1))]
    ring

private theorem pack_scale (n : ℕ) (f : ℕ → ℕ) (c : ℕ) :
    pack n (fun i ↦ f i * c) = pack n f * c := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,pack,ih (fun i ↦ f (i+1))]
    ring

private theorem pack_congr (n : ℕ) (f g : ℕ → ℕ) (h : ∀ i < n, f i = g i) :
    pack n f = pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack,pack,h 0 (Nat.zero_lt_succ _),
      ih (fun i ↦ f (i+1)) (fun i ↦ g (i+1)) (fun i hi ↦ h _ (Nat.succ_lt_succ hi))]

private theorem digit_pack {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < radix)
    {i : ℕ} (hi : i < n) : digit (pack n f) i = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    have h0 := h 0 (Nat.zero_lt_succ _)
    cases i with
    | zero => simp [digit, pack, Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [digit,pack,pow_succ',← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (show 0 < radix by decide),Nat.div_eq_of_lt h0,zero_add]
      exact ih (f := fun j ↦ f (j+1)) (fun j hj ↦ h _ (Nat.succ_lt_succ hj))
        (Nat.lt_of_succ_lt_succ hi)

private theorem pack_digit {n x : ℕ} (h : x < radix^n) : pack n (digit x) = x := by
  induction n generalizing x with
  | zero => simpa [pack] using (show 0 = x by simp only [pow_zero] at h; omega)
  | succ n ih =>
    have q : x / radix < radix^n := by
      rw [Nat.div_lt_iff_lt_mul (show 0 < radix by decide),← pow_succ]
      exact h
    have e : (fun i ↦ digit x (i+1)) = digit (x/radix) := by
      funext i
      rw [digit,digit,Nat.div_div_eq_div_mul,pow_succ']
    rw [pack,e,ih q,digit,pow_zero,Nat.div_one,Nat.mod_add_div]

private theorem pack_const (x : ℕ) : pack 80 (fun _ ↦ x) = D4Pack.rep x := by
  have one : pack 80 (fun _ ↦ 1) = D4Pack.ones := by decide +kernel
  change pack 80 (fun _ ↦ x) = D4Pack.ones * x
  simpa only [one_mul,one] using pack_scale 80 (fun _ ↦ 1) x

theorem digit_rep {x i : ℕ} (h : x < radix) (hi : i < 80) :
    digit (D4Pack.rep x) i = x := by
  rw [← pack_const]
  exact digit_pack (f := fun _ ↦ x) (fun _ _ ↦ h) hi

private theorem digit_and (x y i : ℕ) :
    digit (x &&& y) i = digit x i &&& digit y i := by
  simp only [digit,radix,← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]

private theorem digit_or (x y i : ℕ) :
    digit (x ||| y) i = digit x i ||| digit y i := by
  simp only [digit,radix,← pow_mul,Nat.or_div_two_pow,Nat.or_mod_two_pow]

def narrow (w : ℕ) : Bool := decide (w < radix^80) && D4Pack.valid w

theorem narrow_sound {w : ℕ} (h : narrow w = true) (i : ℕ) (hi : i < 80) :
    digit w i < 2^52 := by
  have e : w &&& D4Pack.rep (2^52-1) = w := by
    have h' := (Bool.and_eq_true_iff.mp h).2
    change (w &&& D4Pack.rep (2^52-1) == w) = true at h'
    exact eq_of_beq h'
  have t := congrArg (fun x ↦ digit x i) e
  change digit (w &&& D4Pack.rep (2^52-1)) i = digit w i at t
  rw [digit_and,digit_rep (x := 2^52-1) (by decide) hi,Nat.and_two_pow_sub_one_eq_mod] at t
  exact lt_of_eq_of_lt t.symm (Nat.mod_lt (digit w i) (show 0 < 2^52 by decide))

inductive Form where
  | word (w : ℕ)
  | scalar (c : ℕ)
  | plus (x y : Form)
  | times (x : Form) (c : ℕ)

namespace Form

def raw : Form → ℕ
  | word w => w
  | scalar c => D4Pack.rep c
  | plus x y => x.raw + y.raw
  | times x c => x.raw * c

def good : Form → Bool
  | word w => narrow w
  | scalar _ => true
  | plus x y => x.good && y.good
  | times x _ => x.good

def bound : Form → ℕ
  | word _ => 2^52-1
  | scalar c => c
  | plus x y => x.bound + y.bound
  | times x c => x.bound * c

def val : Form → ℕ → ℕ
  | word w, i => digit w i
  | scalar c, _ => c
  | plus x y, i => x.val i + y.val i
  | times x c, i => x.val i * c

private theorem packed {x : Form} (h : x.good = true) :
    pack 80 x.val = x.raw ∧ ∀ i < 80, x.val i ≤ x.bound := by
  induction x with
  | word w =>
    refine ⟨pack_digit (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1),fun i hi ↦ ?_⟩
    exact Nat.le_sub_one_of_lt (narrow_sound h i hi)
  | scalar c => exact ⟨pack_const c,fun _ _ ↦ le_rfl⟩
  | plus x y hx hy =>
    obtain ⟨px,bx⟩ := hx (Bool.and_eq_true_iff.mp h).1
    obtain ⟨py',by'⟩ := hy (Bool.and_eq_true_iff.mp h).2
    refine ⟨?_,fun i hi ↦ Nat.add_le_add (bx i hi) (by' i hi)⟩
    exact (pack_add 80 x.val y.val).trans (congrArg₂ Nat.add px py')
  | times x c hx =>
    obtain ⟨p,b⟩ := hx h
    exact ⟨(pack_scale 80 x.val c).trans (congrArg (· * c) p),
      fun i hi ↦ Nat.mul_le_mul_right c (b i hi)⟩

def guards (x y : Form) : ℕ :=
  if x.good && y.good && decide (x.bound < half) && decide (y.bound < half) then
    (y.raw + D4Pack.rep half - x.raw) &&& D4Pack.rep half
  else 0

private theorem guard_sound {x y : Form} {i : ℕ} (hi : i < 80)
    (h : (digit (guards x y) i).testBit 191 = true) : x.val i ≤ y.val i := by
  unfold guards at h
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨gx,gy⟩,bx⟩,by'⟩ := ok
    obtain ⟨px,ux⟩ := packed gx
    obtain ⟨py',uy⟩ := packed gy
    let diff (j : ℕ) := y.val j + half - x.val j
    have e : pack 80 diff + x.raw = y.raw + D4Pack.rep half := by
      rw [← px,← py',← pack_const,← pack_add,← pack_add]
      apply pack_congr
      intro j hj
      exact Nat.sub_add_cancel (by have u := ux j hj; omega)
    have d : ∀ j < 80, diff j < radix := by
      intro j hj
      have u := uy j hj
      have two : radix = half+half := by decide
      unfold diff
      omega
    rw [← e,Nat.add_sub_cancel,digit_and,digit_pack d hi,Nat.testBit_and] at h
    have le : half ≤ diff i := Nat.ge_two_pow_of_testBit (Bool.and_eq_true_iff.mp h).1
    unfold diff half at le
    omega
  · simp [digit] at h

def le (x y : Form) : Bool := guards x y == D4Pack.rep half

def either (x y u v : Form) : Bool :=
  (guards x y ||| guards u v) == D4Pack.rep half

def read (a : Fin 80) (x : Form) : ℤ := x.val a.val
/-- If every guard bit passes, the two forms are ordered at each of the eighty sites. -/
theorem le_sound {x y : Form} (h : le x y = true) (a : Fin 80) : read a x ≤ read a y := by
  apply Int.ofNat_le.mpr
  apply guard_sound a.isLt
  rw [show guards x y = D4Pack.rep half from eq_of_beq h,
    digit_rep (x := half) (by decide) a.isLt]
  exact Nat.testBit_two_pow_self

theorem either_sound {x y u v : Form} (h : either x y u v = true) (a : Fin 80) :
    read a x ≤ read a y ∨ read a u ≤ read a v := by
  have e : (digit (guards x y ||| guards u v) a.val).testBit 191 = true := by
    rw [show (guards x y ||| guards u v) = D4Pack.rep half from eq_of_beq h,
      digit_rep (x := half) (by decide) a.isLt]
    exact Nat.testBit_two_pow_self
  rw [digit_or,Nat.testBit_or,Bool.or_eq_true] at e
  exact e.imp (fun t ↦ Int.ofNat_le.mpr (guard_sound a.isLt t))
    (fun t ↦ Int.ofNat_le.mpr (guard_sound a.isLt t))

end Form

end Domino.Motif.Bind.PackedSite
