module

public import Growth1324.Lower.Finite.Pages.Tiers.ExponentialBounds

/-! # Two-read exponential banks

`Caps n v x` says that `v` is an upper integer for `exp x` at scale
`2^n`. A bank is certified once, by a chain of cross products. No entry
is derived by a quotient. The wide bank serves the exact tier. The
short bank serves the bulk tier and is checked only against the wide
one.
-/
@[expose] public section
namespace Domino.Tier
open Set

/-- Evaluate a natural number once and pass its literal on. Same idiom as `Domino.Matched.force`. -/
def once {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.casesOn (motive := fun _ ↦ α) n (f 0) fun k ↦ f k.succ

theorem once_eq {α : Type} (n : ℕ) (f : ℕ → α) : once n f = f n := by
  cases n <;> rfl

def upto (n : ℕ) (f : ℕ → Bool) := (List.range n).all f

theorem upto_true {n : ℕ} {f : ℕ → Bool} (h : upto n f = true) {k : ℕ} (hk : k < n) :
    f k = true :=
  List.all_eq_true.mp h k (List.mem_range.mpr hk)

section Real
noncomputable section

def Caps (n v : ℕ) (x : ℝ) : Prop := (2:ℝ)^n * Real.exp x ≤ v

theorem Caps.mul {n m v w z : ℕ} {x y : ℝ} (h : Caps n v x) (k : Caps m w y)
    (le : v*w ≤ z*2^m) : Caps n z (x+y) := by
  have hm : (0:ℝ) < 2^m := by positivity
  have c : (v:ℝ)*w ≤ z*2^m := by exact_mod_cast le
  have p : (2:ℝ)^n * Real.exp x * (2^m * Real.exp y) ≤ v*w :=
    mul_le_mul h k (by positivity) (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_right _ hm
  calc
    (2:ℝ)^n * Real.exp (x+y) * 2^m = 2^n * Real.exp x * (2^m * Real.exp y) := by
      rw [Real.exp_add]; ring
    _ ≤ _ := p.trans c

theorem Caps.zero {n v : ℕ} (h : 2^n ≤ v) : Caps n v 0 := by
  unfold Caps
  rw [Real.exp_zero, mul_one]
  exact_mod_cast h

/-- A geometric chain, starting from any certified entry. -/
theorem Caps.chain {n m g N : ℕ} {x y : ℝ} {f : ℕ → ℕ} (start : Caps n (f 0) x)
    (step : Caps m g y) (ok : ∀ k < N, f k * g ≤ f (k+1) * 2^m) {k : ℕ} (hk : k ≤ N) :
    Caps n (f k) (x + k*y) := by
  induction k with
  | zero => simpa using start
  | succ k ih =>
    have h := (ih (Nat.le_of_succ_le hk)).mul step (ok k hk)
    rwa [show x + (k:ℝ)*y + y = x + ((k+1:ℕ):ℝ)*y by push_cast; ring] at h

/-- Repeated squaring, used once to pass from `1/256` to `1`. -/
theorem Caps.squares {m N : ℕ} {y : ℝ} {f : ℕ → ℕ} (start : Caps m (f 0) y)
    (ok : ∀ k < N, f k * f k ≤ f (k+1) * 2^m) {k : ℕ} (hk : k ≤ N) :
    Caps m (f k) (2^k*y) := by
  induction k with
  | zero => simpa using start
  | succ k ih =>
    have p := ih (Nat.le_of_succ_le hk)
    have h := p.mul p (ok k hk)
    rwa [show (2:ℝ)^k*y + 2^k*y = 2^(k+1)*y by ring] at h

end
end Real

/-- `256^5` times the two order-five polynomials at `1/256`. -/
def riseTop : ℕ := 30240*256^5 + 15120*256^4 + 3360*256^3 + 420*256^2 + 30*256 + 1
def riseBot : ℕ := 30240*256^5 + 3360*256^3 + 30*256 - (15120*256^4 + 420*256^2 + 1)
/-- `256^4` times the two order-four polynomials at `1/256`, for the step down. -/
def fallTop : ℕ := 1680*256^4 + 180*256^2 + 1 - (840*256^3 + 20*256)
def fallBot : ℕ := 1680*256^4 + 840*256^3 + 180*256^2 + 20*256 + 1

private theorem unit_tick : (1/256:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num

theorem rise_caps {m g : ℕ} (h : 2^m * riseTop ≤ g * riseBot) : Caps m g (1/256) := by
  have t := upper5 unit_tick
  have c : (2:ℝ)^m * (riseTop:ℕ) ≤ g * (riseBot:ℕ) := by exact_mod_cast h
  have a : ((riseTop:ℕ):ℝ) = 256^5 * (30240 + 15120*(1/256) + 3360*(1/256)^2 +
      420*(1/256)^3 + 30*(1/256)^4 + (1/256)^5) := by norm_num [riseTop]
  have b : ((riseBot:ℕ):ℝ) = 256^5 * (30240 - 15120*(1/256) + 3360*(1/256)^2 -
      420*(1/256)^3 + 30*(1/256)^4 - (1/256)^5) := by norm_num [riseBot]
  have hb : (0:ℝ) < (riseBot:ℕ) := by exact_mod_cast (by decide : 0 < riseBot)
  apply le_of_mul_le_mul_right _ hb
  calc
    (2:ℝ)^m * Real.exp (1/256) * (riseBot:ℕ) =
        2^m * (256^5 * ((30240 - 15120*(1/256) + 3360*(1/256)^2 - 420*(1/256)^3 +
          30*(1/256)^4 - (1/256)^5) * Real.exp (1/256))) := by rw [b]; ring
    _ ≤ 2^m * (riseTop:ℕ) := by
      rw [a]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t (by positivity)) (by positivity)
    _ ≤ _ := c

theorem fall_caps {m g : ℕ} (h : 2^m * fallTop ≤ g * fallBot) : Caps m g (-(1/256)) := by
  have t := lower4 unit_tick
  have c : (2:ℝ)^m * (fallTop:ℕ) ≤ g * (fallBot:ℕ) := by exact_mod_cast h
  have a : ((fallTop:ℕ):ℝ) = 256^4 * (1680 - 840*(1/256) + 180*(1/256)^2 -
      20*(1/256)^3 + (1/256)^4) := by norm_num [fallTop]
  have b : ((fallBot:ℕ):ℝ) = 256^4 * (1680 + 840*(1/256) + 180*(1/256)^2 +
      20*(1/256)^3 + (1/256)^4) := by norm_num [fallBot]
  have hb : (0:ℝ) < (fallBot:ℕ) := by exact_mod_cast (by decide : 0 < fallBot)
  apply le_of_mul_le_mul_right _ hb
  calc
    (2:ℝ)^m * Real.exp (-(1/256)) * (fallBot:ℕ) =
        2^m * (256^4 * ((1680 + 840*(1/256) + 180*(1/256)^2 + 20*(1/256)^3 +
          (1/256)^4) * Real.exp (-(1/256)))) := by rw [b]; ring
    _ ≤ 2^m * (fallTop:ℕ) := by
      rw [a]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t (by positivity)) (by positivity)
    _ ≤ _ := c

/-- Wide entries at one binary scale. Coarse index `a` stands for `a-32`. -/
structure Wide where
  n : ℕ
  coarse : ℕ → ℕ
  fine : ℕ → ℕ

structure Wide.Above (t : Wide) : Prop where
  coarse : ∀ a ≤ 64, Caps t.n (t.coarse a) ((a:ℝ) - 32)
  fine : ∀ b < 256, Caps t.n (t.fine b) ((b:ℝ)/256)

/-- Untrusted ladder values. `up k` caps `exp (2^k/256)` and `down k` its reciprocal. -/
structure Ladder where
  m : ℕ
  up : ℕ → ℕ
  down : ℕ → ℕ

/-- One pass over 255 fine steps, 64 coarse steps and 16 squarings. Run this
as a single declaration and reuse its theorem for every page. -/
def Wide.check (t : Wide) (l : Ladder) : Bool :=
  Nat.ble (2^l.m * riseTop) (l.up 0 * riseBot) &&
  Nat.ble (2^l.m * fallTop) (l.down 0 * fallBot) &&
  upto 8 (fun k ↦ Nat.ble (l.up k * l.up k) (l.up (k+1) * 2^l.m) &&
    Nat.ble (l.down k * l.down k) (l.down (k+1) * 2^l.m)) &&
  Nat.ble (2^t.n) (t.fine 0) && Nat.ble (2^t.n) (t.coarse 32) &&
  upto 255 (fun b ↦ Nat.ble (t.fine b * l.up 0) (t.fine (b+1) * 2^l.m)) &&
  upto 32 (fun k ↦ Nat.ble (t.coarse (32+k) * l.up 8) (t.coarse (32+(k+1)) * 2^l.m) &&
    Nat.ble (t.coarse (32-k) * l.down 8) (t.coarse (32-(k+1)) * 2^l.m))

theorem Wide.above {t : Wide} {l : Ladder} (ok : t.check l = true) : t.Above := by
  simp only [Wide.check, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨r,f⟩,sq⟩,f0⟩,c0⟩,fs⟩,cs⟩ := ok
  have up0 : Caps l.m (l.up 0) (1/256) := rise_caps (Nat.le_of_ble_eq_true r)
  have dn0 : Caps l.m (l.down 0) (-(1/256)) := fall_caps (Nat.le_of_ble_eq_true f)
  have sq' {k : ℕ} (hk : k < 8) := Bool.and_eq_true_iff.mp (upto_true sq hk)
  have cs' {k : ℕ} (hk : k < 32) := Bool.and_eq_true_iff.mp (upto_true cs hk)
  have up8 : Caps l.m (l.up 8) 1 := by
    have h := Caps.squares (N := 8) up0 (fun k hk ↦ Nat.le_of_ble_eq_true (sq' hk).1) le_rfl
    rwa [show (2:ℝ)^8*(1/256) = 1 by norm_num] at h
  have dn8 : Caps l.m (l.down 8) (-1) := by
    have h := Caps.squares (N := 8) dn0 (fun k hk ↦ Nat.le_of_ble_eq_true (sq' hk).2) le_rfl
    rwa [show (2:ℝ)^8*(-(1/256)) = -1 by norm_num] at h
  constructor
  · intro a ha
    rcases le_total 32 a with h|h
    · have e := Caps.chain (N := 32) (f := fun k ↦ t.coarse (32+k)) (x := 0)
        (Caps.zero (Nat.le_of_ble_eq_true c0)) up8
        (fun k hk ↦ Nat.le_of_ble_eq_true (cs' hk).1) (show a-32 ≤ 32 by omega)
      rw [Nat.add_sub_cancel' h, Nat.cast_sub h] at e
      convert e using 1
      push_cast
      ring
    · have e := Caps.chain (N := 32) (f := fun k ↦ t.coarse (32-k)) (x := 0)
        (Caps.zero (Nat.le_of_ble_eq_true c0)) dn8
        (fun k hk ↦ Nat.le_of_ble_eq_true (cs' hk).2) (show 32-a ≤ 32 by omega)
      rw [Nat.sub_sub_self h, Nat.cast_sub h] at e
      convert e using 1
      push_cast
      ring
  · intro b hb
    have e := Caps.chain (N := 255) (f := t.fine) (x := 0)
      (Caps.zero (Nat.le_of_ble_eq_true f0)) up0
      (fun k hk ↦ Nat.le_of_ble_eq_true (upto_true fs hk)) (show b ≤ 255 by omega)
    convert e using 1
    ring

/-- Short entries. The quartic constant 96 is already divided out of `fine`. -/
structure Short where
  cs : ℕ
  fs : ℕ
  coarse : ℕ → ℕ
  fine : ℕ → ℕ

structure Short.Above (t : Short) : Prop where
  coarse : ∀ a : ℕ, a ≤ 64 → (2:ℝ)^t.cs * Real.exp ((a:ℝ) - 32) ≤ t.coarse a
  fine : ∀ b : ℕ, b < 256 → (2:ℝ)^t.fs * Real.exp ((b:ℝ)/256) ≤ 96 * t.fine b

def Short.check (t : Short) (w : Wide) : Bool :=
  upto 65 (fun a ↦ Nat.ble (2^t.cs * w.coarse a) (t.coarse a * 2^w.n)) &&
  upto 256 (fun b ↦ Nat.ble (2^t.fs * w.fine b) (96 * t.fine b * 2^w.n))

private theorem rescale {n v s z : ℕ} {x : ℝ} (h : Caps n v x) (le : 2^s * v ≤ z * 2^n) :
    (2:ℝ)^s * Real.exp x ≤ z := by
  have c : (2:ℝ)^s * v ≤ z * 2^n := by exact_mod_cast le
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^n)
  calc
    (2:ℝ)^s * Real.exp x * 2^n = 2^s * (2^n * Real.exp x) := by ring
    _ ≤ 2^s * v := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := c

theorem Short.above {t : Short} {w : Wide} (hw : w.Above) (ok : t.check w = true) :
    t.Above := by
  obtain ⟨c,f⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨fun a ha ↦ rescale (hw.coarse a ha) (Nat.le_of_ble_eq_true (upto_true c (by omega))),
    fun b hb ↦ ?_⟩
  have h := rescale (hw.fine b hb) (Nat.le_of_ble_eq_true (upto_true f hb))
  exact_mod_cast h

end Domino.Tier
