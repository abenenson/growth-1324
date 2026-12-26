module

public import Growth1324.Lower.Finite.Jumps.OppositeJumps
public import Mathlib.Algebra.BigOperators.Field

/-! # Separate the single jumps from the paired jumps

Eliminate the first coordinate, then the second one. Substituting the
first equation once in the second produces the positive cross term in
the paired interaction. The recursions decrease in the length of the
suffix on the left and the length of the prefix on the right.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Finset
noncomputable section

abbrev Kernel := Code → Code → ℝ

def single (z d : ℝ) (p : Code) (x : Index) :=
  retained z (label p x) [] / d

def left (z d : ℝ) (F : Kernel) (p q : Code) :=
  ∑ x ∈ jumps p, single z d p x * F (rest p x) q

def right (z d : ℝ) (F : Kernel) (p q : Code) :=
  ∑ y ∈ jumps q, single z d q y * F p (before q y)

def both (J F : Kernel) (p q : Code) :=
  ∑ x ∈ jumps p, ∑ y ∈ jumps q,
    J (label p x) (label q y) * F (rest p x) (before q y)

def direct (z d : ℝ) (p q : Code) := retained z p q / d

def seed (z d : ℝ) (p q : Code) :=
  z⁻¹ / d + both (interaction z d) (joint z) p q

def pending (z d : ℝ) (p q : Code) :=
  z⁻¹ / d + both (direct z d) (joint z) p q + right z d (joint z) p q

variable {p q : Code} {g : ℕ} {r : ℝ}

theorem first_eq (hr : SmallRoot g r) (hp : Whole p) (hq : Normal q) :
    joint (rate g) p q = pending (rate g) (den g r) p q +
      left (rate g) (den g r) (joint (rate g)) p q := by
  have hd : 0 < den g r := div_pos (den_pos hr) unit_pos
  have e := congrArg (· / den g r) (untie hr hp hq)
  rw [mul_comm (den g r),mul_div_cancel_right₀ _ hd.ne'] at e
  refine e.trans ?_
  simp only [pending,left,both,single,direct,right,strict,add_div,sum_div,div_mul_eq_mul_div]
  ring

theorem cross (z d : ℝ) (F : Kernel) (p q : Code) :
    both (interaction z d) F p q =
      both (direct z d) F p q + right z d (left z d F) p q := by
  simp only [both,interaction,direct,right,left,single,add_mul,sum_add_distrib,mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ ?_
  ring

theorem last_eq (hr : SmallRoot g r) (hp : Whole p) (hq : Normal q) :
    pending (rate g) (den g r) p q = seed (rate g) (den g r) p q +
      right (rate g) (den g r) (pending (rate g) (den g r)) p q := by
  have e : right (rate g) (den g r) (joint (rate g)) p q =
      right (rate g) (den g r) (pending (rate g) (den g r)) p q +
      right (rate g) (den g r) (left (rate g) (den g r) (joint (rate g))) p q := by
    rw [right,right,right,← sum_add_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [first_eq hr hp (show Normal (before q t) from hq.take _),mul_add]
  rw [pending,e,seed,cross]
  ring

/-- Allow at most n single jumps before entering the remaining kernel. -/
def sweep (T : Kernel → Kernel) (F : Kernel) : ℕ → Kernel
  | 0 => F
  | n+1 => fun p q ↦ F p q + T (sweep T F n) p q

theorem right_eq (hr : SmallRoot g r) (hp : Whole p) (hq : Normal q)
    {n : ℕ} (hn : q.length ≤ n) :
    pending (rate g) (den g r) p q =
      sweep (right (rate g) (den g r)) (seed (rate g) (den g r)) n p q := by
  induction n generalizing q with
  | zero =>
    rw [last_eq hr hp hq,right,sum_eq_zero (fun t ht ↦ by have := (shorter ht).2; omega),
      add_zero,sweep]
  | succ n ih =>
    rw [last_eq hr hp hq]
    simp only [sweep,right]
    congr 1
    refine sum_congr rfl fun y hy ↦ ?_
    rw [ih (show Normal (before q y) from hq.take _) (by have := (shorter hy).2; omega)]

def wrap (z d : ℝ) (F : Kernel) (p q : Code) :=
  sweep (left z d) (sweep (right z d) F q.length) p.length p q

theorem exact_wrap (hr : SmallRoot g r) (hp : Whole p) (hq : Normal q) :
    joint (rate g) p q = wrap (rate g) (den g r) (seed (rate g) (den g r)) p q := by
  unfold wrap
  generalize hn : p.length = n
  have le := hn.le
  clear hn
  induction n generalizing p with
  | zero =>
    rw [first_eq hr hp hq,left,sum_eq_zero (fun t ht ↦ by have := (shorter ht).1; omega),
      add_zero,sweep,right_eq hr hp hq (le_refl q.length)]
  | succ n ih =>
    rw [first_eq hr hp hq,right_eq hr hp hq (le_refl q.length)]
    simp only [sweep,left]
    congr 1
    refine sum_congr rfl fun x hx ↦ ?_
    rw [ih (rest_whole hp hx) (by have := (shorter hx).1; omega)]

theorem wrap_congr {F G : Kernel} (z d : ℝ) {m : ℕ} (hp : Whole p) (hq : Normal q)
    (hm : p.length ≤ m)
    (eq : ∀ a b, Whole a → Normal b → a.length ≤ m → F a b = G a b) :
    wrap z d F p q = wrap z d G p q := by
  have right_congr (n : ℕ) (a b : Code) (ha : Whole a) (hb : Normal b) (h : a.length ≤ m) :
      sweep (right z d) F n a b = sweep (right z d) G n a b := by
    induction n generalizing b with
    | zero => exact eq a b ha hb h
    | succ n ih =>
      simp only [sweep,right,eq a b ha hb h]
      congr 1
      exact sum_congr rfl fun y _ ↦ congrArg (_ * ·) (ih _ (hb.take (fromGap y)))
  unfold wrap
  generalize p.length = n
  induction n generalizing p with
  | zero => exact right_congr _ _ _ hp hq hm
  | succ n ih =>
    simp only [sweep,left]
    refine congrArg₂ (· + ·) (right_congr _ _ _ hp hq hm) ?_
    exact sum_congr rfl fun x hx ↦ congrArg (_ * ·)
      (ih (rest_whole hp hx) ((shorter hx).1.le.trans hm))

/-- Finite expansion by number of paired increments, in opposite orders. -/
def expansion (z d : ℝ) : ℕ → Kernel
  | 0 => wrap z d (fun _ _ ↦ z⁻¹ / d)
  | n+1 => wrap z d (fun p q ↦ z⁻¹ / d +
      both (interaction z d) (expansion z d n) p q)

theorem expansion_eq (hr : SmallRoot g r) (hp : Whole p) (hq : Normal q)
    {n : ℕ} (hn : p.length ≤ n) :
    expansion (rate g) (den g r) n p q = joint (rate g) p q := by
  rw [exact_wrap hr hp hq]
  induction n generalizing p q with
  | zero =>
    rw [expansion]
    apply wrap_congr _ _ hp hq hn
    intro a b _ _ h
    rw [seed,both,sum_eq_zero (fun t ht ↦ by have := (shorter ht).1; omega),add_zero]
  | succ n ih =>
    rw [expansion]
    apply wrap_congr _ _ hp hq hn
    intro a b ha hb h
    rw [seed,both,both]
    congr 1
    refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y _ ↦ ?_
    have hs := rest_whole ha hx
    have hn' : Normal (before b y) := hb.take _
    rw [ih hs hn' (by have := (shorter hx).1; omega),← exact_wrap hr hs hn']

end
end Domino.Checker.Direct.Cuts.Jump
