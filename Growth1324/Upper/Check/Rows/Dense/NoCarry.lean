import Growth1324.Upper.Check.Rows.Dense.StoreTest
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Growth1324.Upper.Rounding.Packed.Basic

/-! Why no lane carries. Uses Mathlib and is outside the import cone of every leaf.

`Low B f n` is the word with `f 0` in its lowest lane, `horner B g n` the one with `g 0` in its
highest. Lane `n` of a sum of products of the two, over `n+1` lanes, is the sum of the inner
products, once that sum of bounds is below the base (`middle_lane`). -/
namespace P9Leaf
open Finset

def Low (B : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, f i * B^i
def rep (B n : ℕ) : ℕ := ∑ i ∈ range n, B^i

theorem low_head (B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    Low B f (n+1) = f 0 + B * Low B (fun i => f (i+1)) n := by
  have h := sum_range_succ' (fun i => f i * B^i) n
  simp only [pow_zero, mul_one] at h
  rw [Low, h, Nat.add_comm, Low, mul_sum]
  exact congrArg (f 0 + ·) (sum_congr rfl fun i _ => by rw [pow_succ]; ring)

theorem low_last (B : ℕ) (f : ℕ → ℕ) (n : ℕ) : Low B f (n+1) = Low B f n + f n * B^n :=
  sum_range_succ _ _

theorem rep_head (B n : ℕ) : rep B (n+1) = 1 + B * rep B n := by
  have h := sum_range_succ' (fun i => B^i) n
  simp only [pow_zero] at h
  rw [rep, h, Nat.add_comm, rep, mul_sum]
  exact congrArg (1 + ·) (sum_congr rfl fun i _ => by rw [pow_succ]; ring)

theorem rep_pow (A : ℕ) : ∀ n, rep (A+1) n * A + 1 = (A+1)^n
  | 0 => by simp [rep]
  | n+1 => by
      have e : rep (A+1) (n+1) = rep (A+1) n + (A+1)^n := sum_range_succ _ _
      calc
        rep (A+1) (n+1) * A + 1 = (rep (A+1) n * A + 1) + (A+1)^n * A := by rw [e]; ring
        _ = (A+1)^(n+1) := by rw [rep_pow A n]; ring

theorem low_le {B X : ℕ} {f : ℕ → ℕ} (h : ∀ i, f i ≤ X) (n : ℕ) : Low B f n ≤ X * rep B n := by
  rw [rep, mul_sum]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (h i)

/-- Reading one lane back. -/
theorem lane {B : ℕ} (hB : 0 < B) : ∀ (k : ℕ) {n : ℕ} {f : ℕ → ℕ}, k < n → (∀ i, f i < B) →
    Low B f n / B^k % B = f k
  | 0, n+1, f, _, h => by
      rw [low_head, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h 0)]
  | k+1, n+1, f, hk, h => by
      rw [low_head, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt (h 0), Nat.zero_add]
      exact lane hB k (Nat.lt_of_succ_lt_succ hk) fun i => h (i+1)

/-- One mask cuts every lane to its low `w` bits. -/
theorem and_comb {w S : ℕ} (hw : w ≤ S) : ∀ m y : ℕ,
    y &&& (2^w-1) * rep (2^S) m = Low (2^S) (fun k => y / 2^(S*k) % 2^w) m
  | 0, y => by simp [rep, Low]
  | m+1, y => by
      have small : 2^w-1 < 2^S := lt_of_lt_of_le
        (Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos) (Nat.pow_le_pow_right (by decide) hw)
      have r : (2^w-1) * rep (2^S) (m+1) = (2^w-1) + 2^S * ((2^w-1) * rep (2^S) m) := by
        rw [rep_head]
        ring
      calc
        y &&& (2^w-1) * rep (2^S) (m+1)
            = (y % 2^S + 2^S * (y / 2^S)) &&& ((2^w-1) + 2^S * ((2^w-1) * rep (2^S) m)) := by
          rw [Nat.mod_add_div, r]
        _ = (y % 2^S &&& (2^w-1)) + 2^S * (y / 2^S &&& (2^w-1) * rep (2^S) m) :=
          Packed.split_and (Nat.mod_lt _ (Nat.two_pow_pos S)) small _ _
        _ = _ := by
          rw [and_comb hw m, Nat.and_two_pow_sub_one_eq_mod,
            Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hw), low_head, Nat.mul_zero, pow_zero, Nat.div_one]
          refine congrArg (fun f => y % 2^w + 2^S * Low (2^S) f m) (funext fun k => ?_)
          rw [Nat.div_div_eq_div_mul, ← pow_add, show S + S*k = S*(k+1) by ring]

theorem comb_eq {w S m : ℕ} (hS : 1 ≤ S) : comb w S m = (2^w-1) * rep (2^S) m := by
  have two : 2 ≤ 2^S := by
    calc 2 = 2^1 := rfl
      _ ≤ 2^S := Nat.pow_le_pow_right (by decide) hS
  rw [rep, Nat.geomSum_eq two, ← pow_mul]
  rfl

/-- A product split at lane `n`, with a bound for what lies below. -/
theorem split {A X Y : ℕ} {f g : ℕ → ℕ} (hf : ∀ i, f i ≤ X) (hg : ∀ i, g i ≤ Y) : ∀ n,
    ∃ H L, horner (A+1) g (n+1) * Low (A+1) f (n+1) =
        H*(A+1)^(n+1) + (∑ i ∈ range (n+1), g i * f i)*(A+1)^n + L ∧
      L ≤ (n+1)*(X*Y)*rep (A+1) n
  | 0 => by
      refine ⟨0, 0, ?_, Nat.zero_le _⟩
      change (0*(A+1) + g 0) * Low (A+1) f 1 = _
      simp [Low]
  | n+1 => by
      obtain ⟨H, L, e, l⟩ := split hf hg n
      refine ⟨H + horner (A+1) g (n+1) * f (n+1), (A+1)*L + g (n+1) * Low (A+1) f (n+1), ?_, ?_⟩
      · change (horner (A+1) g (n+1) * (A+1) + g (n+1)) * Low (A+1) f (n+1+1) = _
        rw [low_last, sum_range_succ (fun i => g i * f i) (n+1)]
        generalize horner (A+1) g (n+1) = h at e ⊢
        generalize Low (A+1) f (n+1) = w at e ⊢
        generalize ∑ i ∈ range (n+1), g i * f i = d at e ⊢
        calc
          (h*(A+1) + g (n+1)) * (w + f (n+1)*(A+1)^(n+1))
              = (A+1)*(h*w) + g (n+1)*w + h*f (n+1)*(A+1)^(n+1+1)
                + g (n+1)*f (n+1)*(A+1)^(n+1) := by ring
          _ = _ := by rw [e]; ring
      · calc
          (A+1)*L + g (n+1) * Low (A+1) f (n+1)
              ≤ (A+1)*((n+1)*(X*Y)*rep (A+1) n) + Y*(X*rep (A+1) (n+1)) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ l) (Nat.mul_le_mul (hg _) (low_le hf _))
          _ = (n+1)*(X*Y)*((A+1)*rep (A+1) n) + X*Y*rep (A+1) (n+1) := by ring
          _ ≤ (n+1)*(X*Y)*rep (A+1) (n+1) + X*Y*rep (A+1) (n+1) := by
            refine Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _
            rw [rep_head]
            exact Nat.le_add_left _ _
          _ = (n+1+1)*(X*Y)*rep (A+1) (n+1) := by ring

/-- The middle lane of a sum of products. `room` is the no-carry condition. -/
theorem middle_lane {A X Y n p : ℕ} {f g : ℕ → ℕ → ℕ} (hf : ∀ r i, f r i ≤ X)
    (hg : ∀ r i, g r i ≤ Y) (room : p*((n+1)*(X*Y)) ≤ A) :
    (∑ r ∈ range p, horner (A+1) (g r) (n+1) * Low (A+1) (f r) (n+1)) / (A+1)^n % (A+1) =
      ∑ r ∈ range p, ∑ i ∈ range (n+1), g r i * f r i := by
  choose H L e l using fun r => split (A := A) (hf r) (hg r) n
  have d : ∑ r ∈ range p, ∑ i ∈ range (n+1), g r i * f r i ≤ A := by
    refine le_trans ?_ room
    calc
      ∑ r ∈ range p, ∑ i ∈ range (n+1), g r i * f r i
          ≤ ∑ _r ∈ range p, ∑ _i ∈ range (n+1), X*Y :=
        sum_le_sum fun r _ => sum_le_sum fun i _ =>
          (Nat.mul_le_mul (hg r i) (hf r i)).trans_eq (Nat.mul_comm Y X)
      _ = p*((n+1)*(X*Y)) := by simp only [sum_const, card_range, smul_eq_mul]
  have small : ∑ r ∈ range p, L r < (A+1)^n := by
    rw [← rep_pow A n]
    refine Nat.lt_succ_of_le ?_
    calc
      ∑ r ∈ range p, L r ≤ ∑ _r ∈ range p, (n+1)*(X*Y)*rep (A+1) n := sum_le_sum fun r _ => l r
      _ = p*((n+1)*(X*Y))*rep (A+1) n := by
        rw [sum_const, card_range, smul_eq_mul, Nat.mul_assoc p]
      _ ≤ A*rep (A+1) n := Nat.mul_le_mul_right _ room
      _ = rep (A+1) n*A := Nat.mul_comm _ _
  rw [sum_congr rfl fun r _ => e r, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul]
  generalize ∑ r ∈ range p, ∑ i ∈ range (n+1), g r i * f r i = D at d ⊢
  generalize ∑ r ∈ range p, L r = K at small ⊢
  generalize ∑ r ∈ range p, H r = J
  have r : J*(A+1)^(n+1) + D*(A+1)^n + K = (A+1)^n*(J*(A+1) + D) + K := by
    rw [pow_succ]
    ring
  rw [r, Nat.mul_add_div (pow_pos (Nat.succ_pos A) n), Nat.div_eq_of_lt small, Nat.add_zero,
    Nat.mul_comm J, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_le d)]

/-! ### The sum of the lanes -/

theorem pow_one_mod (A i : ℕ) : (A+1)^i ≡ 1 [MOD A] := by
  have h : A+1 ≡ 1 [MOD A] := by simp [Nat.ModEq]
  simpa only [one_pow] using h.pow i

theorem low_mod (A : ℕ) (f : ℕ → ℕ) : ∀ n, Low (A+1) f n ≡ ∑ i ∈ range n, f i [MOD A]
  | 0 => Nat.ModEq.refl _
  | n+1 => by
      rw [low_last, sum_range_succ]
      refine (low_mod A f n).add ?_
      simpa only [Nat.mul_one] using (pow_one_mod A n).mul_left (f n)

theorem horner_mod (A : ℕ) (g : ℕ → ℕ) : ∀ n, horner (A+1) g n ≡ ∑ i ∈ range n, g i [MOD A]
  | 0 => Nat.ModEq.refl _
  | n+1 => by
      rw [sum_range_succ]
      change horner (A+1) g n * (A+1) + g n ≡ _ [MOD A]
      refine Nat.ModEq.add_right _ ?_
      simpa only [Nat.mul_one, pow_one] using (horner_mod A g n).mul (pow_one_mod A 1)

theorem sum_mod {A : ℕ} {F G : ℕ → ℕ} (h : ∀ r, F r ≡ G r [MOD A]) : ∀ p,
    ∑ r ∈ range p, F r ≡ ∑ r ∈ range p, G r [MOD A]
  | 0 => Nat.ModEq.refl _
  | p+1 => by
      rw [sum_range_succ, sum_range_succ]
      exact (sum_mod h p).add (h p)

/-! ### Interleaving and extent -/

theorem regroup (F : ℕ → ℕ) (p : ℕ) : ∀ m,
    ∑ r ∈ range p, ∑ k ∈ range m, F (p*k+r) = ∑ c ∈ range (p*m), F c
  | 0 => by simp
  | m+1 => by
      rw [Nat.mul_succ, sum_range_add, ← regroup F p m, ← sum_add_distrib]
      exact sum_congr rfl fun r _ => sum_range_succ _ _

theorem trunc_lt {w n c : ℕ} (a : ℕ) (h : c < n) :
    a % 2^(w*n) / 2^(w*c) % 2^w = a / 2^(w*c) % 2^w := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show w*(c+d+1) = w*c + w*(d+1) by ring, pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_mul_of_pos_right w (Nat.succ_pos d)))]

theorem trunc_ge {w n c : ℕ} (a : ℕ) (h : n ≤ c) : a % 2^(w*n) / 2^(w*c) % 2^w = 0 := by
  rw [Nat.div_eq_of_lt ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w h))), Nat.zero_mod]

theorem sum_trunc {F G : ℕ → ℕ} {n N : ℕ} (h : n ≤ N) (e : ∀ c, c < n → F c = G c)
    (z : ∀ c, n ≤ c → F c = 0) : ∑ c ∈ range N, F c = ∑ c ∈ range n, G c := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  have tail : ∑ c ∈ range t, F (n+c) = 0 := sum_eq_zero fun c _ => z _ (Nat.le_add_right _ _)
  rw [sum_range_add, tail, Nat.add_zero]
  exact sum_congr rfl fun c hc => e c (mem_range.mp hc)

/-- Offsets taken out of an inner product. -/
theorem offsets (β γ : ℕ) (u a : ℕ → ℕ) : ∀ n : ℕ,
    ∑ c ∈ range n, ((u c : ℤ) - β) * ((a c : ℤ) - γ) =
      ((∑ c ∈ range n, u c * a c + n*(β*γ) : ℕ) : ℤ) -
        ((β * (∑ c ∈ range n, a c) + γ * (∑ c ∈ range n, u c) : ℕ) : ℤ)
  | 0 => by simp
  | n+1 => by
      rw [sum_range_succ, offsets β γ u a n, sum_range_succ, sum_range_succ, sum_range_succ]
      push_cast
      ring

end P9Leaf
