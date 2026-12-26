module

public import Growth1324.Lower.Finite.Pages.Tiers.ExponentialBanks
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # One subtraction for a whole row of comparisons

A row stores its lanes at a common stride `k+1`. The top bit of
each lane is free, so one guarded subtraction decides every
comparison in the row. A short list names the lanes that did not
pass. The list is untrusted. A lane that failed and is not listed
makes the row fail.
-/
@[expose] public section
namespace Domino.Tier

def pack (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pack w f n + f n * 2^(w*n)

theorem pack_congr {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) :
    pack w f n = pack w g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pack, pack, ih fun j hj ↦ h j (hj.trans n.lt_succ_self), h n n.lt_succ_self]

theorem pack_add (w : ℕ) (f g : ℕ → ℕ) (n : ℕ) :
    pack w f n + pack w g n = pack w (fun j ↦ f j + g j) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack, pack, pack, ← ih]; ring

theorem pack_mul (w c : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    c * pack w f n = pack w (fun j ↦ c * f j) n := by
  induction n with
  | zero => exact Nat.mul_zero c
  | succ n ih => rw [pack, pack, ← ih]; ring

theorem pack_zero (w n : ℕ) : pack w (fun _ ↦ 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack, ih, Nat.zero_mul]

/-- Splitting a word into lanes and packing them again keeps its low part. -/
theorem pack_parts (w v n : ℕ) :
    pack w (fun j ↦ v / 2^(w*j) % 2^w) n = v % 2^(w*n) := by
  induction n with
  | zero => rw [pack, Nat.mul_zero, pow_zero, Nat.mod_one]
  | succ n ih =>
    rw [pack, ih, show w*(n+1) = w*n + w by ring, pow_add, Nat.mod_mul,
      Nat.mul_comm (2^(w*n))]

theorem mask_bit {v m i : ℕ} (h : Nat.beq (Nat.land v m) v = true) (t : v.testBit i = true) :
    m.testBit i = true := by
  have e := congrArg (fun z ↦ z.testBit i) (Nat.eq_of_beq_eq_true h)
  change (v &&& m).testBit i = v.testBit i at e
  rw [Nat.testBit_and, t, Bool.true_and] at e
  exact e

theorem pack_lt {w n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j < 2^w) : pack w f n < 2^(w*n) := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    have a := ih fun j hj ↦ h j (hj.trans n.lt_succ_self)
    rw [pack]
    calc
      pack w f n + f n * 2^(w*n) < 2^(w*n) + f n * 2^(w*n) := Nat.add_lt_add_right a _
      _ = (f n + 1) * 2^(w*n) := by ring
      _ ≤ 2^w * 2^(w*n) := Nat.mul_le_mul_right _ (h n n.lt_succ_self)
      _ = 2^(w*(n+1)) := by rw [← pow_add, show w + w*n = w*(n+1) by ring]

/-- If all entries fit in `w` bits, reading any packed lane `j < n` returns its entry. -/
theorem pack_digit {w n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j < 2^w) {j : ℕ} (hj : j < n) :
    pack w f n / 2^(w*j) % 2^w = f j := by
  induction n with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ n ih =>
    have low := pack_lt fun j hj ↦ h j (hj.trans n.lt_succ_self)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt|eq
    · have r := ih (fun j hj ↦ h j (hj.trans n.lt_succ_self)) lt
      have e : f n * 2^(w*n) = f n * 2^(w*(n-j-1)) * 2^w * 2^(w*j) := by
        rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]
        congr 2
        obtain ⟨d,rfl⟩ : ∃ d, n = j+1+d := ⟨n-(j+1), by omega⟩
        rw [show j+1+d-j-1 = d by omega]
        ring
      rw [pack, e, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_right, r]
    · subst eq
      rw [pack, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt low, Nat.zero_add,
        Nat.mod_eq_of_lt (h j hj)]

theorem pack_bit {w n k : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j < 2^w) (hk : k < w)
    {j : ℕ} (hj : j < n) : (pack w f n).testBit (w*j+k) = (f j).testBit k := by
  rw [← Nat.testBit_shiftRight, Nat.shiftRight_eq_div_pow, ← pack_digit h hj,
    Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and]

theorem top_bit {k x : ℕ} (h : x < 2^(k+1)) : x.testBit k = decide (2^k ≤ x) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have a : x / 2^k < 2 := Nat.div_lt_of_lt_mul (by rwa [pow_succ] at h)
  rw [Nat.mod_eq_of_lt a]
  refine decide_eq_decide.mpr ⟨fun e ↦ ?_,fun le ↦ ?_⟩
  · by_contra lt
    rw [Nat.div_eq_of_lt (Nat.lt_of_not_le lt)] at e
    exact absurd e (by decide)
  · have := Nat.div_pos le (Nat.two_pow_pos k)
    omega

/-- One guard bit at the top of each lane. -/
def tops (k n : ℕ) := pack (k+1) (fun _ ↦ 2^k) n

/-- The bits claimed for the listed exceptions. -/
def excused (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | j :: l => 2^((k+1)*j+k) ||| excused k l

theorem excused_bit {k i : ℕ} {l : List ℕ} (h : (excused k l).testBit ((k+1)*i+k) = true) :
    i ∈ l := by
  induction l with
  | nil => simp [excused] at h
  | cons j l ih =>
    rw [excused, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with e|t
    · rw [Nat.testBit_two_pow, decide_eq_true_eq] at e
      have : i = j := Nat.eq_of_mul_eq_mul_left k.succ_pos (Nat.add_right_cancel e.symm)
      exact List.mem_cons.mpr (Or.inl this)
    · exact List.mem_cons_of_mem _ (ih t)

/-- `P` holds supplies, `Q` holds costs and `G` is the shared guard row. -/
def rowTest (k n P Q : ℕ) (miss : List ℕ) : Bool :=
  once (tops k n) fun G ↦
    Nat.beq (Nat.lor (Nat.land (P+G-Q) G) (excused k miss)) G

/-- Every lane is decided or listed. The bounds on both lane families are
premises: without them a borrow could cross into a neighbour. -/
theorem row_sound {k n : ℕ} {p q : ℕ → ℕ} {miss : List ℕ}
    (hp : ∀ j < n, p j < 2^k) (hq : ∀ j < n, q j ≤ 2^k)
    (ok : rowTest k n (pack (k+1) p n) (pack (k+1) q n) miss = true)
    {j : ℕ} (hj : j < n) : q j ≤ p j ∨ j ∈ miss := by
  have full {x : ℕ} (hx : x ≤ 2^k) : 2^k + x ≤ 2^(k+1) := by rw [pow_succ]; omega
  let h : ℕ → ℕ := fun j ↦ p j + 2^k - q j
  have hl : ∀ j < n, h j < 2^(k+1) := fun j hj ↦ by
    have := full (hp j hj).le
    have := hp j hj
    have : 2^(k+1) = 2^k + 2^k := by rw [pow_succ]; omega
    dsimp only [h]
    omega
  have diff : pack (k+1) p n + tops k n - pack (k+1) q n = pack (k+1) h n := by
    rw [tops, pack_add]
    have e : pack (k+1) (fun j ↦ p j + 2^k) n = pack (k+1) h n + pack (k+1) q n := by
      rw [pack_add]
      exact pack_congr fun j hj ↦ by
        have := hq j hj
        dsimp only [h]
        omega
    rw [e, Nat.add_sub_cancel]
  rw [rowTest, once_eq] at ok
  have eq := Nat.eq_of_beq_eq_true ok
  rw [diff] at eq
  have bit := congrArg (fun z ↦ z.testBit ((k+1)*j+k)) eq
  have guard : (tops k n).testBit ((k+1)*j+k) = true := by
    rw [tops, pack_bit (fun _ _ ↦ Nat.pow_lt_pow_right Nat.one_lt_two k.lt_succ_self)
      k.lt_succ_self hj]
    exact Nat.testBit_two_pow_self
  change ((pack (k+1) h n &&& tops k n) ||| excused k miss).testBit _ =
    (tops k n).testBit _ at bit
  rw [guard, Nat.testBit_or, Nat.testBit_and, guard, Bool.and_true, Bool.or_eq_true] at bit
  rcases bit with a|a
  · left
    rw [pack_bit hl k.lt_succ_self hj, top_bit (hl j hj), decide_eq_true_eq] at a
    have := hq j hj
    dsimp only [h] at a
    omega
  · exact Or.inr (excused_bit a)

/-- Clamp the cost at `2^k`. Against a supply below `2^k`, this preserves the comparison. -/
def cap (k x : ℕ) := 2^k - (2^k - x)

theorem cap_le (k x : ℕ) : cap k x ≤ 2^k := Nat.sub_le _ _

theorem cap_pass {k x p : ℕ} (hp : p < 2^k) (h : cap k x ≤ p) : x ≤ p := by
  unfold cap at h
  omega
end Domino.Tier
