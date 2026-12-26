module

public import Growth1324.Lower.Finite.Pages.Shards.CommonDivisor
public import Growth1324.Lower.Finite.Pages.Grid.TwoInequalities
public import Growth1324.Lower.Finite.Pages.Grid.PositiveUnit

/-! # Ties from a stored row to its unrounded lanes

A stored row is untrusted. Three comparisons can tie an unlisted
lane to the unrounded numbers, and nothing is subtracted. A
listed lane is decided by the present test alone. `ties` is not
a price test: the bulk comparison and its width check are
separate.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Shard.Cut
open Domino.Matched

/-- One comparison with nothing rounded. -/
structure Raw where
  credit : Nat
  debit : Nat
  /-- Partner budget. -/
  budget : Nat
  score : Int

/-- The same lane as the bulk reader sees it, read back from the stored words. -/
structure Cell where
  credit : Nat
  debit : Nat
  budget : Nat
  /-- Offset by 32 units. -/
  score : Nat

/-- The body of `Shard.seat` and of `Tier.Cost.seat`, which need Mathlib imports. -/
def seat (z : Int) : Nat := Int.toNat (Int.add z (Int.ofNat 320000000000000000))

def tied (x : Cell) (u : Raw) : Bool :=
  Nat.ble (u.debit + cut*x.credit) (u.credit + cut*x.debit) &&
    (Nat.ble u.budget x.budget && Nat.ble (seat u.score) x.score)

/-- The present test on one lane. It reads no stored number. -/
def alone (r : Nat) (u : Raw) : Bool := oldTest (r*u.budget) u.debit u.credit u.score

/-- Denominator, rate, and one decision for each lane. -/
def ties (den r n rate : Nat) (x : Nat → Cell) (miss : List Nat) (u : Nat → Raw) : Bool :=
  Nat.ble 1 den && (Nat.ble (r*D) (cut*rate) &&
    every n fun j ↦ (!miss.contains j && tied (x j) (u j)) || alone r (u j))

theorem tied_iff {x : Cell} {u : Raw} : tied x u = true ↔
    u.debit + cut*x.credit ≤ u.credit + cut*x.debit ∧ u.budget ≤ x.budget ∧
      seat u.score ≤ x.score := by
  simp only [tied, Bool.and_eq_true, Nat.ble_eq]

theorem ties_elim {den r n rate : Nat} {x : Nat → Cell} {miss : List Nat} {u : Nat → Raw}
    (ok : ties den r n rate x miss u = true) :
    0 < den ∧ r*D ≤ cut*rate ∧ ∀ j, j < n →
      (miss.contains j = false ∧ tied (x j) (u j) = true) ∨ alone r (u j) = true := by
  simp only [ties, every, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq] at ok
  exact ok

/-- `den = 0` is refused whatever the row stores. -/
theorem zero_refused (r n rate : Nat) (x : Nat → Cell) (miss : List Nat) (u : Nat → Raw) :
    ties 0 r n rate x miss u = false := rfl

/-! ## What the ties carry back -/

attribute [local irreducible] Domino.Matched.D Domino.Matched.expUp cut

theorem chain {x y q gs gq s : Nat} (a : x ≤ y) (p : y + gq ≤ gs) (v : q + gs ≤ s + gq) :
    x + q ≤ s := by omega

/-- `k` is the scale of the stored test: `D` for `expUp` and `2^8` for a lane word. -/
theorem carry {g r t c w w' k q q' s s' : Nat} (rate : r*t ≤ g*c) (work : w ≤ w')
    (value : q + g*s' ≤ s + g*q') (paid : c*w' + k*q' ≤ k*s') : r*t*w + k*q ≤ k*s := by
  have a : r*t*w ≤ g*(c*w') := by
    rw [← Nat.mul_assoc g c w']
    exact Nat.mul_le_mul rate work
  have p : g*(c*w') + g*(k*q') ≤ g*(k*s') := by
    rw [← Nat.mul_add g (c*w') (k*q')]
    exact Nat.mul_le_mul_left g paid
  have v : k*q + g*(k*s') ≤ k*s + g*(k*q') := by
    have m := Nat.mul_le_mul_left k value
    rw [Nat.mul_add k q, Nat.mul_add k s, Nat.mul_left_comm k g s',
      Nat.mul_left_comm k g q'] at m
    exact m
  exact chain a p v

/-- The payment inequality on the divided numbers, without the score range test. -/
def divided (rate : Nat) (x : Cell) (z : Int) : Bool :=
  Nat.ble (rate*(x.budget*expUp z) + D*x.debit) (D*x.credit)

theorem lane_move (t r b e : Nat) : t*(r*b*e) = r*t*(b*e) := by ac_rfl

/-- With the rate bound and score in range, a tied lane passing `divided` passes `alone`. This
fixes the number of factors of `D` without any real number. -/
theorem divided_alone {r rate : Nat} {x : Cell} {u : Raw} (h : r*D ≤ cut*rate)
    (t : tied x u = true) (range : u.score.natAbs ≤ 32*D)
    (ok : divided rate x u.score = true) : alone r u = true := by
  obtain ⟨v, b, _⟩ := tied_iff.mp t
  have p := carry h (Nat.mul_le_mul_right (expUp u.score) b) v (Nat.le_of_ble_eq_true ok)
  unfold alone
  refine old_iff.mpr ⟨range, Nat.le_of_mul_le_mul_left ?_ unit_pos⟩
  rw [Nat.mul_add, lane_move D r u.budget (expUp u.score)]
  exact p

/-! ## An honest cell passes -/

/-- The credit is rounded down. `q` is the exact quotient of the debit. -/
def Raw.cell (u : Raw) (q : Nat) : Cell := ⟨u.credit/cut, q, u.budget, seat u.score⟩

theorem honest_tied {u : Raw} {q : Nat} (h : u.debit = cut*q) :
    tied (u.cell q) u = true := by
  refine tied_iff.mpr ⟨?_, Nat.le_refl _, Nat.le_refl _⟩
  rw [h, Nat.add_comm (cut*q)]
  exact Nat.add_le_add_right (Nat.mul_div_le u.credit cut) (cut*q)

/-! ## The numbers of a shard page -/

def ofPage (d : Nat) (c : Column) (p : Page) (i : Nat) : Raw :=
  ⟨p.credit d c i, p.debit i, field p.budget 64 i, p.score c i⟩

def pageTies (d : Nat) (c : Column) (p : Page) (rate : Nat) (x : Nat → Cell)
    (miss : List Nat) : Bool :=
  ties d (rowRate c.budget d) p.n rate x miss (ofPage d c p)

/-- A lane decided alone passes `oldTest` on the numbers of the page itself. -/
theorem page_alone {d : Nat} {c : Column} {p : Page} {i : Nat}
    (ok : alone (rowRate c.budget d) (ofPage d c p i) = true) :
    oldTest (p.rate d c i) (p.debit i) (p.credit d c i) (p.score c i) = true := by
  rw [page_rate]
  exact ok

/-- The debit of a page has the exact quotient that an honest cell needs. -/
theorem page_honest (d : Nat) (c : Column) (p : Page) (i : Nat) :
    tied ((ofPage d c p i).cell (storedDebit (field p.minus 192 i))) (ofPage d c p i) = true :=
  honest_tied (page_debit p i)

end Domino.Shard.Cut
