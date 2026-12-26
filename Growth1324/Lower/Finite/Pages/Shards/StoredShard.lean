module

public import Growth1324.Lower.Finite.Prices.Packing.PackedComparisons

/-! # Stored form of a price shard

A shard passing `Shard.check` has four columns. Each column lists the comparisons of
one representative with `n` partners, in pages of at most 64 lanes. A lane
stores the two channel values, the budget, both coordinates and the single
sum, and forms its comparison as `Domino.Matched.Offer.enough` does. No
Mathlib import is needed here.
-/
@[expose] public section
namespace Domino.Shard
open Domino.Matched
open Axes (S)

/-- One page of lanes. Coordinates are offset by `2^63`. -/
structure Page where
  n : Nat
  /-- Positive channel, stride 192. -/
  plus : Nat
  /-- Negative channel, stride 192. -/
  minus : Nat
  /-- Stride 64. -/
  budget : Nat
  /-- Stride 64. -/
  x : Nat
  /-- Stride 64. -/
  y : Nat
  /-- Stride 128. -/
  single : Nat

/-- The fixed representative and its partners. -/
structure Column where
  budget : Nat
  x : Int
  y : Int
  single : Nat
  pages : List Page

/-- `den` is the common rounded denominator of `Offer.enough`. -/
structure Shard where
  den : Nat
  cols : List Column

def signed (v : Nat) : Int := Int.subNatNat v 9223372036854775808

namespace Page
variable (d : Nat) (c : Column) (p : Page) (i : Nat)

/-- The number that multiplies the exponential. -/
def rate := field p.budget 64 i * c.budget * D * S * B * d
def debit := (B+penalty) * field p.minus 192 i * D^3
def credit := B * field p.plus 192 i * D^3 + field p.single 128 i * c.single * S * B * d
def score : Int := signed (field p.x 64 i) * c.x + signed (field p.y 64 i) * c.y

end Page

/-- Evaluate a signed number once and pass its literal on. -/
def forceInt {α : Type} (z : Int) (f : Int → α) : α :=
  Int.casesOn (motive := fun _ ↦ α) z (fun n ↦ force n fun m ↦ f (Int.ofNat m))
    (fun n ↦ force n fun m ↦ f (Int.negSucc m))

theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by
  cases n <;> rfl

theorem forceInt_eq {α : Type} (z : Int) (f : Int → α) : forceInt z f = f z := by
  cases z with
  | ofNat n => exact force_eq n fun m ↦ f (Int.ofNat m)
  | negSucc n => exact force_eq n fun m ↦ f (Int.negSucc m)

/-- Rate, debit, credit and score. -/
abbrev Test := Nat → Nat → Nat → Int → Bool

/-- The work before the price test. It is the same for every reader. -/
def Page.lane (d : Nat) (c : Column) (p : Page) (test : Test) (i : Nat) : Bool :=
  force (p.rate d c i) fun r ↦ force (p.debit i) fun q ↦ force (p.credit d c i) fun s ↦
    forceInt (p.score c i) fun z ↦ test r q s z

/-- Shape and every lane. A page cannot claim more lanes than it stores. -/
def Shard.check (s : Shard) (n : Nat) (test : Test) : Bool :=
  Nat.beq s.cols.length 4 && s.cols.all fun c ↦
    Nat.beq (c.pages.map Page.n).sum n && c.pages.all fun p ↦
      Nat.ble p.n 64 && every p.n (p.lane s.den c test)

/-- One lane: the score is within `32*D`, and the credit covers debit plus rate times `expUp`. -/
def oldTest : Test := fun r q s z ↦
  Nat.ble z.natAbs (32*D) && Nat.ble (r * expUp z + q) s

end Domino.Shard
