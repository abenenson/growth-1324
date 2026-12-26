module

public import Growth1324.Lower.Finite.Pages.Tiers.LiteralPanel

/-! # A small certified bank for the controls

The entries are powers of two dyadic numbers, so that every step of the chain is an equation.
Nothing here is trusted: `bank_ok` and `short_ok` are the two checks that a reader must pay.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Shard.Cut.Bank
open Domino.Tier

/-- Upper values of `2^24 * exp (1/256)` and `2^24 * exp (-1/256)`. -/
def rung : ℕ := 16842881
def drop : ℕ := 16711808

/-- The scale: 24 bits for each of 32 times 256 steps. -/
def size : ℕ := 196608

def ladder : Ladder where
  m := 6144
  up k := Nat.mul (Nat.pow rung (Nat.pow 2 k)) (Nat.pow 2 (Nat.sub 6144 (Nat.mul 24 (Nat.pow 2 k))))
  down k := Nat.mul (Nat.pow drop (Nat.pow 2 k))
    (Nat.pow 2 (Nat.sub 6144 (Nat.mul 24 (Nat.pow 2 k))))

def step (g k : ℕ) : ℕ :=
  Nat.mul (Nat.pow g (Nat.mul 256 k)) (Nat.pow 2 (Nat.sub size (Nat.mul 6144 k)))

def wide : Wide where
  n := size
  coarse a := bif Nat.ble 32 a then step rung (Nat.sub a 32) else step drop (Nat.sub 32 a)
  fine b := Nat.mul (Nat.pow rung b) (Nat.pow 2 (Nat.sub size (Nat.mul 24 b)))

/-- For positive `d`, one plus the floor of `(g / 2^24)^k * n / d`, even for an exact quotient. -/
def tight (g k n d : ℕ) : ℕ :=
  Nat.succ (Nat.div (Nat.mul (Nat.pow g k) n) (Nat.mul d (Nat.pow 2 (Nat.mul 24 k))))

/-- Upper values of `2^24 * exp 1` and `2^24 * exp (-1)`, above the 256th powers of the steps. -/
def unitUp : ℕ := 45605779
def unitDown : ℕ := 6172009

/-- The short words use small powers only, so that a control does not rebuild the wide bank. -/
def shortC : ℕ := pack 135 (fun a ↦ bif Nat.ble 32 a then tight unitUp (Nat.sub a 32) (Nat.pow 2 88) 1
  else tight unitDown (Nat.sub 32 a) (Nat.pow 2 88) 1) 65
def shortF : ℕ := pack 49 (fun b ↦ tight rung b (Nat.pow 2 54) 96) 256

theorem bank_ok : wide.check ladder = true := by decide +kernel

theorem short_ok : (Cost.shortBank shortC shortF).check wide = true := by decide +kernel

end Domino.Shard.Cut.Bank
