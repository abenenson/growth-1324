module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore

/-! # Damaged words

Ways to damage one stored number, for the refusals of `Tests.Lower.Sites.DamagedNumbers` and
`Tests.Lower.Sites.ZeroMargin`. `s` is 0, 64 or 128 for the first, second or third number of a lane. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)
open Domino.Motif.Bind.Rule.Real

/-- Lane `i` of word `p` with `n` more at bit `s`. -/
def more (f : ℕ → ℕ) (p i s n : ℕ) : ℕ → ℕ := fun q ↦ bif Nat.beq q p then Nat.add (f q) (Nat.mul n (Nat.pow 2 (192*i+s))) else f q
/-- Lane `i` of word `p` with `n` less at bit `s`. -/
def less (f : ℕ → ℕ) (p i s n : ℕ) : ℕ → ℕ := fun q ↦ bif Nat.beq q p then Nat.sub (f q) (Nat.mul n (Nat.pow 2 (192*i+s))) else f q
/-- Both modes exchanged. -/
def swapped (f : ℕ → ℕ) : ℕ → ℕ := fun q ↦ Nat.add (Nat.add (field (f q) 64 64) (Nat.shiftLeft (field (f q) 0 64) 64))
  (Nat.shiftLeft (field (f q) 128 64) 128)
/-- Every site reads the numbers of the next one. -/
def turned (f : ℕ → ℕ) : ℕ → ℕ := fun q ↦ Nat.add (Nat.shiftRight (f q) 192)
  (Nat.shiftLeft (Nat.mod (f q) (Nat.pow 2 192)) (192*79))
/-- A bank in which the word `k` is not there. -/
def lose (k : ℕ) : Bank → Bank
  | .leaf j w => .leaf (bif Nat.beq j k then Nat.succ j else j) w
  | .fork p l r => .fork p (lose k l) (lose k r)
/-- A bank with another word at `k`. -/
def put (k v : ℕ) : Bank → Bank
  | .leaf j w => .leaf j (bif Nat.beq j k then v else w)
  | .fork p l r => .fork p (put k v l) (put k v r)

/-- In a nonempty state stack, add a unit at lane `i` of the first height. Leave an empty stack unchanged. -/
def off (i : ℕ) (x : NatState) : NatState :=
  (x.1,List.casesOn (motive := fun _ ↦ Pairs) x.2 [] fun e t ↦ (e.1,Nat.add e.2 (Nat.pow 2 (192*i)))::t)
/-- The states at the cuts with `g` applied at the cut `c`. -/
def change (e : ℕ → NatState) (c : ℕ) (g : NatState → NatState) : ℕ → NatState := fun q ↦ bif Nat.beq q c then g (e q) else e q

end Domino.Motif.Bind.Rule.Lanes.Data
