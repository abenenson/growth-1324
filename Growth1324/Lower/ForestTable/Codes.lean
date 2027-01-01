module

public import Growth1324.Lower.ProductRows.Check

@[expose] public section

/-!
# The tests of the claims, on numbers

A forest with at most seven vertices has a number below 626, and the empty forest has the number 0. `Store` has the
tables of the forests and of the claims. A claimed form is named by a number, and `Store.forms` gives its monomials.

A monomial is one number: ten bits for the multiplicity, fourteen bits for the address, or zero for no address, and
then the exponent of h plus 16. Without its first ten bits it is a key. An offer is given by the function that counts
the monomials with a given key.

`Closing` defines `Store.Tested`. In `Closed`, `Store.closed` derives `Claims.Closed` from the tests and the two
inverse bounds for every `v` satisfying `Inside` and every solution of the corresponding rows.
The definitions use the operations of `Nat` by name and recursors, because the kernel computes with them.
-/

namespace Growth1324.Lower.ForestTable
open ProductRows

/-- A table of numbers as a binary tree. The binary digits of the index choose the branch, the last one first. -/
inductive Trie where
  | leaf (n : ℕ)
  | node (x y : Trie)

namespace Trie

noncomputable def get (t : Trie) : ℕ → ℕ :=
  Trie.rec (fun n _ => n) (fun _ _ x y i =>
    Nat.rec (x (Nat.shiftRight i 1)) (fun _ _ => y (Nat.shiftRight i 1)) (Nat.land i 1)) t

end Trie

/-- x if the test holds, otherwise y. -/
noncomputable def pick (b : Bool) (x y : ℕ) : ℕ := Bool.rec y x b

/-- The test f for all numbers below n. -/
noncomputable def below (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun i r => and (f i) r) n

/-- The sum of f over the numbers below n. -/
noncomputable def sumBelow (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i r => Nat.add (f i) r) n

/-- A number of fields of w bits that has every nonzero field of x. -/
def span (w x : ℕ) : ℕ := Nat.succ (Nat.div (Nat.log2 x) w)

/-- The page x has at most n fields of w bits, and the test f holds up to its last nonzero field. -/
noncomputable def pageTest (w n x : ℕ) (f : ℕ → Bool) : Bool :=
  and (Nat.ble (span w x) n) (and (Nat.beq (Nat.shiftRight x (Nat.mul w (span w x))) 0) (below (span w x) f))

/-- n digits of 32 bits. -/
noncomputable def digits (n : ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ => []) (fun _ go x => Nat.land x 4294967295 :: go (Nat.shiftRight x 32)) n

/-- One step of the exponent, in a key. -/
def unit : ℕ := 16384

/-- The tables. The first group is about forests: the children of the first tree, the other trees, the number of a
forest from these two, the number of trees, and the number of trees if all of them are single vertices. -/
structure Store where
  heads : ℕ
  tails : ℕ
  starts : ℕ
  cells : ℕ
  lengths : ℕ
  flats : ℕ
  /-- the place of a pair of forests with at most seven vertices together -/
  bounds : ℕ
  slots : ℕ
  /-- the choices of marked vertices, for a forest and a number of its first trees -/
  marks : Trie
  forms : Trie
  rests : Trie
  rests' : Trie
  peels : Trie
  restarts : ℕ
  firsts : ℕ
  fulls : ℕ
  aligned : Trie
  letters : Trie
  /-- the coordinates, by the number of the forest -/
  list : ℕ
  coordinates : ℕ
  /-- the address of the first row, and the first address after the rows -/
  first : ℕ
  stop : ℕ
  rows : Trie
  /-- multiplicity and exponent of a kind of product -/
  mults : ℕ
  exps : ℕ
  /-- the addresses for the two inverses -/
  inverse : ℕ
  inverse' : ℕ
  /-- an address before the ones that `fulls` names -/
  origin : ℕ
  /-- address and exponent of each output, as in a key -/
  outs : ℕ

namespace Store
variable (s : Store)

/-! ## Forests -/

def hd (i : ℕ) : ℕ := field 10 s.heads i
def tl (i : ℕ) : ℕ := field 10 s.tails i
def pair (d t : ℕ) : ℕ := field 10 s.cells (Nat.add (field 10 s.starts d) t)
def len (i : ℕ) : ℕ := field 3 s.lengths i

/-- The numbers of the trees of a forest, each by its children. -/
noncomputable def roots (n : ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ => []) (fun _ go i => Nat.rec [] (fun _ _ => s.hd i :: go (s.tl i)) i) n
noncomputable def join (l : List ℕ) : ℕ := List.rec 0 (fun d _ t => s.pair d t) l

/-- The first i trees of A ++ H, and what is left of A and of H. -/
noncomputable def front (a h i : ℕ) : ℕ := s.join ((s.roots 7 a ++ s.roots 7 h).take i)
noncomputable def active (a i : ℕ) : ℕ := s.join ((s.roots 7 a).drop i)
noncomputable def waiting (a h i : ℕ) : ℕ := s.join ((s.roots 7 h).drop (Nat.sub i (s.len a)))
/-- The children of the first tree of A, then its other trees. -/
noncomputable def promoted (a : ℕ) : ℕ := s.join (s.roots 7 (s.hd a) ++ s.roots 7 (s.tl a))

/-- The first `min i (max 1 (s.len a))` roots must be marked. -/
noncomputable def quota (a i : ℕ) : ℕ :=
  pick (Nat.ble (pick (Nat.beq (s.len a) 0) 1 (s.len a)) i) (pick (Nat.beq (s.len a) 0) 1 (s.len a)) i

def slot (a h : ℕ) : ℕ := bif Nat.ble (Nat.succ h) (field 10 s.bounds a) then Nat.add (field 12 s.slots a) h else 2055

/-! ## Marked vertices. An entry has ten bits for the forest that the marks give and seven bits for the marks. -/

noncomputable def entries (f e : ℕ) : List ℕ :=
  digits (Nat.land (s.marks.get (Nat.add (Nat.mul 8 f) e)) 1023) (Nat.shiftRight (s.marks.get (Nat.add (Nat.mul 8 f) e)) 10)
noncomputable def markPage (f e : ℕ) : ℕ :=
  Table.add (fun w => Nat.shiftLeft 1 (Nat.mul 10 (Nat.land w 1023))) (s.entries f e)
noncomputable def marked (f e d : ℕ) : ℕ := field 10 (s.markPage f e) d

/-! ## Claimed forms, by number -/

noncomputable def rest (p : Bool) (a h t : ℕ) : ℕ :=
  field 15 (Trie.get (Bool.rec s.rests s.rests' p) (s.slot a h)) t
noncomputable def peel (a h t : ℕ) : ℕ := field 15 (s.peels.get (s.slot a h)) t
noncomputable def restart (a h : ℕ) : ℕ := field 15 s.restarts (s.slot a h)

noncomputable def first' (i : ℕ) : ℕ := field 15 s.firsts i
noncomputable def full (i : ℕ) : ℕ := field 15 s.fulls i

/-- The constant for an output letter and an input letter, by its number plus 1. -/
noncomputable def letter (d a : ℕ) : ℕ :=
  pick (and (Nat.ble (Nat.succ d) 197) (Nat.ble (Nat.succ a) 197)) (field 10 (s.letters.get d) a) 0

/-- The address for two aligned shapes. -/
noncomputable def match' (j i : ℕ) : ℕ :=
  pick (and (Nat.ble (Nat.succ j) 626) (Nat.ble (Nat.succ i) 626)) (field 14 (s.aligned.get j) i) 0

noncomputable def monomials (c : ℕ) : List ℕ :=
  digits (Nat.land (s.forms.get c) 63) (Nat.shiftRight (s.forms.get c) 6)

/-- How often the form c has a monomial whose key is k, after x is added. -/
noncomputable def amount (x k c : ℕ) : ℕ :=
  Table.add (fun q => pick (Nat.beq (Nat.add (Nat.shiftRight q 10) x) k) (Nat.land q 1023) 0) (s.monomials c)

/-! ## Offers -/

noncomputable def baseOffer (p : Bool) (a h t x k : ℕ) : ℕ :=
  Nat.rec
    (Nat.rec (pick (Nat.beq h 0) (pick (Nat.beq (Nat.add (Nat.mul 16 unit) x) k) 1 0) 0)
      (fun _ _ => pick (Nat.beq h 0) 0 (s.amount x (Nat.add k unit) (s.rest false (s.hd h) (s.tl h) t))) t)
    (fun _ _ => Bool.rec 0 (s.amount x k (s.rest false (s.promoted a) h t)) p) a

noncomputable def backOffer (a h t x k : ℕ) : ℕ :=
  Nat.rec (s.amount x k (s.restart a h))
    (fun _ _ => pick (Nat.beq a 0) 0 (pick (Nat.beq (field 3 s.flats t) 0) 0
      (s.amount (Nat.add x (Nat.mul (field 3 s.flats t) unit)) k (s.restart a h)))) t

/-- Zero if both forests are empty. -/
noncomputable def unlessEmpty (a t x : ℕ) : ℕ := pick (Nat.beq (Nat.add a t) 0) 0 x

noncomputable def restOffer (p : Bool) (a h t k : ℕ) : ℕ :=
  Nat.add (s.baseOffer p a h t 0 k)
    (unlessEmpty a t (Nat.add (s.amount 0 k (s.peel a h t)) (s.backOffer a h t 0 k)))

noncomputable def moveOffer (a h d t x k : ℕ) : ℕ :=
  sumBelow (Nat.add (s.len a) (s.len h)) fun i =>
    Nat.rec 0 (fun n _ => Nat.mul (Nat.succ n) (s.amount x k (s.rest true (s.active a (Nat.succ i)) (s.waiting a h (Nat.succ i)) t)))
      (s.marked (s.front a h (Nat.succ i)) (s.quota a (Nat.succ i)) d)

noncomputable def peelOffer (a h t k : ℕ) : ℕ :=
  Nat.add
    (pick (Nat.beq (s.hd t) 0) (Nat.add (s.baseOffer true a h (s.tl t) (pick (Nat.beq a 0) 0 unit) k)
      (unlessEmpty a (s.tl t) (s.amount (pick (Nat.beq a 0) 0 unit) k (s.peel a h (s.tl t))))) 0)
    (s.moveOffer a h (s.hd t) (s.tl t) (pick (Nat.beq a 0) 0 unit) k)

noncomputable def startOffer (i k : ℕ) : ℕ :=
  Nat.add (s.amount (Nat.mul (s.len i) unit) (Nat.add k unit) (s.rest false (s.hd i) (s.tl i) 0))
    (s.amount (Nat.mul (s.len i) unit) k (s.restart 0 i))

/-! ## Reaching an offer

An offer is a function of a key and a second address, which is zero if there is none. -/

/-- The address and the rest of a key. -/
def spot (k : ℕ) : ℕ := Nat.land k 16383
def above (k : ℕ) : ℕ := Nat.sub k (spot k)

/-- An offer without a second address. -/
noncomputable def alone (g : ℕ → ℕ) (k r : ℕ) : ℕ := pick (Nat.beq r 0) (g k) 0

noncomputable def mult (x : ℕ) : ℕ := field 10 s.mults (Table.kind x)
noncomputable def exp (x : ℕ) : ℕ := field 4 s.exps (Table.kind x)

/-- The products of the row at the address v are in the offer, with the factor c and the exponent e. -/
noncomputable def rowReach (g : ℕ → ℕ → ℕ) (c v e : ℕ) : Bool :=
  and (Nat.ble s.first v) (and (Nat.ble (Nat.succ v) s.stop)
    (and (Nat.beq (Table.factor (s.rows.get (Nat.sub v s.first))) c)
      (Table.every (fun x => Nat.ble (s.mult x)
          (g (Nat.add (Table.left x) (Nat.mul (Nat.add e (s.exp x)) unit)) (Table.right x)))
        (Table.products (s.rows.get (Nat.sub v s.first))))))

/-- The monomials of the form c are in the offer. -/
noncomputable def direct (g : ℕ → ℕ → ℕ) (c : ℕ) : Bool :=
  Table.every (fun q => Nat.ble (Nat.land q 1023) (g (Nat.shiftRight q 10) 0)) (s.monomials c)

/-- The form c is one address of a row, and the row is in the offer. -/
noncomputable def named (g : ℕ → ℕ → ℕ) (f c : ℕ) : Bool :=
  List.rec false (fun q l _ => List.rec (and (Nat.beq (Nat.land q 1023) 1)
    (s.rowReach g f (Nat.land (Nat.shiftRight q 10) 16383) (Nat.shiftRight q 24))) (fun _ _ _ => false) l) (s.monomials c)

noncomputable def reach (g : ℕ → ℕ → ℕ) (f c : ℕ) : Bool :=
  or (and (Nat.beq f 0) (s.direct g c)) (s.named g f c)

noncomputable def fullOffer (i k r : ℕ) : ℕ :=
  pick (Nat.beq r s.inverse) (s.amount 0 k (s.first' i))
    (pick (Nat.beq (spot k) s.inverse) (s.amount 0 (Nat.add (above k) r) (s.first' i)) 0)

/-- The product of the addresses a and b. -/
noncomputable def pairOffer (a b k r : ℕ) : ℕ :=
  pick (or (and (Nat.beq k (Nat.add a (Nat.mul 16 unit))) (Nat.beq r b))
    (and (Nat.beq k (Nat.add b (Nat.mul 16 unit))) (Nat.beq r a))) 1 0

noncomputable def outOffer (j k r : ℕ) : ℕ :=
  pick (and (Nat.ble (Nat.succ s.origin) r)
      (and (Nat.ble 1 (spot k)) (Nat.beq (spot k) (s.match' j (Nat.sub r s.origin)))))
    (s.amount 0 (Nat.add (above k) r) (s.full (Nat.sub r s.origin))) 0

/-! ## The tests -/

noncomputable def restTest (p : Bool) (a h t : ℕ) : Bool :=
  Nat.rec true (fun _ _ => s.reach (alone (s.restOffer p a h t)) 0 (s.rest p a h t)) (s.rest p a h t)

noncomputable def peelTest (a h t : ℕ) : Bool :=
  Nat.rec true (fun _ _ => and (Nat.ble 1 t) (s.reach (alone (s.peelOffer a h t)) 0 (s.peel a h t))) (s.peel a h t)

/-- The input at the address l, times a monomial of the claim for the forest of that input. -/
noncomputable def inputOffer (a h l k : ℕ) : ℕ :=
  pick (and (Nat.ble 1 l) (Nat.ble l s.coordinates)) (s.amount 0 k (s.peel a h (field 10 s.list (Nat.sub l 1)))) 0

noncomputable def restartOffer (a h k r : ℕ) : ℕ :=
  s.inputOffer a h (spot k) (Nat.add (above k) r)

noncomputable def restartTest (a h : ℕ) : Bool :=
  Nat.rec true (fun _ _ => s.reach (s.restartOffer a h) (pick (Nat.beq a 0) 0 s.inverse') (s.restart a h)) (s.restart a h)

/-- The claims for one shape alone. -/
noncomputable def startTest (i : ℕ) : Bool :=
  and (Nat.rec true (fun _ _ => s.reach (alone (s.startOffer i)) 0 (s.first' i)) (s.first' i))
    (Nat.rec true (fun _ _ => s.reach (s.fullOffer i) 0 (s.full i)) (s.full i))

noncomputable def matchTest (j i : ℕ) : Bool :=
  Nat.rec true (fun _ _ => and (Nat.beq (s.len j) (s.len i)) (and (Nat.ble 1 (s.letter (s.hd j) (s.hd i)))
    (Bool.rec
      (and (Nat.ble 1 (s.match' (s.tl j) (s.tl i)))
        (s.rowReach (pairOffer (Nat.add s.coordinates (s.letter (s.hd j) (s.hd i))) (s.match' (s.tl j) (s.tl i)))
          0 (s.match' j i) 16))
      (Nat.beq (s.match' j i) (Nat.add s.coordinates (s.letter (s.hd j) (s.hd i))))
      (Nat.beq (Nat.add (s.tl j) (s.tl i)) 0)))) (s.match' j i)

noncomputable def matchPage (j : ℕ) : Bool := pageTest 14 626 (s.aligned.get j) (s.matchTest j)

/-- The coordinate with the number j: its shape is a nonempty forest, and its output is a row. -/
noncomputable def coordinateTest (j : ℕ) : Bool :=
  and (Nat.ble 1 (field 10 s.list j)) (and (Nat.ble (Nat.succ (field 10 s.list j)) 626)
    (s.rowReach (s.outOffer (field 10 s.list j)) 0 (spot (field 24 s.outs j)) (Nat.shiftRight (field 24 s.outs j) 14)))

/-- What belongs to no pair of forests is empty. -/
noncomputable def deadTest : Bool :=
  and (Nat.beq (s.forms.get 0) 0) (and (Nat.beq (s.rests.get 2055) 0) (and (Nat.beq (s.rests'.get 2055) 0)
    (and (Nat.beq (s.peels.get 2055) 0) (Nat.beq (field 15 s.restarts 2055) 0))))

/-- All claims for the pair with the place `slot a h`. -/
noncomputable def pairTest (a h : ℕ) : Bool :=
  and (pageTest 15 197 (s.rests.get (s.slot a h)) (s.restTest false a h))
    (and (pageTest 15 197 (s.rests'.get (s.slot a h)) (s.restTest true a h))
      (and (pageTest 15 626 (s.peels.get (s.slot a h)) (s.peelTest a h)) (s.restartTest a h)))

end Store
end Growth1324.Lower.ForestTable
