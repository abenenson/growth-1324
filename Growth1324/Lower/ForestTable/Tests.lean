module

public import Growth1324.Lower.ForestTable.Codes

@[expose] public section

/-!
# The other tests

The tests of the forests, of the marked vertices, of the words for the forms and rows, and of the grid. `Forests`,
`Marks`, `Offers`, `Rules` and `Grid` prove what they imply. As in `Codes`, the definitions are made for the kernel,
and this module needs no more than they do.
-/

namespace Growth1324.Lower.ForestTable
open ProductRows ProductRows.Table

/-! ## Forests -/

/-- The number of vertices of the forest with the number i. -/
def mass (i : ℕ) : ℕ :=
  if i < 1 then 0 else if i < 2 then 1 else if i < 4 then 2 else if i < 9 then 3
  else if i < 23 then 4 else if i < 65 then 5 else if i < 197 then 6 else 7

/-- The number of forests with fewer than n vertices. -/
def fewer (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n = 1 then 1 else if n = 2 then 2 else if n = 3 then 4
  else if n = 4 then 9 else if n = 5 then 23 else if n = 6 then 65
  else if n = 7 then 197 else 626

namespace Store
variable (s : Store)

/-- All claims for the pairs with the first forest a. -/
noncomputable def pairsTest (a : ℕ) : Bool := below (field 10 s.bounds a) (s.pairTest a)

def splitTest (i : ℕ) : Bool :=
  decide (s.hd i < 197 ∧ s.tl i < i ∧ mass (s.hd i) + 1 + mass (s.tl i) = mass i ∧ s.pair (s.hd i) (s.tl i) = i)

def consTest (d : ℕ) : Bool :=
  (List.range (fewer (7 - mass d))).all fun t =>
    decide (0 < s.pair d t ∧ s.pair d t < 626 ∧ s.hd (s.pair d t) = d ∧ s.tl (s.pair d t) = t)

/-- The number of trees, the forests of single vertices, and the bound for a second forest. -/
noncomputable def shapeTest (i : ℕ) : Bool :=
  and (Nat.beq (s.len i) (s.roots 7 i).length)
  (and (Nat.rec true (fun _ _ => and (every (Nat.beq 0) (s.roots 7 i)) (Nat.beq (field 3 s.flats i) (s.len i)))
      (field 3 s.flats i))
    (Nat.beq (field 10 s.bounds i) (fewer (8 - mass i))))

end Store

/-! ## Marked vertices -/

/-- The numbers of `Post`, for each vertex, from the lists of the first tree and of the others. -/
def before (l r : List ℕ) : List ℕ := l ++ 0 :: r.map (Nat.add (Nat.succ l.length))
/-- The numbers of `parentRank`, in the same way. -/
def above' (l r : List ℕ) : List ℕ :=
  0 :: (l.map Nat.succ ++ r.map fun p => if p = 0 then 0 else Nat.succ l.length + p)

/-- The positions of the marked vertices among n vertices. -/
def bits (n m : ℕ) : List Bool := (List.range n).map m.testBit

/-- The number of marks, for masks of seven bits. -/
def counts : ℕ := (List.range 128).foldl (fun x m => x + (bits 7 m).count true <<< (3 * m)) 0

/-- The marks m fit: the list ps has the parents of the vertices, e is the number of roots that need a mark, w has the
marks that are left, and qs the numbers `Post` for them. -/
noncomputable def fit (table m : ℕ) (ps : List ℕ) : ℕ → ℕ → List ℕ → Bool :=
  List.rec (fun _ w qs => and (Nat.beq w 0) (List.rec true (fun _ _ _ => false) qs))
    (fun p _ go e w qs => Nat.rec
      (and (Nat.beq p 0) (and (Nat.beq e 0) (go e (Nat.shiftRight w 1) qs)))
      (fun _ _ => List.rec false (fun q qs _ =>
        and (Nat.ble (field 3 table (Nat.land m (Nat.sub (Nat.pow 2 p) 1))) q)
          (go (Nat.rec (Nat.sub e 1) (fun _ _ => e) p) (Nat.shiftRight w 1) qs)) qs)
      (Nat.land w 1)) ps

/-- The list is strictly increasing, and its entries are larger than x. -/
noncomputable def ascending (l : List ℕ) : ℕ → Bool :=
  List.rec (fun _ => true) (fun y _ go x => and (Nat.ble (Nat.succ x) y) (go y)) l

namespace Store
variable (s : Store)

noncomputable def parents (n : ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ => []) (fun _ go i => Nat.rec [] (fun _ _ => above' (go (s.hd i)) (go (s.tl i))) i) n
noncomputable def posts (n : ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ => []) (fun _ go i => Nat.rec [] (fun _ _ => before (go (s.hd i)) (go (s.tl i))) i) n

/-- The entries of one page are in ascending order, and each of them is a choice of marked vertices. -/
noncomputable def markTest (table f e : ℕ) : Bool :=
  and (Nat.ble (Nat.land (s.marks.get (Nat.add (Nat.mul 8 f) e)) 1023) 1022)
    (List.rec true (fun x l _ => and (ascending l x) (every (fun w =>
        and (Nat.ble (Nat.succ (Nat.land w 1023)) 626)
          (fit table (Nat.shiftRight w 10) (s.parents 7 f) e (Nat.shiftRight w 10) (s.posts 7 (Nat.land w 1023))))
      (x :: l))) (s.entries f e))

end Store

/-! ## The words of the forms and rows -/

/-- The test for every leaf. -/
noncomputable def Trie.all (f : ℕ → Bool) (t : Trie) : Bool := Trie.rec f (fun _ _ a b => and a b) t

/-- One number for the exponent and the addresses of a product. -/
noncomputable def label (exps x : ℕ) : ℕ :=
  Nat.add (field 4 exps (kind x)) (Nat.shiftLeft (Nat.land (Nat.shiftRight x 8) 268435455) 4)

noncomputable def tidy (x : ℕ) : Bool :=
  or (Nat.beq (right x) 0) (and (Nat.ble 1 (left x)) (Nat.ble (left x) (right x)))

/-- The products of a row are different monomials. -/
noncomputable def rowTidy (exps w : ℕ) : Bool :=
  and (every tidy (products w))
    (and (every (fun x => Bool.not (Nat.beq (label exps x) (label exps (head w)))) (tail w))
      (List.rec true (fun x l _ => ascending (l.map (label exps)) (label exps x)) (tail w)))

/-- The monomials of a form are in the order of their keys. -/
noncomputable def formTidy (w : ℕ) : Bool :=
  List.rec true (fun q l _ => ascending (l.map fun q => Nat.shiftRight q 10) (Nat.shiftRight q 10))
    (digits (Nat.land w 63) (Nat.shiftRight w 6))

/-! ## The rules of the grid -/

/-- The numbers in a word: the two flags, the forests A and D, the uncut forest, the cut, and R. -/
def flagX (w : ℕ) : ℕ := Nat.land (Nat.shiftRight w 36) 1
def flagY (w : ℕ) : ℕ := Nat.land (Nat.shiftRight w 35) 1
def ruleA (w : ℕ) : ℕ := Nat.land (Nat.shiftRight w 27) 255
def ruleD (w : ℕ) : ℕ := Nat.land (Nat.shiftRight w 19) 255
def ruleCut (w : ℕ) : ℕ := Nat.land (Nat.shiftRight w 16) 7
def ruleP (w : ℕ) : ℕ := Nat.land (Nat.shiftRight w 8) 255
def ruleR (w : ℕ) : ℕ := Nat.land w 255

namespace Store
variable (s : Store)

/-- The forest p below the last vertex of the forest a. -/
noncomputable def graftLast (n : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ p => p) (fun _ go a p => Nat.rec p (fun _ _ => Nat.rec (s.pair (go (s.hd a) p) 0)
    (fun _ _ => s.pair (s.hd a) (go (s.tl a) p)) (s.tl a)) a) n

/-- The forest p before the first vertex without children of the forest r. -/
noncomputable def graftFirst (n : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ p => p) (fun _ go r p => Nat.rec p (fun _ _ => s.pair (go (s.hd r) p) (s.tl r)) r) n

noncomputable def upTo (a i : ℕ) : ℕ := s.join ((s.roots 7 a).take i)

/-- The rule w gives the forest a with the cut e, and the forest d. -/
noncomputable def ruleTest (a d e w : ℕ) : Bool :=
  and (Nat.ble (Nat.succ (ruleA w)) 197) (and (Nat.ble (Nat.succ (ruleD w)) 197)
  (and (Nat.ble (ruleCut w) (s.len (ruleP w)))
  (and (or (Nat.beq (flagX w) 1) (or (Nat.beq (flagY w) 1)
    (and (Nat.ble 1 (Nat.add (ruleA w) (ruleD w))) (Nat.ble 1 (Nat.add (ruleP w) (ruleR w))))))
  (and (Nat.rec
      (and (Nat.ble (Nat.succ (ruleP w)) (field 10 s.bounds (ruleA w)))
        (and (Nat.beq (s.graftLast 7 (ruleA w) (s.upTo (ruleP w) (ruleCut w))) (s.upTo a e))
          (Nat.beq (s.active (ruleP w) (ruleCut w)) (s.active a e))))
      (fun _ _ => and (Nat.ble (Nat.succ (ruleP w)) (field 10 s.bounds (s.pair (ruleA w) 0)))
        (and (Nat.beq e 0) (Nat.beq (s.pair (s.graftLast 7 (ruleA w) (s.upTo (ruleP w) (ruleCut w)))
          (s.active (ruleP w) (ruleCut w))) a))) (flagX w))
    (Nat.rec
      (and (Nat.ble (Nat.succ (ruleR w)) (field 10 s.bounds (ruleD w)))
        (Nat.beq (s.graftFirst 7 (ruleR w) (ruleD w)) d))
      (fun _ _ => and (Nat.ble (Nat.succ (ruleR w)) (field 10 s.bounds (s.pair (ruleD w) 0)))
        (Nat.beq (s.pair (ruleD w) (ruleR w)) d)) (flagY w))))))

end Store

/-! ## The values of the grid -/

/-- n numbers of 37 bits. -/
noncomputable def wide (n : ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ => []) (fun _ go x => Nat.land x 137438953471 :: go (Nat.shiftRight x 37)) n

/-- The values of the pairs, by the first and then the second forest; the values of the cuts, by 8 times the first
forest plus the cut and then the second forest; the rules, by 8 (256 a + d) plus the cut. -/
structure Costs where
  pairs : Trie
  cuts : Trie
  rules : Trie

namespace Costs
variable (c : Costs) (s : Store)

noncomputable def z (a d : ℕ) : ℕ := field 48 (c.pairs.get a) d
noncomputable def v (a e d : ℕ) : ℕ := field 48 (c.cuts.get (Nat.add (Nat.mul 8 a) e)) d

noncomputable def page (a d e : ℕ) : ℕ := c.rules.get (Nat.add (Nat.mul 8 (Nat.add (Nat.mul 256 a) d)) e)
noncomputable def words (a d e : ℕ) : List ℕ := wide (Nat.land (c.page a d e) 1023) (Nat.shiftRight (c.page a d e) 10)

/-- The sum of the products for the rules of one cut. -/
noncomputable def amount (a d e : ℕ) : ℕ :=
  Table.add (fun w => Nat.mul (c.z (ruleA w) (ruleD w)) (c.v (ruleP w) (ruleCut w) (ruleR w))) (c.words a d e)

/-- The value v is at most the quotient of r ^ 2 n and 1 - m r ^ 2 root, in the units of the table. -/
noncomputable def quotientTest (root m v n : ℕ) : Bool :=
  and (Nat.ble (Nat.succ (Nat.mul (Nat.mul m 8803089) root)) (Nat.mul 100000000 (Nat.pow 2 44)))
    (Nat.ble (Nat.mul v (Nat.mul 100000000 (Nat.pow 2 44)))
      (Nat.add (Nat.mul 8803089 n) (Nat.mul v (Nat.mul (Nat.mul m 8803089) root))))

noncomputable def cutTest (a d e : ℕ) : Bool :=
  and (List.rec true (fun x l _ => and (ascending l x) (every (s.ruleTest a d e) (x :: l))) (c.words a d e))
    (quotientTest (c.z 0 0) 1 (c.v a e d)
      (Nat.add (c.amount a d e) (pick (Nat.beq e (s.len a)) (Nat.mul (c.z 0 0) (c.z a d)) 0)))

noncomputable def pairTest (a d : ℕ) : Bool :=
  or (Nat.beq (Nat.add a d) 0) (and (below (Nat.succ (s.len a)) (c.cutTest s a d))
    (quotientTest (c.z 0 0) 2 (c.z a d) (sumBelow (Nat.succ (s.len a)) (c.amount a d))))

/-- The number of forests d that go with a. -/
def reachOf (a : ℕ) : ℕ := fewer (min 6 (8 - mass a) + 1)

/-- The constant k in units of 2 ^ (-36) is at most the entry for the children a and d. -/
noncomputable def quoteTest (k a d : ℕ) : Bool :=
  Nat.ble (Nat.mul (Nat.mul k 49463089) (Nat.pow 2 44)) (Nat.mul (Nat.mul 8803089 (c.z a d)) (Nat.pow 2 36))

/-- The constants for the letters d and a with d fixed: n is the address before the first constant, and m is the
number of the constants. -/
noncomputable def letterTest (values n m d : ℕ) : Bool :=
  below 197 fun a => Nat.rec true (fun _ _ => and (Nat.ble (s.letter d a) m)
    (and (Nat.ble (Nat.succ a) (reachOf d)) (c.quoteTest (field 44 values (Nat.add n (s.letter d a))) a d))) (s.letter d a)

/-- All entries with the first forest a. -/
noncomputable def pairsTest (a : ℕ) : Bool := below (reachOf a) (c.pairTest s a)

end Costs
end Growth1324.Lower.ForestTable
