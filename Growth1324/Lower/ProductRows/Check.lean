module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Int.Notation

@[expose] public section

/-!
# The tests of a stored certificate

The addresses are those of `Sheet`: 0 is the number one, 1 to n are the coordinates, then come the
constants, the rows without a load and the rows with a load. All numbers stand in a few long natural
numbers. `field w x i` is the entry with the number i of a table x that has w bits for each entry.

A product is a word of 36 bits: eight bits for its kind, then fourteen bits for each of its two addresses.
The kind gives the multiplicity and the exponent. A row is one number: fourteen bits for the address of
the common factor, ten bits for the number of products after the first, then the products.

A row with the load p pays p to its factor. Of its products, every one after the first gets its share of
p, rounded down, and the first one gets the rest. A product pays its amount to both of its addresses. The
amounts are added by account. All constants and rows without a load share one account, and the number one
has the account 0. All payments together have to give the loads. One packed sum shows this for all accounts
at once, see `Packed`.

The definitions use the operations of `Nat` by name and recursors, because the kernel computes with them.
`Acceptance` proves that they imply `Sheet.Accepted`.
-/

namespace Growth1324.Lower.ProductRows

/-- The entry with the number i of a table with w bits for each entry. -/
def field (w x i : ℕ) : ℕ := Nat.land (Nat.shiftRight x (Nat.mul w i)) (Nat.sub (Nat.pow 2 w) 1)

/-- Three numbers of addresses and three tables: values in units of 2 ^ (-36) with 44 bits, coefficients in
the same unit with 48 bits, and the loads with 52 bits, by account. -/
structure Table where
  coordinates : ℕ
  constants : ℕ
  fixed : ℕ
  values : ℕ
  coefficients : ℕ
  loads : ℕ

namespace Table

/-- The kind of a product and its two addresses. -/
def kind (x : ℕ) : ℕ := Nat.land x 255
def left (x : ℕ) : ℕ := Nat.land (Nat.shiftRight x 8) 16383
def right (x : ℕ) : ℕ := Nat.land (Nat.shiftRight x 22) 16383

/-- The words of n products. -/
noncomputable def words (n : ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ => []) (fun _ go x => x :: go (Nat.shiftRight x 36)) n

/-- The address of the common factor of a row, its first product and the others. -/
def factor (r : ℕ) : ℕ := Nat.land r 16383
def head (r : ℕ) : ℕ := Nat.shiftRight r 24
noncomputable def tail (r : ℕ) : List ℕ :=
  words (Nat.land (Nat.shiftRight r 14) 1023) (Nat.shiftRight (head r) 36)
noncomputable def products (r : ℕ) : List ℕ := head r :: tail r

/-- The sum of f over a list. -/
noncomputable def add (f : ℕ → ℕ) (l : List ℕ) : ℕ := List.rec 0 (fun x _ s => Nat.add (f x) s) l

/-- The test f holds on a list. -/
noncomputable def every (f : ℕ → Bool) (l : List ℕ) : Bool := List.rec true (fun x _ s => and (f x) s) l

/-- The sum of f over a list of rows, from the address v on. -/
noncomputable def addRows (f : ℕ → ℕ → ℕ) (l : List ℕ) : ℕ → ℕ :=
  List.rec (fun _ => 0) (fun r _ go v => Nat.add (f v r) (go (Nat.succ v))) l

variable (d : Table)

/-- The last address without a load. The rows with a load follow. -/
def last : ℕ := Nat.add d.coordinates (Nat.add d.constants d.fixed)

def value (a : ℕ) : ℕ := field 44 d.values a
noncomputable def account (a : ℕ) : ℕ :=
  Bool.rec (Nat.add (Nat.succ d.coordinates) (Nat.sub a d.last)) a (Nat.ble a d.coordinates)
noncomputable def load (a : ℕ) : ℕ := field 52 d.loads (d.account a)

def coefficient (x : ℕ) : ℕ := field 48 d.coefficients (kind x)
def weight (x : ℕ) : ℕ := Nat.mul (d.coefficient x) (Nat.mul (d.value (left x)) (d.value (right x)))

/-- The sum of the weights of a row. -/
noncomputable def total (r : ℕ) : ℕ := Nat.add (d.weight (head r)) (add d.weight (tail r))

/-- The value at v is positive and at most the value of its row r, and r uses only earlier addresses. -/
noncomputable def valueTest (v r : ℕ) : Bool :=
  and (Nat.ble 1 (d.value v)) (and (Nat.ble 1 (d.weight (head r))) (and (Nat.ble (Nat.succ (factor r)) v)
    (and (every (fun x => and (Nat.ble (Nat.succ (left x)) v) (Nat.ble (Nat.succ (right x)) v)) (products r))
      (Nat.ble (Nat.shiftLeft (d.value v) 108) (Nat.mul (d.value (factor r)) (d.total r))))))

/-- The address a is no coordinate. -/
def fixedAt (a : ℕ) : Bool := or (Nat.beq a 0) (Nat.ble (Nat.succ d.coordinates) a)
noncomputable def fixedTest (r : ℕ) : Bool :=
  and (d.fixedAt (factor r)) (every (fun x => and (d.fixedAt (left x)) (d.fixedAt (right x))) (products r))

/-- k in the account of the address a. -/
noncomputable def post (a k : ℕ) : ℕ := Nat.shiftLeft k (Nat.mul 52 (d.account a))
noncomputable def postBoth (x k : ℕ) : ℕ := Nat.add (d.post (left x) k) (d.post (right x) k)

/-- The rounded-down share of the product x in the load p of the row r. -/
noncomputable def part (p r x : ℕ) : ℕ := Nat.div (Nat.mul p (d.weight x)) (d.total r)

/-- What the first of the products gets. -/
noncomputable def rest (p r : ℕ) : ℕ := Nat.sub p (add (d.part p r) (tail r))

/-- The payments of a row with the load p, as one packed sum. -/
noncomputable def payments (p r : ℕ) : ℕ := Nat.add (d.post (factor r) p)
  (Nat.add (d.postBoth (head r) (d.rest p r)) (add (fun x => d.postBoth x (d.part p r x)) (tail r)))

/-- The allowance for the first product. -/
noncomputable def allowance (p r : ℕ) : ℕ :=
  Nat.sub (Nat.succ (Nat.div (Nat.mul (d.rest p r) (d.total r)) (d.weight (head r)))) p

/-- All values of a list of rows, from the address v on. -/
noncomputable def valuesTest (l : List ℕ) : ℕ → Bool :=
  List.rec (fun _ => true) (fun r _ go v => and (d.valueTest v r) (go (Nat.succ v))) l

end Table

/-- A part of the rows with a load, the packed sum of its payments and the sum of its allowances. -/
structure Part where
  rows : List ℕ
  paid : ℕ
  allowed : ℕ

open Table in
/-- The test of a part that begins at the address v. -/
noncomputable def Table.partTest (d : Table) (v : ℕ) (q : Part) : Bool :=
  and (d.valuesTest q.rows v) (and (Nat.beq (addRows (fun a r => d.payments (d.load a) r) q.rows v) q.paid)
    (Nat.beq (addRows (fun a r => d.allowance (d.load a) r) q.rows v) q.allowed))

/-- The tables, the rows and the outputs. `kinds` has multiplicity and exponent for each kind of product. The
list `outputs` has exponent and address for each coordinate, and `demands` their loads with 44 bits. The loads
in `table` include what each coordinate receives. -/
structure Certificate where
  table : Table
  loss : ℕ
  power : ℤ → ℕ
  kinds : List (ℕ × ℤ)
  fixedRows : List ℕ
  parts : List Part
  outputs : List (ℤ × ℕ)
  demands : ℕ

namespace Certificate
open Table
variable (c : Certificate)

def kindOf (i : ℕ) : ℕ × ℤ := c.kinds.getD i (0, 0)
def outOf (j : ℕ) : ℤ × ℕ := c.outputs.getD j (0, 0)
def loadedRows : List ℕ := c.parts.flatMap Part.rows
def words : List ℕ := c.fixedRows ++ c.loadedRows

def demandOf (j : ℕ) : ℕ := field 44 c.demands j
def received (j : ℕ) : ℕ := field 52 c.table.loads (Nat.succ j)
def anchor (j : ℕ) : ℕ := c.table.value (Nat.succ j)

/-- The value of the output j, rounded down. -/
def reached (j : ℕ) : ℕ :=
  Nat.div (Nat.mul (c.power (c.outOf j).1) (c.table.value (c.outOf j).2)) (Nat.pow 2 36)

noncomputable def overCoordinates (f : ℕ → ℕ) : ℕ := add f (List.range c.table.coordinates)

noncomputable def paidSum : ℕ := List.rec 0 (fun q _ s => Nat.add q.paid s) c.parts
noncomputable def allowedSum : ℕ := List.rec 0 (fun q _ s => Nat.add q.allowed s) c.parts
noncomputable def loadSum : ℕ := addRows (fun a _ => c.table.load a) c.loadedRows (Nat.succ c.table.last)

noncomputable def kindTest (i : ℕ) : Bool :=
  and (Nat.ble 1 (c.kindOf i).1)
    (Nat.beq (field 48 c.table.coefficients i) (Nat.mul (c.kindOf i).1 (c.power (c.kindOf i).2)))

noncomputable def coordinateTest (j : ℕ) : Bool :=
  and (Nat.ble (c.anchor j) (Nat.pow 2 36)) (and (Nat.ble (c.demandOf j) (c.received j))
    (and (Nat.ble (c.outOf j).2 (Nat.add c.table.last c.loadedRows.length)) (Nat.ble 1 (c.reached j))))

/-- More than demand * anchor / reached, and what the coordinate j receives beyond its demand. -/
def cost (j : ℕ) : ℕ := Nat.succ (Nat.div (Nat.mul (c.demandOf j) (c.anchor j)) (c.reached j))
def excess (j : ℕ) : ℕ := Nat.sub (c.received j) (c.demandOf j)

/-- The rows without a load. -/
noncomputable def fixedPart : Bool :=
  and (Nat.beq c.fixedRows.length c.table.fixed) (and (every c.table.fixedTest c.fixedRows)
    (c.table.valuesTest c.fixedRows (Nat.succ (Nat.add c.table.coordinates c.table.constants))))

/-- The tests that need all parts: kinds, constants, coordinates, accounts and the balance. -/
noncomputable def finalTest : Bool :=
  and (every c.kindTest (List.range 256))
  (and (Nat.beq (c.table.value 0) (Nat.pow 2 36))
  (and (every (fun a => Nat.ble 1 (c.table.value a))
    (List.range (Nat.succ (Nat.add c.table.coordinates c.table.constants))))
  (and (every c.coordinateTest (List.range c.table.coordinates))
  (and (Nat.beq (Nat.add c.paidSum (c.overCoordinates fun j => c.table.post (c.outOf j).2 (c.demandOf j))) c.table.loads)
  (and (Nat.ble (Nat.succ (Nat.add (Nat.mul 3 c.loadSum) (c.overCoordinates c.demandOf))) (Nat.pow 2 52))
    (Nat.ble (Nat.succ (Nat.add (Nat.add (c.overCoordinates c.cost) (Nat.mul c.loss (c.overCoordinates c.excess)))
      c.allowedSum)) (c.overCoordinates c.demandOf)))))))

/-- The parts pass their tests, one after the other, from the address v on. -/
def PartsPass (d : Table) : ℕ → List Part → Prop
  | _, [] => True
  | v, q :: l => d.partTest v q = true ∧ PartsPass d (v + q.rows.length) l

theorem PartsPass.cons {d : Table} {v w : ℕ} {q : Part} {l : List Part} (h : d.partTest v q = true)
    (next : v + q.rows.length = w) (rest : PartsPass d w l) : PartsPass d v (q :: l) :=
  ⟨h, next ▸ rest⟩

/-- The tests of a certificate. Each part can have a proof of its own. -/
structure Passes : Prop where
  fixed : c.fixedPart = true
  parts : PartsPass c.table (Nat.succ c.table.last) c.parts
  final : c.finalTest = true

end Certificate
end Growth1324.Lower.ProductRows
