module

public import Growth1324.Lower.ForestTable.Codes
public meta import Lean.Elab.Term
public meta import Std.Data.HashMap

public meta section

/-!
# Reading the table at compile time

`table% name` is a number or a `Trie` that is computed from the file `data/lower-table.txt` when the module is
compiled. The code reads this file and nothing else, it writes nothing, and the same file always gives the same
terms. The kernel sees only numbers, in pieces of at most 4096 bits. The kernel checks the stated conditions on
the numbers used in the proof.

The file has only integers. A pair of a multiplicity m and an exponent e is the number 32 (m - 1) + e + 8. A form
with one monomial is this number and an address, and a form with n > 1 monomials is -n and then its monomials. In the
order of the file:

* price (two numbers), bits of the values, bits of the grid, loss, and the numbers of forests, coordinates, constants,
  rows without a load and rows;
* the contour of each forest but the first, as a binary number;
* for each coordinate the number of its forest, value, load, exponent and address of the output;
* the constants;
* for each row the value, the load if it has one, the factor, and the products with kind and two addresses;
* for each pair of forests (A, H) the claim `restart` (or two zeros), and the lists of the claims `rest` without and
  with promotion and `peel`, each with the number of its forest S;
* the claims `start` and `full` for each forest but the first, and the claims `aligned` for each output;
* the forms for the two inverses, and the letters: output, input and address;
* the choices of marked vertices: forest, number of first trees, resulting forest and the marks as binary numbers;
* the grid: its root, and for each pair of forests the value and, for each cut, a value and the list of the rules.
-/

namespace Growth1324.Lower.ForestTable.Reader
open Lean Std

def path : System.FilePath := "data/lower-table.txt"

/-- The integers of a text, separated by spaces and ends of lines. -/
def integers (text : ByteArray) : Except String (Array Int) := Id.run do
  let mut out : Array Int := Array.mkEmpty 1000000
  let mut x := 0
  let mut neg := false
  let mut inside := false
  for c in text do
    if 48 ≤ c && c ≤ 57 then
      x := 10 * x + (c.toNat - 48)
      inside := true
    else if c == 45 && !inside then neg := true
    else if c == 32 || c == 10 then
      if inside then out := out.push (if neg then -(x : Int) else x)
      x := 0; neg := false; inside := false
    else return .error "unexpected character in the table"
  if inside || neg then return .error "the table does not end with a line"
  return .ok out

abbrev M := StateT Nat (ReaderT (Array Int) (Except String))

def int : M Int := do
  let i ← get
  let some x := (← read)[i]? | throw "the table is too short"
  set (i + 1)
  return x

def nat : M Nat := do
  let x ← int
  if x < 0 then throw "negative number in the table"
  return x.toNat

def times {α : Type} (n : Nat) (m : M α) : M (Array α) := do
  let mut out := Array.mkEmpty n
  for _ in [0:n] do out := out.push (← m)
  return out

def list {α : Type} (m : M α) : M (Array α) := do times (← nat) m

/-- Multiplicity, exponent and address. -/
abbrev Mono := Nat × Int × Nat

def unkind (k : Nat) : Nat × Int := (k / 32 + 1, (k % 32 : Nat) - 8)

def form : M (Array Mono) := do
  let k ← int
  let mono (k : Nat) : M Mono := do let (m, e) := unkind k; return (m, e, ← nat)
  if k < 0 then times (-k).toNat (do mono (← nat)) else return #[← mono k.toNat]

structure Row where
  value : Nat
  load : Nat
  factor : Nat
  /-- multiplicity, exponent and two addresses -/
  terms : Array (Nat × Nat × Nat × Nat)
  deriving Inhabited

structure PairClaims where
  a : Nat
  h : Nat
  restart : Array Mono
  rest : Array (Nat × Array Mono)
  rest' : Array (Nat × Array Mono)
  peel : Array (Nat × Array Mono)

structure Raw where
  price : Nat × Nat
  bits : Nat
  gridBits : Nat
  loss : Nat
  words : Array Nat
  /-- forest, value, load, and exponent and address of the output -/
  coords : Array (Nat × Nat × Nat × Nat × Nat)
  constants : Array Nat
  fixed : Nat
  rows : Array Row
  pairs : Array PairClaims
  starts : Array (Array Mono)
  fulls : Array (Array Mono)
  aligned : Array (Nat × Array (Nat × Nat))
  inverse : Array Mono × Array Mono
  letters : Array (Nat × Nat × Nat)
  marks : Array (Nat × Nat × Nat × Array Nat)
  root : Nat
  grid : Array (Nat × Nat × Nat × Array (Nat × Array (Array Nat)))
  deriving Inhabited

def raw : M Raw := do
  let price := (← nat, ← nat)
  let bits ← nat; let gridBits ← nat; let loss ← nat
  let forests ← nat; let n ← nat; let c ← nat; let fixed ← nat; let r ← nat
  let words ← times (forests - 1) nat
  let coords ← times n (do return (← nat, ← nat, ← nat, ← nat, ← nat))
  let constants ← times c nat
  let mut rows := #[]
  for i in [0:r] do
    let value ← nat
    let load ← if i < fixed then pure 0 else nat
    let factor ← nat
    let terms ← list (do let (m, e) := unkind (← nat); return (m, e.toNat, ← nat, ← nat))
    rows := rows.push { value, load, factor, terms }
  let claims := list (do return (← nat, ← form))
  let pairs ← list (do
    let a ← nat; let h ← nat; let f ← form
    let rest ← claims; let rest' ← claims; let peel ← claims
    return { a, h, restart := if f == #[(1, -8, 0)] then #[] else f, rest, rest', peel : PairClaims })
  let starts ← times (forests - 1) form
  let fulls ← times (forests - 1) form
  let aligned ← list (do return (← nat, ← list (do return (← nat, ← nat))))
  let inverse := (← form, ← form)
  let letters ← list (do return (← nat, ← nat, ← nat))
  let marks ← list (do return (← nat, ← nat, ← nat, ← list nat))
  let root ← nat
  let grid ← list (do return (← nat, ← nat, ← nat, ← list (do return (← nat, ← list (times 5 nat)))))
  unless (← get) == (← read).size do throw "the table is too long"
  return { price, bits, gridBits, loss, words := #[0] ++ words, coords, constants, fixed, rows, pairs, starts, fulls,
           aligned, inverse, letters, marks, root, grid }

/-! ## Packing -/

/-- A number with w bits for each entry, joined in the middle. -/
partial def pack (w : Nat) (x : Array Nat) : Nat :=
  go 0 x.size
where
  go (a b : Nat) : Nat :=
    if a ≥ b then 0 else if a + 1 == b then x[a]!
    else let m := (a + b) / 2; go a m + (go m b <<< (w * (m - a)))

/-- A number as a term. A number with more than 4096 bits is joined from pieces of at most 4096 bits, as a balanced
tree of shifts. -/
partial def number (x : Nat) : Expr :=
  if x < 2 ^ 4096 then mkRawNatLit x
  else
    let w := 4096 * 2 ^ (x.log2 / 4096).log2
    mkApp2 (mkConst ``Nat.lor) (number (x % 2 ^ w))
      (mkApp2 (mkConst ``Nat.shiftLeft) (number (x >>> w)) (mkRawNatLit w))

def zero : Expr := mkApp (mkConst ``Trie.leaf) (mkRawNatLit 0)

partial def trie (x : Array Nat) : Expr :=
  if x.all (· == 0) then zero
  else if x.size == 1 then mkApp (mkConst ``Trie.leaf) (number x[0]!)
  else mkApp2 (mkConst ``Trie.node) (trie (half x 0)) (trie (half x 1))
where
  half (x : Array Nat) (b : Nat) : Array Nat := (Array.range ((x.size + 1 - b) / 2)).map fun i => x[2 * i + b]!

/-- A tree of the given depth from the entries that are not zero. -/
partial def sparse (depth : Nat) (l : Array (Nat × Nat)) : Expr :=
  if l.isEmpty then zero
  else if depth == 0 then mkApp (mkConst ``Trie.leaf) (number l[0]!.2)
  else mkApp2 (mkConst ``Trie.node) (sparse (depth - 1) (half 0)) (sparse (depth - 1) (half 1))
where
  half (b : Nat) : Array (Nat × Nat) := (l.filter fun q => q.1 % 2 == b).map fun q => (q.1 / 2, q.2)

/-- An array of the length n with the given entries, zero elsewhere. -/
def spread (n : Nat) (l : Array (Nat × Nat)) : Array Nat :=
  l.foldl (fun x (i, v) => x.setIfInBounds i v) (Array.replicate n 0)

/-! ## Forests -/

def order (w : Nat) : Nat := if w == 0 then 0 else (w.log2 + 1) / 2

/-- The contours of the children of the first tree and of the other trees. -/
def split (w : Nat) : Nat × Nat := Id.run do
  let n := 2 * order w
  let mut depth := 0
  for i in [0:n] do
    if w.testBit (n - 1 - i) then depth := depth + 1 else depth := depth - 1
    if depth == 0 then
      let rest := n - 1 - i
      return ((w >>> (rest + 1)) - 2 ^ (i - 1), w % 2 ^ rest)
  return (0, 0)

/-- The contour of a forest from the children of the first tree and the other trees. -/
def cons (d t : Nat) : Nat := (((1 <<< (2 * order d)) + d) * 2) <<< (2 * order t) ||| t

structure Forests where
  words : Array Nat
  index : HashMap Nat Nat
  heads : Array Nat
  tails : Array Nat

def forests (words : Array Nat) : Forests :=
  let index : HashMap Nat Nat := (Array.range words.size).foldl (fun m i => m.insert words[i]! i) {}
  let find (w : Nat) := index.getD w 0
  { words, index, heads := words.map fun w => find (split w).1, tails := words.map fun w => find (split w).2 }

namespace Forests
variable (f : Forests)

def size (i : Nat) : Nat := order f.words[i]!
/-- The number of forests with at most n vertices. -/
def upTo (n : Nat) : Nat := (f.words.filter fun w => order w ≤ n).size
partial def roots (i : Nat) : List Nat := if i == 0 then [] else f.heads[i]! :: roots f.tails[i]!
def pair (d t : Nat) : Nat := f.index.getD (cons f.words[d]! f.words[t]!) 0
def slots : Array Nat × Array Nat := Id.run do
  let bounds := f.words.map fun w => f.upTo (7 - order w)
  let mut starts := #[]
  let mut s := 0
  for b in bounds do starts := starts.push s; s := s + b
  return (starts, bounds)
def pairs : Array Nat × Array Nat := Id.run do
  let mut starts := #[]
  let mut cells := #[]
  for d in [0:f.words.size] do
    if f.size d ≤ 6 then
      starts := starts.push cells.size
      for t in [0:f.upTo (6 - f.size d)] do cells := cells.push (f.pair d t)
  return (starts, cells)

end Forests

/-! ## Everything together -/

/-- A monomial as one number. -/
def mono (q : Mono) : Nat := q.1 + 1024 * q.2.2 + 16777216 * (q.2.1 + 16).toNat

/-- The forms with their numbers. The form 0 has no monomials. -/
structure Forms where
  index : HashMap (Array Nat) Nat := {}
  all : Array Nat := #[0]

def Forms.add (d : Forms) (f : Array Mono) : Nat × Forms :=
  let x := (f.map mono).qsort fun a b => a / 1024 < b / 1024
  if x.isEmpty then (0, d) else
  match d.index[x]? with
  | some i => (i, d)
  | none => (d.all.size, { index := d.index.insert x d.all.size, all := d.all.push (x.size + 64 * pack 32 x) })

def kindsOf (r : Raw) : Array (Nat × Nat) :=
  let all := r.rows.foldl (fun (m : HashMap (Nat × Nat) Unit) q =>
    q.terms.foldl (fun m t => m.insert (t.1, t.2.1) ()) m) {}
  (all.toArray.map Prod.fst).qsort fun a b => a.2 < b.2 || a.2 == b.2 && a.1 < b.1

/-- The integer part of 2 ^ bits * h ^ e, where h is 1 minus the price. -/
def power (r : Raw) (e : Nat) : Nat := 2 ^ r.bits * (r.price.2 - r.price.1) ^ e / r.price.2 ^ e

/-- A row as one number. The largest product comes first. The others are in the order of their addresses. -/
def rowWord (r : Raw) (value : Array Nat) (powers : Array Nat) (kind : HashMap (Nat × Nat) Nat) (q : Row) : Nat :=
  let place (t : Nat × Nat × Nat × Nat) := (min t.2.2.1 t.2.2.2, max t.2.2.1 t.2.2.2)
  let sides (t : Nat × Nat × Nat × Nat) := let (a, b) := place t; if a == 0 then (b, 0) else (a, b)
  let weight (t : Nat × Nat × Nat × Nat) := t.1 * powers[t.2.1]! * value[t.2.2.1]! * value[t.2.2.2]!
  let word (t : Nat × Nat × Nat × Nat) := let (a, b) := sides t; kind.getD (t.1, t.2.1) 0 + 256 * (a + 16384 * b)
  let key (t : Nat × Nat × Nat × Nat) := let (a, b) := sides t; t.2.1 + 16 * (a + 16384 * b)
  let top := q.terms.foldl (fun best t => if weight best < weight t then t else best) q.terms[0]!
  let tail := (q.terms.filter fun t => key t != key top).qsort fun a b => key a < key b
  let _ := r
  q.factor + 16384 * (tail.size + 1024 * pack 36 ((#[top] ++ tail).map word))

/-- The numbers for the rows, with the rules of `ProductRows.Table` for the payments. -/
structure Sheet where
  coefficients : Nat
  loads : Nat
  parts : Array (Nat × Nat × Nat × Nat)

/-- The payments of the rows with a load, in the given number of parts. -/
def payments (r : Raw) (value powers : Array Nat) (kinds : Array (Nat × Nat)) (words : Array Nat) (parts : Nat) :
    Sheet := Id.run do
  let n := r.coords.size
  let last := n + r.constants.size + r.fixed
  let account (a : Nat) := if a ≤ n then a else n + 1 + (a - last)
  let count := n + 2 + (r.rows.size - r.fixed)
  let coefficient := kinds.map fun (m, e) => m * powers[e]!
  let weight (x : Nat) := coefficient[x % 256]! * (value[x / 2 ^ 8 % 2 ^ 14]! * value[x / 2 ^ 22]!)
  let mut all := Array.replicate count 0
  for (_, _, load, _, a) in r.coords do
    all := all.modify (account a) (· + load)
  let mut out := #[]
  let loaded := r.rows.size - r.fixed
  let step := (loaded + parts - 1) / parts
  for k in [0:parts] do
    let begin := k * step
    let stop := min loaded (begin + step)
    let mut paid := Array.replicate count 0
    let mut allowed := 0
    for i in [r.fixed + begin:r.fixed + stop] do
      let w := words[i]!
      let p := r.rows[i]!.load
      let xs := (Array.range (w / 2 ^ 14 % 1024 + 1)).map fun j => w >>> (24 + 36 * j) % 2 ^ 36
      let ws := xs.map weight
      let total := ws.foldl (· + ·) 0
      let part := ws.map fun x => p * x / total
      let rest := p - (part.foldl (· + ·) 0 - part[0]!)
      let part := part.set! 0 rest
      allowed := allowed + (rest * total / ws[0]! + 1 - p)
      paid := paid.modify (account (w % 2 ^ 14)) (· + p)
      for j in [0:xs.size] do
        paid := paid.modify (account (xs[j]! / 2 ^ 8 % 2 ^ 14)) (· + part[j]!)
        paid := paid.modify (account (xs[j]! / 2 ^ 22)) (· + part[j]!)
    out := out.push (begin, stop - begin, pack 52 paid, allowed)
    all := (all.zip paid).map fun (x, y) => x + y
  return { coefficients := pack 48 coefficient, loads := pack 52 all, parts := out }

def build (r : Raw) : HashMap String Expr := Id.run do
  let lit := number
  let f := forests r.words
  let count := r.words.size
  let n := r.coords.size
  let first := 1 + n + r.constants.size
  let size := first + r.rows.size
  let (starts, cells) := f.pairs
  let (slots, bounds) := f.slots
  let slot (a h : Nat) := slots[a]! + h
  let mut out : HashMap String Expr := {}
  out := out.insert "heads" (lit (pack 10 f.heads))
  out := out.insert "tails" (lit (pack 10 f.tails))
  out := out.insert "starts" (lit (pack 10 starts))
  out := out.insert "cells" (lit (pack 10 cells))
  out := out.insert "lengths" (lit (pack 3 ((Array.range count).map fun i => (f.roots i).length)))
  out := out.insert "flats" (lit (pack 3 ((Array.range count).map fun i =>
    let l := f.roots i; if l.all (· == 0) then l.length else 0)))
  out := out.insert "bounds" (lit (pack 10 bounds))
  out := out.insert "slots" (lit (pack 12 slots))
  -- marked vertices
  let mut entries : Array (Array Nat) := Array.replicate 8192 #[]
  for (i, e, d, ms) in r.marks do
    entries := entries.modify (8 * i + e) fun l => l ++ ms.map fun m => d + 1024 * m
  out := out.insert "marks" (trie (entries.map fun l => l.size + 1024 * pack 32 (l.qsort (· < ·))))
  -- claims
  let mut d : Forms := {}
  let mut rests := Array.replicate 2056 0
  let mut rests' := rests
  let mut peels := rests
  let mut restarts := rests
  let page (d : Forms) (l : Array (Nat × Array Mono)) (m : Nat) : Nat × Forms := Id.run do
    let mut d := d
    let mut x := Array.replicate m 0
    for (s, q) in l do
      let (i, d') := d.add q
      d := d'; x := x.setIfInBounds s i
    return (pack 15 x, d)
  for p in r.pairs do
    let i := slot p.a p.h
    let (x, d1) := page d p.rest 197
    let (y, d2) := page d1 p.rest' 197
    let (z, d3) := page d2 p.peel 626
    let (w, d4) := d3.add p.restart
    d := d4
    rests := rests.set! i x; rests' := rests'.set! i y; peels := peels.set! i z; restarts := restarts.set! i w
  let mut firsts := #[0]
  for q in r.starts do let (i, d') := d.add q; d := d'; firsts := firsts.push i
  let mut fulls := #[0]
  for q in r.fulls do let (i, d') := d.add q; d := d'; fulls := fulls.push i
  out := out.insert "forms" (trie d.all)
  out := out.insert "rests" (trie rests)
  out := out.insert "rests'" (trie rests')
  out := out.insert "peels" (trie peels)
  out := out.insert "restarts" (lit (pack 15 restarts))
  out := out.insert "firsts" (lit (pack 15 firsts))
  out := out.insert "fulls" (lit (pack 15 fulls))
  out := out.insert "aligned" (trie (spread count (r.aligned.map fun (j, l) => (j, pack 14 (spread count l)))))
  let byLetter := r.letters.foldl (fun x (d, a, v) => x.modify d fun l => l.push (a, v - n)) (Array.replicate 197 #[])
  out := out.insert "letters" (trie (byLetter.map fun l => pack 10 (spread 197 l)))
  out := out.insert "list" (lit (pack 10 (r.coords.map (·.1))))
  out := out.insert "coordinates" (lit n)
  out := out.insert "first" (lit first)
  out := out.insert "size" (lit size)
  out := out.insert "inverse" (lit (r.inverse.1[0]!).2.2)
  out := out.insert "inverse'" (lit (r.inverse.2[0]!).2.2)
  out := out.insert "origin" (lit ((r.fulls[0]!)[0]!.2.2 - 1))
  -- rows
  let kinds := kindsOf r
  let kind : HashMap (Nat × Nat) Nat := (Array.range kinds.size).foldl (fun m i => m.insert kinds[i]! i) {}
  let value := #[2 ^ r.bits] ++ r.coords.map (·.2.1) ++ r.constants ++ r.rows.map (·.value)
  let powers := (Array.range 16).map (power r)
  let pad := kinds ++ Array.replicate (256 - kinds.size) (1, 0)
  let words := r.rows.map (rowWord r value powers kind)
  let parts := 6
  let sheet := payments r value powers pad words parts
  out := out.insert "values" (lit (pack 44 value))
  out := out.insert "coefficients" (lit sheet.coefficients)
  out := out.insert "loads" (lit sheet.loads)
  for k in [0:parts] do
    let (start, size, paid, allowed) := sheet.parts[k]!
    out := out.insert s!"start {k}" (lit (r.fixed + start))
    out := out.insert s!"size {k}" (lit size)
    out := out.insert s!"paid {k}" (lit paid)
    out := out.insert s!"allowed {k}" (lit allowed)
  out := out.insert "demands" (lit (pack 44 (r.coords.map (·.2.2.1))))
  out := out.insert "outs" (lit (pack 24 (r.coords.map fun (_, _, _, e, a) => a + 16384 * (e + 16))))
  out := out.insert "constants" (lit r.constants.size)
  out := out.insert "fixed" (lit r.fixed)
  out := out.insert "loss" (lit r.loss)
  out := out.insert "mults" (lit (pack 10 (pad.map (·.1))))
  out := out.insert "exps" (lit (pack 4 (pad.map (·.2))))
  out := out.insert "rows" (trie words)
  -- the grid
  let mut zs : Array (Array (Nat × Nat)) := Array.replicate 256 #[]
  let mut vs : Array (Array (Nat × Nat)) := Array.replicate 2048 #[]
  let mut rules := #[]
  zs := zs.modify 0 fun l => l.push (0, r.root)
  vs := vs.modify 0 fun l => l.push (0, r.root)
  for (a, b, z, cuts) in r.grid do
    zs := zs.modify a fun l => l.push (b, z)
    for e in [0:cuts.size] do
      let (v, rs) := cuts[e]!
      vs := vs.modify (8 * a + e) fun l => l.push (b, v)
      let ws := rs.map fun q =>
        let x := f.size a - f.size q[0]! - f.size q[2]!
        let y := f.size b - f.size q[1]! - f.size q[4]!
        q[4]! + 2 ^ 8 * (q[2]! + 2 ^ 8 * (q[3]! + 2 ^ 3 * (q[1]! + 2 ^ 8 * (q[0]! + 2 ^ 8 * (y + 2 * x)))))
      unless ws.isEmpty do
        rules := rules.push (8 * (256 * a + b) + e, ws.size + 1024 * pack 37 (ws.qsort (· < ·)))
  let page (l : Array (Nat × Nat)) := if l.isEmpty then 0 else pack 48 (spread 197 l)
  out := out.insert "pairs" (trie (zs.map page))
  out := out.insert "cuts" (trie (vs.map page))
  out := out.insert "rules" (sparse 19 rules)
  return out

initialize cache : IO.Ref (Option (HashMap String Expr)) ← IO.mkRef none

/-- The terms of the table. The file is read once for each module. -/
def terms (root : System.FilePath := ".") : IO (HashMap String Expr) := do
  if let some x ← cache.get then return x
  let table ← IO.ofExcept (integers (← IO.FS.readBinFile (root / path)))
  let (r, _) ← IO.ofExcept ((raw.run 0).run table)
  let x := build r
  cache.set (some x)
  return x

/-- The number or the tree with this name, computed from the file. -/
elab "table% " name:str : term => do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let some x := (← terms (dir / "../../.."))[name.getString]? | throwError "the table has no part {name.getString}"
  return x

end Growth1324.Lower.ForestTable.Reader
