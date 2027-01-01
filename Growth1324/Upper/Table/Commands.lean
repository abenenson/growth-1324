module

public import Growth1324.Upper.Table.Solve
public meta import Growth1324.Upper.Table.Solve
public meta import Lean.Elab.Command
public meta import Lean.Data.Json.Parser

public meta section

/-! # Commands that define the numbers

There is one stored table, `data/upper-table.json`. The command `given_table` reads it, and
nothing else is read. The other commands compute masks, columns and values from the definitions
that it made. Every command ends with ordinary definitions whose bodies consist of finished
numbers, and the kernel receives them like any other definition.

**No numeral has more than 4096 bits.** Lean writes a longer one digit by digit when it exports a
proof, and that would take hours. So each long number has a definition of its own that joins
pieces by shifts and sums, and halves that are equal are the same expression. Two columns share
one number: the first one stands in the lower halves of the fields, and the second one in the
upper halves. The trees of the columns take them apart with the mask `fields9`. In the same way up
to 128 masks share one number `marks`: the digit `j` of a field says whether the mask `j` has it.

**No proof relies on this code.** A definition alone says nothing about its number. What is known
about the numbers is stated in theorems, and the kernel proves these by a calculation of its own.
An error in this code can only make a theorem fail. -/

open Lean Elab Command

namespace Growth1324.Upper.Table.Commands

/-! ## Terms -/

private def nat : Expr := mkConst ``Nat
private def zero : List Lean.Level := [.zero]

private def pairType (a b : Expr) : Expr := mkApp2 (mkConst ``Prod [.zero, .zero]) a b

private def pair (a b x y : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) a b x y

private def list (a : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x r => mkApp3 (mkConst ``List.cons zero) a x r) (mkApp (mkConst ``List.nil zero) a)

/-- Give the kernel the definition `name : type := value` in the present namespace. -/
private def define (name : Name) (type value : Expr) (hints : ReducibilityHints := .abbrev) :
    CommandElabM Unit := do
  let name := (← getCurrNamespace) ++ name
  liftCoreM <| addDecl (forceExpose := true) <| .defnDecl
    { name, levelParams := [], type, value, hints, safety := .safe }

/-! ## Long numbers -/

/-- The longest numeral, in bits. -/
def pieceBits : Nat := 4096

/-- An expression for a number below `2^(4096 · 2^n)`. It joins two halves, and a half that is 0
is left out. -/
private def halves : Nat → Nat → Expr
  | 0, x => mkRawNatLit x
  | n + 1, x =>
    let k := pieceBits <<< n
    let top := x >>> k
    if top = 0 then halves n x else
      let low := x % 2 ^ k
      let moved := mkApp2 (mkConst ``Nat.shiftLeft) (halves n top) (mkRawNatLit k)
      if low = 0 then moved else mkApp2 (mkConst ``Nat.add) moved (halves n low)

/-- Equal parts of the expression are the same object. -/
private def joined (x : Nat) : Expr := ShareCommon.shareCommon' (halves 10 x)

/-- The number in an expression made by `joined`. -/
private def value : Expr → Nat
  | .lit (.natVal x) => x
  | .app (.app (.const ``Nat.add _) a) b => value a + value b
  | .app (.app (.const ``Nat.shiftLeft _) a) b => value a <<< value b
  | _ => 0

/-- Define a long number. The hint says that a comparison of two terms unfolds the number last. So a
proof that only names it does not open the sum. A calculation unfolds it as usual. -/
private def defineLong (name : Name) (x : Nat) : CommandElabM Unit :=
  define name nat (joined x) .opaque

/-- A numeral, or the name of a new definition if the number has more than 4096 bits. -/
private def long (name : Name) (x : Nat) : CommandElabM Expr := do
  if x >>> pieceBits = 0 then return mkRawNatLit x
  defineLong name x
  return mkConst ((← getCurrNamespace) ++ name)

/-- What the definition `name` needs: the number of its long numbers so far, the number of its marks,
and for each 128 marks one long number. -/
private structure Parts where
  name : Name
  masks : Nat := 0
  marks : Nat := 0
  fields : Array Nat := #[]

private abbrev Masks := StateT Parts CommandElabM

/-- A mask that consists of a few runs of fields. It has only a few different pieces. -/
private def mask (x : Nat) : Masks Expr := do
  let p ← get
  let e ← long (p.name.str s!"mask{p.masks}") x
  if e.isConst then set { p with masks := p.masks + 1 }
  return e

private def marksName (name : Name) (k : Nat) : Name := name.str s!"marks{k}"

/-- The number 1 in each of the `2^14` fields of the largest network. -/
private def allOnes : Nat := Compute.fieldRange 1 0 16384

/-- A mask with the same value in all its fields. Which fields these are is written as one digit in
each field of a number `marks`. -/
private def mark (x : Nat) : Masks Expr := do
  if x >>> pieceBits = 0 then return mkRawNatLit x
  let places := x &&& allOnes
  let v := x / places
  unless places * v = x do throwError "a mask with different values"
  let p ← get
  let k := p.marks / 128
  let j := p.marks % 128
  let fields := if j = 0 then p.fields.push places else p.fields.modify k (· + places <<< j)
  set { p with marks := p.marks + 1, fields }
  let here ← getCurrNamespace
  let all := mkConst (here ++ marksName p.name k)
  let digits := mkApp2 (mkConst ``Nat.shiftRight) all (mkRawNatLit j)
  let digits := mkApp2 (mkConst ``Nat.land) digits (mkConst (here ++ `ones14))
  return mkApp2 (mkConst ``Nat.mul) digits (mkRawNatLit v)

private def withMasks (name : Name) (type : Expr) (value : Masks Expr) : CommandElabM Unit := do
  let (value, p) ← value.run { name }
  for k in [0:p.fields.size] do defineLong (marksName name k) p.fields[k]!
  define name type value

private def pairs (xs : List (Nat × Nat)) : Masks Expr := do
  return list (pairType nat nat) (← xs.mapM fun p => return pair nat nat (← mask p.1) (← mask p.2))

private def network (xs : List (Nat × Nat)) : Masks Expr := do
  return list (pairType nat nat) (← xs.mapM fun p => return pair nat nat (← mark p.1) (← mark p.2))

private def copies (xs : List (Nat × Nat × Nat)) : Masks Expr := do
  return list (pairType nat (pairType nat nat)) (← xs.mapM fun p =>
    return pair nat (pairType nat nat) (← mark p.1) (pair nat nat (← mark p.2.1) (← mark p.2.2)))

private def blocks (xs : List (Nat × Bool × Nat)) : Masks Expr := do
  return list (pairType nat (pairType (mkConst ``Bool) nat)) (← xs.mapM fun p =>
    return pair nat (pairType (mkConst ``Bool) nat) (← mask p.1)
      (pair (mkConst ``Bool) nat (toExpr p.2.1) (← mask p.2.2)))

private def layout (L : Layout) : Masks Expr := do
  return mkApp4 (mkConst ``Layout.mk) (← copies L.copies) (← pairs L.parts) (← network L.network)
    (list (mkConst ``Level) (← L.levels.mapM fun l =>
      return mkApp3 (mkConst ``Level.mk) (← blocks l.blocks) (← mask l.keep) (← pairs l.moves)))

/-! ## Trees -/

private def treeType : Expr := mkApp (mkConst ``Tree) nat

private def leaf (x : Expr) : Expr := mkApp2 (mkConst ``Tree.leaf) nat x

/-- The tree of `2^n` expressions. A part with only zeros is one leaf. -/
private def tree : Nat → (Nat → Expr) → Expr
  | 0, f => leaf (f 0)
  | n + 1, f =>
    let l := tree n fun i => f (2 * i)
    let r := tree n fun i => f (2 * i + 1)
    let zero := leaf (mkRawNatLit 0)
    if l == zero && r == zero then zero else mkApp3 (mkConst ``Tree.node) nat l r

private def ofTree {α : Type} (type : Expr) (f : α → Expr) : Tree α → Expr
  | .leaf x => mkApp2 (mkConst ``Tree.leaf) type (f x)
  | .node l r => mkApp3 (mkConst ``Tree.node) type (ofTree type f l) (ofTree type f r)

/-- The value of an entry of a tree of finished numbers with at most the given depth. -/
private def entry : Nat → Expr → Nat → Except String Nat
  | depth, e, i => match depth, e.getAppFn.constName?, e.getAppArgs with
    | _, some ``Tree.leaf, #[_, .lit (.natVal x)] => .ok x
    | d + 1, some ``Tree.node, #[_, l, r] => entry d (if i % 2 = 0 then l else r) (i / 2)
    | _, _, _ => .error "not a tree of numbers"

private def body (name : Name) : CommandElabM Expr := do
  let some (.defnInfo d) := (← getEnv).find? (`Growth1324.Upper.Table ++ name)
    | throwError "{name} has not been computed"
  return d.value

/-- The first `n` entries of a tree that a command before has defined. -/
private def entries (name : Name) (n : Nat) : CommandElabM (Array Nat) := do
  let e ← body name
  (Array.range n).mapM fun i => match entry 12 e i with
    | .ok x => pure x
    | .error m => throwError "{name}: {m}"

/-- The name of the number that holds the column with the place `i` and the one with the place
`i + 2^bit`, where the digit `bit` of `i` is 0. -/
private def pairName (name : Name) (i : Nat) : Name := name.str s!"pair{i}"

/-- Define the tree `name` of `2^n` columns with 64-bit values in fields of 128 bits. The places
of two columns in one number differ in the digit `bit`. -/
private def defineColumns (name : Name) (n bit : Nat) (x : Array Nat) : CommandElabM Unit := do
  let mut parts : Array Expr := Array.replicate (2 ^ n) (mkRawNatLit 0)
  let low := mkConst ``Nat.land
  let fields := mkConst ((← getCurrNamespace) ++ `fields9)
  for i in [0:2 ^ n] do
    if !i.testBit bit then
      let j := i + 2 ^ bit
      if x[i]! ≠ 0 || x[j]! ≠ 0 then
        defineLong (pairName name i) (x[i]! + x[j]! <<< 64)
        let both := mkConst ((← getCurrNamespace) ++ pairName name i)
        if x[i]! ≠ 0 then parts := parts.set! i (mkApp2 low both fields)
        let moved := mkApp2 (mkConst ``Nat.shiftRight) both (mkRawNatLit 64)
        if x[j]! ≠ 0 then parts := parts.set! j (mkApp2 low moved fields)
  let all := parts
  define name treeType (tree n fun i => all[i]!)

/-- The columns that `defineColumns` has stored with the same numbers. -/
private def columns (name : Name) (n bit : Nat) : CommandElabM (Array Nat) := do
  let env ← getEnv
  let fields := allOnes * Compute.low64
  let mut x := Array.replicate (2 ^ n) 0
  for i in [0:2 ^ n] do
    if let some (.defnInfo d) := env.find? (`Growth1324.Upper.Table ++ pairName name i) then
      let both := value d.value
      x := x.set! i (both &&& fields)
      x := x.set! (i + 2 ^ bit) ((both >>> 64) &&& fields)
  return x

private def number (name : Name) : CommandElabM Nat := do
  let .lit (.natVal x) ← body name | throwError "{name} is not a number"
  return x

/-! ## The commands -/

private def ofExcept {α : Type} (x : Except String α) : CommandElabM α :=
  match x with
  | .ok a => pure a
  | .error m => throwError "table: {m}"

/-- `given_table "file"` reads the table from a file of this repository and defines `givenS`,
`givenU`, `givenT`, the bound `givenAbove / givenBelow`, and trees `givenQ`, `givenH` and `givenR`
with 512 entries each. The values of `s`, `u`, `t`, `q`, `h` and `r` are in units of `2^(-26)`.
The bound is given by its numerator and denominator. -/
elab "given_table " file:str : command => do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let json ← ofExcept (Json.parse (← IO.FS.readFile (dir / "../../.." / file.getString)))
  let get := fun (key : String) => ofExcept (json.getObjValAs? Nat key)
  let column := fun (key : String) => do
    let xs ← ofExcept (json.getObjValAs? (Array Nat) key)
    unless xs.size = 512 do throwError "table: {key} has {xs.size} entries"
    return xs
  unless (← get "price_bits") = 26 && (← get "gaps") = 7 do throwError "table: another format"
  let bound ← ofExcept (json.getObjValAs? (Array Nat) "bound")
  unless bound.size = 2 do throwError "table: the bound is not a fraction"
  for (name, x) in [(`givenS, ← get "s"), (`givenU, ← get "u"), (`givenT, ← get "t"),
      (`givenAbove, bound[0]!), (`givenBelow, bound[1]!)] do
    define name nat (mkRawNatLit x)
  for (name, key) in [(`givenQ, "q"), (`givenH, "h"), (`givenR, "r")] do
    let xs ← column key
    define name treeType (tree 9 fun i => mkRawNatLit xs[i]!)

private def setting : CommandElabM Compute.Setting := do
  let s ← number `givenS
  return { forests := Compute.forests 9, s, alpha := unit26 - s, q := ← entries `givenQ 512 }

/-- The parts of the forests in the checks of the gaps: six times 1153 fields. -/
def partFields : Nat := 1153

/-- `packed_masks` defines `layout8` and `layout9`, the copies `ups` for the sizes 1 to 8, the
masks `prices`, the number `ones14` with a 1 in `2^14` fields, and the simple masks `fields8`,
`fields9`, `ones9`, `guard8`, `guard9`, `wide14`,
`onesBySize`, `partMask`, `partOnes`, `partGuard` and `partNonempty`. -/
elab "packed_masks" : command => do
  let T ← setting
  let L := T.forests
  let r ← entries `givenR 512
  defineLong `ones14 allOnes
  withMasks `layout8 (mkConst ``Layout) (layout (L.layout 8 8))
  withMasks `layout9 (mkConst ``Layout) (layout (L.layout 9 9))
  withMasks `ups (mkApp (mkConst ``List zero) (mkApp (mkConst ``List zero) (pairType nat nat)))
    do return list (mkApp (mkConst ``List zero) (pairType nat nat)) (← (L.moves 8).mapM pairs)
  let P := L.prices (fun i => r[i]!) 27
  withMasks `prices (mkConst ``PriceData) do
    return mkApp4 (mkConst ``PriceData.mk) (← copies P.copies) (← network P.network)
      (list nat (← P.digits.mapM mark)) (← mask P.nonempty)
  let n8 := T.fields 8
  let n9 := T.fields 9
  let range := Compute.fieldRange
  let low := Compute.low64
  for (name, x) in [(`fields8, range low 0 n8), (`fields9, range low 0 n9), (`ones9, range 1 0 n9),
      (`guard8, range (2 ^ 100) 0 n8), (`guard9, range (2 ^ 100) 0 n9), (`wide14, range low 0 16384),
      (`partMask, range low 0 partFields), (`partOnes, range 1 0 partFields),
      (`partGuard, range (2 ^ 100) 0 partFields), (`partNonempty, range low 1 (partFields - 1))] do
    defineLong name x
  withMasks `onesBySize (mkApp (mkConst ``List zero) nat)
    do return list nat (← (List.range 9).mapM fun a =>
      mask (range 1 L.off[a]! (L.off[a+1]! - L.off[a]!)))

/-- `packed_descents` defines the trees `endColumns` (the state `i` and the number `g` at the place
`8 i + g`) and `zeroColumns`. -/
elab "packed_descents" : command => do
  let T ← setting
  let C := Compute.endColumns (T.descentData 8)
  defineColumns `endColumns 12 0 C
  let c := Compute.zeroColumns T C
  defineColumns `zeroColumns 9 1 c

/-- `packed_survival` defines the tree `survivalValues`. The site `2 n` has the place `n`. -/
elab "packed_survival" : command => do
  let C ← columns `endColumns 12 0
  let c ← columns `zeroColumns 9 1
  let Z := Compute.survivalValues (← setting) C c
  defineColumns `survivalValues 8 0 Z

/-- `packed_gaps` defines the tree `gapValues` (the gap `g` from 1 to 7 and the site `2 n` at the
place `8 n + g`), the tree `rows` of the rows for the empty forest, and the list `descentBounds`
of nine trees. -/
elab "packed_gaps" : command => do
  let T ← setting
  let r ← entries `givenR 512
  let C ← columns `endColumns 12 0
  let c ← columns `zeroColumns 9 1
  let rows := Compute.weightRows C c
  let numbers := mkApp (mkConst ``List zero) nat
  define `rows (mkApp (mkConst ``Tree) numbers)
    (ofTree numbers (fun xs => list nat (xs.map mkRawNatLit)) rows)
  let kappa := Compute.descentBounds rows
  define `descentBounds (mkApp (mkConst ``List zero) treeType)
    (list treeType (kappa.map (ofTree nat mkRawNatLit)))
  let W := T.survivalData (T.forests.prices (fun i => r[i]!) 27)
  let Y := Compute.gapValues T W C c (← columns `survivalValues 8 0)
  defineColumns `gapValues 11 3 Y

end Growth1324.Upper.Table.Commands
