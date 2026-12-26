module
prelude
public import Init
public meta import Lean.Elab.Command
public meta import Lean.Elab.Term

/-! Commands that turn a raw file into a term. File lengths, record widths, counts, part
sizes and constructor names are supplied as needed by each command. Nothing here is trusted:
the kernel checks each returned term, and the size and order tests below only give
earlier error messages. For use in an input library, import this file from a library that loads its
plugin, by a private `meta import`. -/

public meta section
open Lean

namespace RouteIO

/-! ## Bytes -/

/-- One mebibyte per literal. -/
def maxWords : Nat := 2^17

/-- `n` little-endian 64-bit words from byte `pos`, split at the middle. `n` need not
be a power of two. -/
partial def readWords (buf : ByteArray) (pos n : Nat) : Nat :=
  if n == 0 then 0
  else if n == 1 then (buf.extract pos (pos+8)).toUInt64LE!.toNat
  else
    let m := n / 2
    readWords buf pos m + (readWords buf (pos+8*m) (n-m) <<< (64*m))

partial def writeWords (acc : ByteArray) (x n : Nat) : ByteArray :=
  if n == 0 then acc
  else if n == 1 then Id.run do
    let mut a := acc
    let mut w := x.toUInt64
    for _ in [0:8] do
      a := a.push w.toUInt8
      w := w >>> 8
    return a
  else
    let m := n / 2
    let bits := 64*m
    writeWords (writeWords acc (x % (1 <<< bits)) m) (x >>> bits) (n-m)

def load (path : String) (size : Nat) : IO ByteArray := do
  let buf ← IO.FS.readBinFile path
  unless buf.size == size do
    throw <| IO.userError s!"{path}: {buf.size} bytes, expected {size}"
  return buf

/-! ## Terms -/

def lit (n : Nat) : Expr := .lit (.natVal n)

/-- Constructors come from the call site by full name. -/
def named (id : Ident) : Elab.Term.TermElabM Expr := do
  let c ← getConstInfo id.getId
  unless c.levelParams.isEmpty do throwError "{id.getId} has universe parameters"
  return mkConst id.getId

/-- The one balanced builder. `node i m` receives the first position and the size of
the left half. Banks, roots and wires differ only in `leaf` and `node`. -/
partial def balance (leaf : Nat → Expr) (node : Nat → Nat → Expr → Expr → Expr)
    (i n : Nat) : Expr :=
  if n ≤ 1 then leaf i
  else
    let m := n / 2
    node i m (balance leaf node i m) (balance leaf node (i+m) (n-m))

/-- `total` records, each `key` words followed by `row` words. -/
structure Shape where
  key : Nat
  row : Nat
  total : Nat

namespace Shape

def words (s : Shape) : Nat := s.key + s.row
def keyAt (s : Shape) (buf : ByteArray) (i : Nat) : Nat :=
  readWords buf (8*(s.words*i)) s.key
def rowAt (s : Shape) (buf : ByteArray) (i : Nat) : Nat :=
  readWords buf (8*(s.words*i+s.key)) s.row

def ordered (s : Shape) (buf : ByteArray) (i n : Nat) : Bool := Id.run do
  for j in [i:i+n-1] do
    unless s.keyAt buf j < s.keyAt buf (j+1) do return false
  return true

def read (s : Shape) (path : String) : Elab.Term.TermElabM ByteArray := do
  unless 0 < s.key && 0 < s.row && 0 < s.total && s.words ≤ maxWords do
    throwError "unsupported record shape {s.key}+{s.row} words, {s.total} records"
  load path (8*(s.words*s.total))

end Shape

/-! ## Elaborators -/

/-- One joined literal of `words` words. -/
elab "rawNat% " file:str words:num : term => do
  let n := words.getNat
  unless 0 < n && n ≤ maxWords do throwError "unsupported literal length {n}"
  let buf ← load file.getString (8*n)
  return lit (readWords buf 0 n)

/-- `rawBank% file keyWords rowWords total start count fork slot`. `total` is the record
count of this file. Give a large bank one file per part, since each call reads its
whole file. -/
elab "rawBank% " file:str key:num row:num total:num start:num count:num
    fork:ident slot:ident : term => do
  let s : Shape := ⟨key.getNat,row.getNat,total.getNat⟩
  let i := start.getNat
  let n := count.getNat
  let buf ← s.read file.getString
  unless 0 < n && i+n ≤ s.total do throwError "interval {i}+{n} outside {s.total} records"
  unless s.ordered buf i (min (n+1) (s.total-i)) do throwError "keys are not increasing"
  let f ← named fork
  let l ← named slot
  return balance (fun j => mkApp2 l (lit (s.keyAt buf j)) (lit (s.rowAt buf j)))
    (fun j m a b => mkApp3 f (lit (s.keyAt buf (j+m-1))) a b) i n

/-- `rawRoot% file keyWords count base fork`. Part `p` is the constant `base` with `p`
appended to its last component. The file holds only the last key of each part, so the
root never reads a row. A wrong pivot gives misses, never a wrong row. -/
elab "rawRoot% " file:str key:num count:num base:ident fork:ident : term => do
  let w := key.getNat
  let n := count.getNat
  unless 0 < w && 0 < n && w*n ≤ maxWords do throwError "unsupported root shape"
  let buf ← load file.getString (8*(w*n))
  let .str pre last := base.getId | throwError "expected a constant name"
  let name := fun (p : Nat) => Name.str pre (last ++ toString p)
  for p in [0:n] do
    discard <| getConstInfo (name p)
  let f ← named fork
  return balance (fun p => mkConst (name p))
    (fun p m a b => mkApp3 f (lit (readWords buf (8*(w*(p+m-1))) w)) a b) 0 n

/-- `rawWire% file keyWords count join ref`. The node stores the size of its left half. -/
elab "rawWire% " file:str key:num count:num join:ident ref:ident : term => do
  let w := key.getNat
  let n := count.getNat
  unless 0 < w && 0 < n && w*n ≤ maxWords do throwError "unsupported wire shape"
  let buf ← load file.getString (8*(w*n))
  let j ← named join
  let r ← named ref
  return balance (fun i => mkApp r (lit (readWords buf (8*(w*i)) w)))
    (fun _ m a b => mkApp3 j (lit m) a b) 0 n

/-- The form `fun send stride => …`, over the same file. It serves only for comparison. `rfl`
relates it to `Wire.eval`. -/
elab "rawWireFn% " file:str key:num count:num splice:ident : term => do
  let w := key.getNat
  let n := count.getNat
  unless 0 < w && 0 < n && w*n ≤ maxWords do throwError "unsupported wire shape"
  let buf ← load file.getString (8*(w*n))
  let s ← named splice
  let nat := mkConst ``Nat
  let mul := mkConst ``Nat.mul
  let body := balance (fun i => mkApp (.bvar 1) (lit (readWords buf (8*(w*i)) w)))
    (fun _ m a b => mkApp3 s (mkApp2 mul (.bvar 0) (lit m)) a b) 0 n
  return .lam `send (.forallE `i nat nat .default) (.lam `stride nat body .default) .default

/-! ## Read-back for the outside comparison -/

/-- The stored value must be one bare literal. -/
elab "#observeNat " id:ident words:num file:str : command => do
  let c ← getConstInfoDefn id.getId
  unless c.type.isConstOf ``Nat do throwError "expected Nat"
  let .lit (.natVal x) := c.value | throwError "expected a bare literal"
  let n := words.getNat
  unless 0 < n && n ≤ maxWords && x < 1 <<< (64*n) do throwError "value too wide"
  IO.FS.writeBinFile file.getString (writeWords ByteArray.empty x n)

partial def describe (out : String) : Expr → String
  | .app f a => (describe ((describe (out.push '(') f).push ' ') a).push ')'
  | .lam _ t v .default => describe ((describe (out.push 'L') t).push ':') v
  | .forallE _ t v .default => describe ((describe (out.push 'P') t).push ':') v
  | .const n [] => out ++ n.toString
  | .lit (.natVal n) => out ++ toString n
  | .bvar i => out ++ "$" ++ toString i
  | _ => out.push '?'

/-- Type and value of one constant, for an independent parser. -/
elab "#observeTree " id:ident file:str : command => do
  let c ← getConstInfoDefn id.getId
  IO.FS.writeFile file.getString (describe "" c.type ++ "\n" ++ describe "" c.value ++ "\n")

end RouteIO
