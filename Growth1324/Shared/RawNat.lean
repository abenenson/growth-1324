module
prelude
public import Init
public meta import Lean.Elab.Command
public meta import Lean.Elab.Term

/-! # Natural numbers from byte files

`rawNat% "path" words` is the natural number stored in a file of `words` little-endian 64-bit words, and
`rawSlice% "path" total start words` the one in `words` words of a larger file. The term is one bare literal. Nothing here
is trusted: the kernel sees only the literal, and the size test gives an earlier error message. Import this file only by a
private `meta import`, from a library that loads its plugin. -/

public meta section
open Lean

namespace Growth1324.Shared.RawNat

/-- One mebibyte per literal. -/
def maxWords : Nat := 2^17

/-- `n` little-endian 64-bit words from byte `pos`, split at the middle. `n` need not be a power of two. -/
partial def readWords (buf : ByteArray) (pos n : Nat) : Nat :=
  if n == 0 then 0
  else if n == 1 then (buf.extract pos (pos+8)).toUInt64LE!.toNat
  else
    let m := n / 2
    readWords buf pos m + (readWords buf (pos+8*m) (n-m) <<< (64*m))

/-- Append the low n little-endian 64-bit words of x to acc. Reading them back recovers x if x < 2^(64*n). -/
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

/-- The bytes of a file of exactly the given size. -/
def load (path : String) (size : Nat) : IO ByteArray := do
  let buf ← IO.FS.readBinFile path
  unless buf.size == size do
    throw <| IO.userError s!"{path}: {buf.size} bytes, expected {size}"
  return buf

/-- One joined literal of `words` words. -/
elab "rawNat% " file:str words:num : term => do
  let n := words.getNat
  unless 0 < n && n ≤ maxWords do throwError "unsupported literal length {n}"
  let buf ← load file.getString (8*n)
  return .lit (.natVal (readWords buf 0 n))

/-- One literal of `words` words, from word `start` of a file of `total` words. The size of the whole file is tested, and
the slice has to lie inside it. -/
elab "rawSlice% " file:str total:num start:num words:num : term => do
  let t := total.getNat
  let a := start.getNat
  let n := words.getNat
  unless 0 < n && n ≤ maxWords do throwError "unsupported literal length {n}"
  unless t ≤ maxWords do throwError "{file.getString}: a file of {t} words, at most {maxWords} allowed"
  unless a + n ≤ t do throwError "{file.getString}: words {a} to {a+n} of {t}"
  let buf ← load file.getString (8*t)
  return .lit (.natVal (readWords buf (8*a) n))

/-- Writes the value of a constant back to a file, for a comparison outside Lean. It must be one bare literal. -/
elab "#observeNat " id:ident words:num file:str : command => do
  let c ← getConstInfoDefn id.getId
  unless c.type.isConstOf ``Nat do throwError "expected Nat"
  let .lit (.natVal x) := c.value | throwError "expected a bare literal"
  let n := words.getNat
  unless 0 < n && n ≤ maxWords && x < 1 <<< (64*n) do throwError "value too wide"
  IO.FS.writeBinFile file.getString (writeWords ByteArray.empty x n)

end Growth1324.Shared.RawNat
