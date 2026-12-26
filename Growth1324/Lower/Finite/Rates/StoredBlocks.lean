module

public meta import Lean
public meta import Lean.Meta.NatTable

/-! Rate data come in blocks of 16 records of 200 bytes. A part contains at most 256
blocks, addressed by a balanced tree. The last branch beyond the data returns zero.
The elaborator proposes the numbers only. The checks are on the resulting terms. -/
open Lean

public meta section
elab "rateBlocks% " file:str count:num : term => do
  let n := count.getNat
  let bytes ← IO.FS.readBinFile file.getString
  unless 0 < n && n ≤ 256 && bytes.size == n * 3200 do
    throwError "wrong number of complete rate blocks"
  let mut words := #[]
  for j in [:n] do
    let mut w := 0
    for k in [:3200] do
      w := (w <<< 8) + bytes[3200*j+3199-k]!.toNat
    words := words.push (mkRawNatLit w)
  let ty := mkConst ``Nat
  let body ← mkNatLookupTable (.bvar 0) ty (words.push (mkRawNatLit 0))
  return mkLambda `block .default ty body
end
