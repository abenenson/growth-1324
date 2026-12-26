import Growth1324.Upper.Check.Basis.Extra.PackedTest
import Growth1324.Upper.Check.SiteWalk.Residual.CoefficientSlices
import Growth1324.Upper.Check.Contours.Close.ProductionBanks
import Growth1324.Upper.Data.Payments.Columns.Gap

/-! The rows, the basis and the walks of the packet, as the site test reads them. No table is stored
here. The features come from `Tables.phi`, the basis from a run of entries of the coefficient file,
and the walks from the stored walk table. -/

namespace ExtraSites
open ExtraShare
open P9Leaf (force each field)
open PacketJoin (mapsFile)
open _root_.Tables (phi)

noncomputable section

/-! ### Features -/

/-- The 26 features of site `i` in one word, from one shift of the part that holds them. A site that
lies across two parts takes the rest from the start of the next part. -/
def wordOf (part : ℕ → ℕ) (i : ℕ) : ℕ :=
  force (Nat.div (Nat.mul 26 i) 190650) fun p => force (Nat.mod (Nat.mul 26 i) 190650) fun q =>
    cond (Nat.ble (Nat.add q 26) 190650)
      (Nat.mod (Nat.shiftRight (part p) (Nat.mul 44 q)) (Nat.pow 2 1144))
      (Nat.add (Nat.mul (Nat.pow 2 (Nat.mul 44 (Nat.sub 190650 q))) (Nat.mod (part (Nat.succ p)) (Nat.pow 2 1144)))
        (Nat.mod (Nat.shiftRight (part p) (Nat.mul 44 q)) (Nat.pow 2 (Nat.mul 44 (Nat.sub 190650 q)))))

def word (i : ℕ) : ℕ := wordOf (phi.parts.get 0 2) i

/-- Fields 0 and 20 to 25 of a row word. -/
def fieldsOf (w : ℕ) : Row :=
  ⟨field 44 w 0,field 44 w 20,field 44 w 21,field 44 w 22,field 44 w 23,field 44 w 24,field 44 w 25⟩

def feature (i : Fin 16796) : Row := force (word i.val) fieldsOf

/-! ### Basis -/

/-- The 2688 entries of the basis table, with bias `2^63`. They start at entry 32119. -/
def basisWord : ℕ := PacketFields.slice mapsFile.chunk 32119 2688 3 12

def basisRow (b k : ℕ) : Row :=
  ⟨field 64 b (Nat.mul 7 k),field 64 b (Nat.add (Nat.mul 7 k) 1),field 64 b (Nat.add (Nat.mul 7 k) 2),
    field 64 b (Nat.add (Nat.mul 7 k) 3),field 64 b (Nat.add (Nat.mul 7 k) 4),
    field 64 b (Nat.add (Nat.mul 7 k) 5),field 64 b (Nat.add (Nat.mul 7 k) 6)⟩

/-- Column `j`: reserve `j/6` charges feature `20 + j%6`. -/
def column (b j : ℕ) : Entry :=
  ⟨Nat.div j 6,Nat.succ (Nat.mod j 6),basisRow b (Nat.mul 8 j),basisRow b (Nat.add (Nat.mul 8 j) 1),
    basisRow b (Nat.add (Nat.mul 8 j) 2),basisRow b (Nat.add (Nat.mul 8 j) 3),
    basisRow b (Nat.add (Nat.mul 8 j) 4),basisRow b (Nat.add (Nat.mul 8 j) 5),
    basisRow b (Nat.add (Nat.mul 8 j) 6),basisRow b (Nat.add (Nat.mul 8 j) 7)⟩

/-! ### Runs of sites -/

/-- The packed test at site `i`, with its stored walk. -/
def packedAt (W : Wide) (i : ℕ) : Bool :=
  force i fun i => wideSite W feature (Fin.ofNat 16796 i) (GapReal.path (Fin.ofNat 16796 i))

/-- Sites `a` to `a+n-1`. The words of the basis are made once. -/
def run (a n : ℕ) : Bool :=
  force basisWord fun b => widen (column b) fun W => each (fun k => packedAt W (Nat.add a k)) n

/-- The shared test on the same tables. -/
def sharedAt (i : ℕ) : Bool := force basisWord fun b => force i fun i =>
  site feature (column b) 48 (Fin.ofNat 16796 i) (GapReal.path (Fin.ofNat 16796 i))

end
end ExtraSites
