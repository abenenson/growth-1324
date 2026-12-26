import Growth1324.Upper.Check.Rows.Copies.Shared.BlockTest
import Growth1324.Upper.Check.Production.CoefficientFile
import Growth1324.Upper.Check.Rows.Dense.PackedStoreTest

/-! The copy test for a range of blocks. The two masks of an edge record
must be bytes, and a block without a copy bit ends there. Presence is asked for before any
arithmetic, as in `asked`. -/
namespace SharedRead
open P9Leaf Decode
noncomputable section

/-- Block `b`. The edge record is not reduced to a numeral of its own: all of them agree in
their low 32 bits, and the kernel would then look them up one by one. -/
def sure (F : Files) (ks : Nat → List Nat) (c : List Nat) (o l top k u b : Nat) : Bool :=
  force b fun b => and (has F ks 0 b)
    (and (and (Nat.blt (useE (edge F b)) 256) (Nat.blt (uscE (edge F b)) 256))
      (force (copyE (edge F b)) fun m => cond (Nat.beq m 0) true
        (each (fun s => cond (used m s)
          (and (and (hasOut F ks b s) (hasCopy F ks b s))
            (light c o l top k u (outW F b s) (copyR F b s))) true) 8)))

/-- Blocks `a` to `a+n-1`. -/
def run (F : Files) (ks : Nat → List Nat) (a n : Nat) : Bool :=
  withConstants F fun c o l top k u => each (fun j => sure F ks c o l top k u (Nat.add a j)) n

/-- Blocks `a` to `a+64*n-1`, in short loops. One long loop costs the kernel far more. -/
def runs (F : Files) (ks : Nat → List Nat) (a n : Nat) : Bool :=
  withConstants F fun c o l top k u => each (fun q => force (Nat.add a (Nat.mul 64 q)) fun a =>
    each (fun j => sure F ks c o l top k u (Nat.add a j)) 64) n

/-! ### Constants by name -/

/-- Files that hold the coefficient file and nothing else. -/
def onlyMaps : Files :=
  let z : File := ⟨0,1,fun _ => 0⟩
  ⟨z,z,z,z,z,z,z,z,PacketJoin.mapsFile⟩

def columnsW : List Nat :=
  (List.range 10).map (columnM (Nat.shiftRight (PacketJoin.mapsFile.chunk 41) 9728))
def offset : Nat := join 320 (fun _ => mid) 40
def lifted : Nat := join 320 (fun _ => Nat.pow 2 319) 79
def vectorW : Nat := Decode.join 64 (embed onlyMaps 32112) 26

theorem embed_same {F G : Files} (h : F.maps = G.maps) (a : Nat) : embed F a = embed G a := by
  funext j
  unfold embed mapU
  rw [h]

/-- What both loops show. -/
def Good (F : Files) (ks : Nat → List Nat) (a n : Nat) : Prop := ∀ i, i < n →
  sure F ks columnsW offset lifted (Nat.pow 2 12799) (Nat.pow 2 12561) vectorW (a+i) = true

theorem constants_eq {F : Files} (hF : F.maps = PacketJoin.mapsFile)
    (f : List Nat → Nat → Nat → Nat → Nat → Nat → Bool) : withConstants F f =
      f columnsW offset lifted (Nat.pow 2 12799) (Nat.pow 2 12561) vectorW := by
  have e : embed F 32112 = embed onlyMaps 32112 := embed_same (G := onlyMaps) hF 32112
  unfold withConstants
  rw [P9Leaf.force_eq, P9Leaf.force_eq, P9Leaf.force_eq, P9Leaf.force_eq, P9Leaf.force_eq,
    P9Leaf.force_eq, listed_eq, hF, e]
  rfl

theorem run_good {F : Files} {ks : Nat → List Nat} (hF : F.maps = PacketJoin.mapsFile) {a n : Nat}
    (h : run F ks a n = true) : Good F ks a n := by
  unfold run at h
  rw [constants_eq hF, P9Leaf.each_iff] at h
  exact h

theorem runs_good {F : Files} {ks : Nat → List Nat} (hF : F.maps = PacketJoin.mapsFile) {a n : Nat}
    (h : runs F ks a n = true) : Good F ks a (64*n) := by
  unfold runs at h
  rw [constants_eq hF, P9Leaf.each_iff] at h
  intro i hi
  have t := h (i/64) (by omega)
  beta_reduce at t
  rw [P9Leaf.force_eq, P9Leaf.each_iff] at t
  have r := t (i%64) (Nat.mod_lt _ (by decide))
  have e : Nat.add (Nat.add a (Nat.mul 64 (i/64))) (i%64) = a+i := by
    change a+64*(i/64)+i%64 = a+i
    omega
  rw [e] at r
  exact r

/-- Two ranges in a row. -/
theorem Good.append {F : Files} {ks : Nat → List Nat} {a m n : Nat} (x : Good F ks a m)
    (y : Good F ks (a+m) n) : Good F ks a (m+n) := by
  intro i hi
  by_cases l : i < m
  · exact x i l
  · have t := y (i-m) (by omega)
    rw [show a+m+(i-m) = a+i by omega] at t
    exact t

end
end SharedRead
