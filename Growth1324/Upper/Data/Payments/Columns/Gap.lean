import Growth1324.Shared.TableCommands
import Growth1324.Upper.Check.Walks.TableTree

/-! Real tables of the free gap, read from checked bytes. A stored
free-gap row is one word of 26 fields at the stride 480 of the packed
columns. -/
noncomputable section
namespace GapReal
open PayTab

/-- A feature row is stored as one word of 26 fields at stride 43. -/
noncomputable def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, a => a % 2^43 :: unpack k (a / 2^43)
noncomputable def rowLeaf (_ a : ℕ) : Tab (List ℕ) := .leaf (unpack 26 a)
noncomputable def rowFork (_ : ℕ) (l r : Tab (List ℕ)) : Tab (List ℕ) := .node l r

/-- A walk is stored as eleven pairs, a state in 15 bits and a weight in 30. -/
noncomputable def stop (a t : ℕ) : Fin 16796 × ℤ :=
  (Fin.ofNat 16796 (a / 2^(45*t) % 2^15),Int.ofNat (a / 2^(45*t+15) % 2^30))
noncomputable def walkLeaf (i a : ℕ) : Tab (PayWalk.Walk 16796) := .leaf ⟨Fin.ofNat 16796 i,
  #v[stop a 0,stop a 1,stop a 2,stop a 3,stop a 4,stop a 5,stop a 6,stop a 7,stop a 8,stop a 9,
    stop a 10]⟩
noncomputable def walkFork (_ : ℕ) (l r : Tab (PayWalk.Walk 16796)) :
    Tab (PayWalk.Walk 16796) := .node l r

/-- The free-gap rows, with the bias `gapOffset`. -/
noncomputable def slice : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, a => a % 2^480 :: slice k (a / 2^480)
noncomputable def gapLeaf (_ a : ℕ) : Tab (List ℕ) := .leaf (slice 26 a)

noncomputable def rowT : Tab (List ℕ) :=
  rawBank% "raw/u8/rows.bin" 1 18 32768 0 32768 GapReal.rowFork GapReal.rowLeaf
noncomputable def walkT : Tab (PayWalk.Walk 16796) :=
  rawBank% "raw/u8/walks.bin" 1 8 32768 0 32768 GapReal.walkFork GapReal.walkLeaf
noncomputable def gap16T : Tab (List ℕ) :=
  rawBank% "raw/u8/gap16.bin" 1 195 16 0 16 GapReal.rowFork GapReal.gapLeaf
noncomputable def gap256T : Tab (List ℕ) :=
  rawBank% "raw/u8/gap256.bin" 1 195 256 0 256 GapReal.rowFork GapReal.gapLeaf

/-- The bodies of `PayTab.rowAt` and `PayTab.walkAt` at these tables. -/
noncomputable def row (i : Fin 16796) : List ℕ := rowT.get [] 15 i.val
noncomputable def path (i : Fin 16796) : PayWalk.Walk 16796 :=
  walkT.get ⟨i,Vector.replicate 11 (i,0)⟩ 15 i.val

/-- The sites of `gap16T`, in its order: 0, 4665, 16795 and 13 evenly spaced ones. -/
noncomputable def sites : List (Fin 16796) :=
  [0,646,1938,3230,4522,4665,5814,7106,8398,9690,10982,12274,13566,14858,16150,16795]
noncomputable def siteAt (k : ℕ) : Fin 16796 := sites.getD k 0
noncomputable def gapAt (k : ℕ) : List ℕ := gap16T.get [] 4 k

/-- The stored rows of states 0 to 255. -/
noncomputable def first (i : ℕ) : List ℕ := gap256T.get [] 8 i

/-- The stored free-gap word of column 1 over all 16,796 states, its recorded size, and the largest
entry of the first 256 states. -/
noncomputable def psi01 : ℕ := rawNat% "raw/u8/psi01.bin" 125970
noncomputable def size01 : ℕ := rawNat% "raw/u8/size01.bin" 6
noncomputable def peak01 : ℕ := rawNat% "raw/u8/peak01.bin" 6

/-- The row of the control site for a walk with one wrong cell. -/
noncomputable def redone0 : ℕ := rawNat% "raw/u8/redone.bin" 195
noncomputable def redone : List ℕ := slice 26 redone0

end GapReal
