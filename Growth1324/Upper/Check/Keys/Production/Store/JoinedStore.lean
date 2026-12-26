import Growth1324.Upper.Check.Keys.Production.Store.FasterRows
import Growth1324.Upper.Check.Keys.Production.Scans.CutInsideRun
import Growth1324.Upper.Check.Keys.Production.Store.AnyStore
import Growth1324.Upper.Data.Keys.Bare.Table
import Growth1324.Upper.Data.Keys.Octets.Table
import Growth1324.Upper.Data.Rows.Blocks.Table
import Growth1324.Upper.Data.Rows.Owners.Table

/-! The packet's joined store over the stored key words and the shared edge and owner records.
No row word is stored: each one is computed from its edge record and its owner. -/
namespace PriceKey
open Graph.Binding Graph.Binding.KeyPack Word22
open Tile (Run)

/-- An absent key word reads as the zero word, which no key accepts. -/
noncomputable def keyJoint : Joint :=
  partly J7.one J7.oct Growth1324.Upper.Data.Decode.Edges.file
    Growth1324.Upper.Data.Decode.Owners.file 392348

/-- The same store with the cheaper row word. -/
noncomputable def keyQuick : Joint :=
  quickly J7.one J7.oct Growth1324.Upper.Data.Decode.Edges.file
    Growth1324.Upper.Data.Decode.Owners.file 392348

theorem key_quick : keyJoint = keyQuick := (quickly_eq _ _ _ _ _).symm

/-- No label is marked. -/
def noMark : Nat → Bool := fun _ => false

/-- The scan accepts one piece with its owner count. -/
def PieceOK (y : Piece) : Prop := joinScan keyJoint noMark y.start y.plan = some y.own

/-! ### Entries of the list `J7.pieces` -/

/-- Entry `k` of the list `J7.pieces`. -/
noncomputable def pieceAt (k : Nat) : Piece := J7.pieces.getD k ⟨0,[],0⟩

theorem all_at (h : ∀ k, k < 128 → PieceOK (pieceAt k)) : ∀ y, y ∈ J7.pieces → PieceOK y := by
  intro y hy
  obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp hy
  have t := h k (piece_count ▸ hk)
  rw [pieceAt,List.getD_eq_getElem _ _ hk,e] at t
  exact t

def sameRuns : List Run → List Run → Bool
  | [], [] => true
  | r::rs, s::ss => Nat.beq r.ones s.ones && (Nat.beq r.octs s.octs && sameRuns rs ss)
  | _, _ => false

theorem same_runs : ∀ {p q : List Run}, sameRuns p q = true → p = q
  | [], [], _ => rfl
  | [], _::_, h => absurd h Bool.false_ne_true
  | _::_, [], h => absurd h Bool.false_ne_true
  | ⟨m,x⟩::rs, ⟨n,y⟩::ss, h => by
    obtain ⟨a,h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨b,h⟩ := Bool.and_eq_true_iff.mp h
    have a : m = n := Nat.eq_of_beq_eq_true a
    have b : x = y := Nat.eq_of_beq_eq_true b
    rw [a,b,same_runs h]

variable {k a c n : Nat} {p : List Run}

/-- A verdict on the written plan is a verdict on the entry. -/
theorem piece_same (s : Nat.beq (pieceAt k).start a = true)
    (e : sameRuns (pieceAt k).plan p = true) (o : Nat.beq (pieceAt k).own c = true)
    (h : joinScan keyJoint noMark a p = some c) : PieceOK (pieceAt k) := by
  unfold PieceOK
  rw [Nat.eq_of_beq_eq_true s,same_runs e,Nat.eq_of_beq_eq_true o]
  exact h

/-- The same for a verdict on all runs of the entry. -/
theorem piece_take (s : Nat.beq (pieceAt k).start a = true)
    (l : Nat.ble (pieceAt k).plan.length n = true) (o : Nat.beq (pieceAt k).own c = true)
    (h : joinScan keyJoint noMark a ((pieceAt k).plan.take n) = some c) : PieceOK (pieceAt k) := by
  rw [List.take_of_length_le (Nat.le_of_ble_eq_true l)] at h
  unfold PieceOK
  rw [Nat.eq_of_beq_eq_true s,Nat.eq_of_beq_eq_true o]
  exact h

/-- A cut between two runs of a list that is not written out. -/
theorem cut_take (a : Nat) (p : List Run) (i n : Nat) :
    Cut a (p.take i) ((p.drop i).take n) (p.take (i+n)) := by
  rw [List.take_add]
  exact cut_append a _ _

/-! ### Presence, before any row word is computed -/

/-- The first `c` chunks of a tree of height `h` are stored. A chunk of zeros counts as absent. -/
def chunksHere (T : PayTab.Tab Nat) (h c : Nat) : Bool :=
  (List.range c).all fun k => !Nat.beq (T.get 0 h k) 0

theorem edges_here : chunksHere Growth1324.Upper.Data.Decode.Edges.tree 11 1533 = true := by
  decide +kernel

theorem owners_here : chunksHere Growth1324.Upper.Data.Decode.Owners.tree 8 192 = true := by
  decide +kernel

/-- An absent chunk is seen: the edge file has no chunk 1533 and the owner file no chunk 192. -/
theorem chunks_end : chunksHere Growth1324.Upper.Data.Decode.Edges.tree 11 1534 = false ∧
    chunksHere Growth1324.Upper.Data.Decode.Owners.tree 8 193 = false := by
  decide +kernel

end PriceKey
