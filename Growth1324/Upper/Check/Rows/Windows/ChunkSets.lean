import Growth1324.Upper.Check.Rows.Decode.LocalRows

/-! The part of the record files that one window of 1024 rows reads.

A window names the chunks that its rows read and nothing else. `ChunkTree` finds a chunk by its number,
and a number that is not in the tree gives 0. `sameChunks` compares the named chunks with those of a
complete set of files. If they agree, every statement about the rows of the window carries over.

`run` tests consecutive rows, and `Upto` joins such tests end to end, so no row can be left out. -/
namespace Growth1324.Upper.Check.Rows.Windows
open Decode
open P9Leaf (force each)

/-- Chunks by number in a binary tree. Numbers at or below the pivot are on the left. -/
inductive ChunkTree where
  | none
  | one (number word : Nat)
  | fork (pivot : Nat) (low high : ChunkTree)

/-- The chunk functions of the eight files that hold records of rows. -/
structure RecordChunks where
  edge : Nat → Nat
  gauge : Nat → Nat
  start : Nat → Nat
  out : Nat → Nat
  cstart : Nat → Nat
  copy : Nat → Nat
  label : Nat → Nat
  labc : Nat → Nat

noncomputable section

/-- Chunk `k` of the tree. A leaf compares the number, so a wrong pivot gives 0 and never another chunk. -/
def ChunkTree.get (t : ChunkTree) (k : Nat) : Nat :=
  force k (ChunkTree.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun number word k => cond (Nat.beq k number) word 0)
    (fun pivot _ _ low high k => cond (Nat.ble k pivot) (low k) (high k)) t)

/-- Entry `i` of a list of lists, empty past the end. -/
def pick (xs : List (List Nat)) : Nat → List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun x _ f i => Nat.rec (motive := fun _ => List Nat) x (fun j _ => f j) i) xs

/-- All numbers of a list pass `p`. -/
def overAll (p : Nat → Bool) (xs : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ r => and (force x p) r) xs

/-- An empty file with the size of the coefficient file. No test of a row reads the coefficients
from here: the tests use the tables of `TierTables`. -/
def noCoefficients : File := ⟨43196,1024,fun _ => 0⟩

/-- Record files with the counts and chunk sizes of the layout and the given chunks. -/
def filesOf (s : RecordChunks) : Files where
  edge := ⟨392348,256,s.edge⟩
  gauge := ⟨392348,1024,s.gauge⟩
  start := ⟨392349,2048,s.start⟩
  out := ⟨1043642,64,s.out⟩
  cstart := ⟨392349,2048,s.cstart⟩
  copy := ⟨74685,64,s.copy⟩
  label := ⟨6918,64,s.label⟩
  labc := ⟨6919,2048,s.labc⟩
  maps := noCoefficients

/-- The listed chunks of the eight record files are equal numbers. -/
def sameChunks (F G : Files) (xss : List (List Nat)) : Bool :=
  each (fun i => overAll (fun k => Nat.beq ((part F i).chunk k) ((part G i).chunk k)) (pick xss i)) 8

/-- The `n` consecutive numbers from `a` on pass `p`. -/
def run (p : Nat → Bool) (a n : Nat) : Bool := each (fun j => force (Nat.add a j) p) n
end

/-- `overAll` tests every member of the list. -/
theorem overAll_iff {p : Nat → Bool} : ∀ {xs : List Nat},
    overAll p xs = true ↔ ∀ x ∈ xs, p x = true
  | [] => ⟨fun _ _ h => absurd h List.not_mem_nil,fun _ => rfl⟩
  | x :: xs => by
      change (force x p && overAll p xs) = true ↔ _
      rw [Bool.and_eq_true,force_eq,overAll_iff (xs := xs),List.forall_mem_cons]

/-- `pick` gives the empty list past the end. -/
theorem pick_nil : ∀ {xs : List (List Nat)} {i : Nat}, xs.length ≤ i → pick xs i = []
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: xs, _+1, h => pick_nil (xs := xs) (Nat.le_of_succ_le_succ h)

/-- The record counts and chunk sizes of `F` are those of the layout. -/
structure Sized (F : Files) : Prop where
  n : ∀ i, (part F i).n = (part (filesOf ⟨F.edge.chunk,F.gauge.chunk,F.start.chunk,F.out.chunk,
    F.cstart.chunk,F.copy.chunk,F.label.chunk,F.labc.chunk⟩) i).n
  per : ∀ i, (part F i).per = (part (filesOf ⟨F.edge.chunk,F.gauge.chunk,F.start.chunk,F.out.chunk,
    F.cstart.chunk,F.copy.chunk,F.label.chunk,F.labc.chunk⟩) i).per

/-- **Equal chunks and equal sizes** give the relation under which a window's tests carry over to `F`. -/
theorem shares_of {F : Files} {s : RecordChunks} {xss : List (List Nat)} (z : Sized F)
    (short : xss.length ≤ 8) (e : sameChunks F (filesOf s) xss = true) :
    Shares F (filesOf s) (pick xss) where
  n := fun i => (z.n i).trans (match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl)
  per := fun i => (z.per i).trans (match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl)
  chunk := fun i k hk => by
    by_cases hi : i < 8
    · exact Nat.eq_of_beq_eq_true (overAll_iff.mp (each_iff.mp e i hi) k hk)
    · rw [pick_nil (Nat.le_trans short (Nat.le_of_not_lt hi))] at hk
      exact absurd hk List.not_mem_nil

/-- Every number from `a` to `a+n-1` passes `p`. -/
def Upto (p : Nat → Bool) (a n : Nat) : Prop := ∀ b, a ≤ b → b < a+n → p b = true

/-- Nothing is tested yet. -/
theorem Upto.nil {p : Nat → Bool} {a : Nat} : Upto p a 0 := by
  intro b lo hi
  omega

/-- The next `k` numbers follow without a gap. -/
theorem Upto.add {p : Nat → Bool} {a n k : Nat} (h : Upto p a n) (r : run p (a+n) k = true) :
    Upto p a (n+k) := by
  intro b lo hi
  by_cases g : b < a+n
  · exact h b lo g
  · have t : force (Nat.add (a+n) (b-(a+n))) p = true := each_iff.mp r (b-(a+n)) (by omega)
    have e : Nat.add (a+n) (b-(a+n)) = b := by
      change a+n+(b-(a+n)) = b
      omega
    rw [force_eq,e] at t
    exact t

end Growth1324.Upper.Check.Rows.Windows
