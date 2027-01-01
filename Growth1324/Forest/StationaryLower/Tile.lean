module

public import Growth1324.Forest.StationaryLower.Read
public import Growth1324.Forest.ReflectedEdge

@[expose] public section

/-! # Complete expansions as fixed-length blocks -/

noncomputable section
namespace Growth1324.Forest.StationaryLower
open RowLaw

structure Tile (t : ℕ) where
  letters : Bundle.Letters
  legal : Bundle.LegalExpansion letters
  counts : ∀ i s, (Bundle.row (view i) letters).count s = t

variable {t : ℕ}

def Tile.ofPair (z : Bundle.Triple) (h : ReflectedEdge.LegalPair t z) : Tile t where
  letters := Bundle.expand z h.1
  legal := h.expansion
  counts := by
    intro i s
    obtain ⟨l,r,_⟩ := Bundle.expand_rows_eq h.1
    fin_cases i
    · change (Bundle.row Bundle.left _).count s = t
      rw [l]
      cases s
      · exact h.1.2.1.1.symm.trans h.2.2.1
      · exact h.2.2.1
    · change (Bundle.row Bundle.right _).count s = t
      rw [r]
      cases s
      · exact h.1.2.2.1.symm.trans h.2.2.2
      · exact h.2.2.2

def signs (m : ℕ) (u : Trace.Bits) : Word 2 m :=
  fun j ↦ if u[j.val]? = some true then 0 else 1

theorem signs_bits (y : W 2) (m : ℕ) : signs m (bits y m) = pref m y := by
  funext j
  have e : (bits y m)[j.val]? = some (decide (y j.val = 0)) := by
    rw [List.getElem?_eq_getElem (by simp [bits])]
    simp [bits]
  simp only [signs, e, pref]
  generalize y j.val = a
  fin_cases a <;> rfl

namespace Tile
variable (u : Tile t)

def track (i : Fin 2) : Trace.Bits := Bundle.row (view i) u.letters

theorem track_length (i : Fin 2) : (u.track i).length = 2*t := by
  rw [track, Cuts.binary_length, u.counts, u.counts, two_mul]

theorem length : u.letters.length = 4*t := by
  have e (w : Bundle.Letters) : w.length =
      (Bundle.row Bundle.left w).length + (Bundle.row Bundle.right w).length := by
    induction w with
    | nil => rfl
    | cons z w ih =>
      unfold Bundle.row at *
      cases z <;> simp [Bundle.left, Bundle.right, List.filterMap_cons, ih] <;> omega
  change u.letters.length = _
  rw [e]
  change (u.track 0).length + (u.track 1).length = _
  rw [track_length, track_length]
  omega

def block : Word 4 (4*t) := fun j ↦
  encode (u.letters.get ⟨j.val, by rw [u.length]; exact j.isLt⟩)

theorem read_block (x : W 4) : read (prepend u.block x) (4*t) = u.letters := by
  apply List.ext_getElem
  · rw [read_length, length]
  intro j _ _
  simp [read, prepend, block, decode_encode]

theorem visits (i : Fin 2) (x : W 4) : rank i (prepend u.block x) (4*t) = 2*t := by
  rw [read_rank, read_block]
  exact u.track_length i

theorem stream_block (i : Fin 2) (x : W 4) :
    stream i (prepend u.block x) = prepend (signs (2*t) (u.track i)) (stream i x) := by
  let y := prepend u.block x
  have head : pref (2*t) (stream i y) = signs (2*t) (u.track i) := by
    have e := read_row i (prepend u.block x) (4*t)
    rw [read_block, visits] at e
    rw [track, e, signs_bits]
  have tail : shift (2*t) (stream i y) = stream i x := by
    unfold y
    rw [← u.visits i x, ← stream_shift, shift_prepend]
  funext j
  change stream i y j = prepend (signs (2*t) (u.track i)) (stream i x) j
  by_cases hj : j < 2*t
  · rw [prepend, dite_eq_left hj]
    exact congrFun head ⟨j,hj⟩
  · rw [prepend, dite_eq_right hj]
    have e := congrFun tail (j-2*t)
    rw [shift, Nat.add_sub_of_le (by omega : 2*t ≤ j)] at e
    exact e

theorem ofPair_project (z : Bundle.Triple) (h : ReflectedEdge.LegalPair t z) :
    Bundle.project (ofPair z h).letters = z := (Bundle.expand_spec h.1).2

theorem recover {v : Tile t} (e : u.block = v.block) : u.letters = v.letters := by
  rw [← u.read_block default, ← v.read_block default, e]

end Tile

end Growth1324.Forest.StationaryLower
