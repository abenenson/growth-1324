module

public import Growth1324.Lower.Finite.Copies.Stored.FirstPage

/-! # Stored words of copies, joined in the order of their keys

The rows of all copies lie in words of up to 512 rows. A `Rope` puts the words in order. Each fork stores how many
rows are on its left, so row `i` is found in a few comparisons.

A word is tested by one pass (`pageTest`), between its own first and last key. Two ropes join when the last key of
the left one is below the first key of the right one. That one comparison keeps all labels distinct. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.Ticks

inductive Rope where
  | page (word : ℕ)
  | fork (left : ℕ) (a b : Rope)

namespace Rope

def cell : Rope → ℕ → Cell
  | page w, i => cellAt w i
  | fork m a b, i => bif Nat.blt i m then a.cell i else b.cell (i-m)

/-- Exactly `n` rows fill the rope. Each left part has as many rows as its fork says, the last row of each word is
not zero, and no bit comes after it. -/
def exact : Rope → ℕ → Bool
  | page w, n => Nat.beq (w >>> (256*n)) 0 && Nat.blt 0 (w >>> (256*(n-1)))
  | fork m a b, n => Nat.blt m n && (a.exact m && b.exact (n-m))

theorem cell_left (m : ℕ) (a b : Rope) {i : ℕ} (h : i < m) : (fork m a b).cell i = a.cell i := by
  rw [cell,Nat.blt_eq.mpr h,Bool.cond_true]

theorem cell_right (m : ℕ) (a b : Rope) (i : ℕ) : (fork m a b).cell (m+i) = b.cell i := by
  rw [cell,Bool.eq_false_iff.mpr fun e ↦ absurd (Nat.blt_eq.mp e) (by omega),Bool.cond_false,
    Nat.add_sub_cancel_left]

section Join
variable {S lo hi : ℕ} {F : Frame} {a b : Rope} {m k n u v v' w : ℕ}

theorem join (l : RangeLaw S lo hi F a.cell 0 m u v) (r : RangeLaw S lo hi F b.cell 0 k v' w)
    (gap : v ≤ v') (size : m+k = n) : RangeLaw S lo hi F (fork m a b).cell 0 n u w := by
  subst size
  exact (l.congr (b := 0) fun i h ↦ by rw [Nat.zero_add]; exact cell_left m a b h).join
    (r.congr (b := 0+m) fun i _ ↦ by rw [Nat.zero_add,Nat.zero_add]; exact cell_right m a b i) gap

end Join
end Rope

namespace Full
open Ticks.Real (frame)

/-- The first key of a word. -/
def first (w : ℕ) : ℕ := (cellAt w 0).key

/-- One more than the key of the last of `n` rows. -/
def next (w n : ℕ) : ℕ := (cellAt w (n-1)).key+1

/-- The row test on a whole word, at the real constants. -/
noncomputable def pageTest (w n : ℕ) : Bool :=
  pageOk (10^16) 11125177934813463 11267831542479283 frame w (next w n) n 0 (first w)

/-- The first `n` rows of a rope pass, with keys from `u` on and below `v`. -/
abbrev Law (t : Rope) (n u v : ℕ) : Prop :=
  RangeLaw (10^16) 11125177934813463 11267831542479283 frame t.cell 0 n u v

theorem page_law {w n : ℕ} (h : pageTest w n = true) : Law (.page w) n (first w) (next w n) :=
  RangeLaw.of_page h

/-- Four words of 512 rows. -/
def quad (a b c d : ℕ) : Rope := .fork 1024 (.fork 512 (.page a) (.page b)) (.fork 512 (.page c) (.page d))

theorem quad_law {a b c d : ℕ} (ha : pageTest a 512 = true) (hb : pageTest b 512 = true)
    (hc : pageTest c 512 = true) (hd : pageTest d 512 = true) (ab : next a 512 ≤ first b)
    (bc : next b 512 ≤ first c) (cd : next c 512 ≤ first d) : Law (quad a b c d) 2048 (first a) (next d 512) :=
  Rope.join (Rope.join (page_law ha) (page_law hb) ab rfl) (Rope.join (page_law hc) (page_law hd) cd rfl) bc rfl

end Full
end Domino.Motif.Bind.Ticks
