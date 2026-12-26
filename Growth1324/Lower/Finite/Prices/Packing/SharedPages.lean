module

/-! # A triangular reader with shared row pages

The page at position i ends with the tag i+1 after its last field.
Whole pairs have one owner, with the higher index first. Dangling
rows end at a whole completion. A consumer may cache an
expanded rectangular view but must check every field against the
producer, including transposed aliases.
-/
@[expose] public section
namespace Domino.Matched

def every (n : Nat) (f : Nat → Bool) := (List.range n).all f

def force {α : Type} (n : Nat) (f : Nat → α) :=
  Nat.casesOn (motive := fun _ ↦ α) n (f 0) fun k ↦ f k.succ

def field (z w j : Nat) := Nat.land (Nat.shiftRight z (w*j)) (2^w-1)

def decode (v : Nat) := Nat.shiftLeft (2^37 + field v 37 0) (Nat.shiftRight v 37)

structure Axes where
  w : Nat
  h : Nat
  num : Nat
  den : Nat
  key : Nat → List Nat
  route : Nat → Nat
  len : Nat → Nat
  reach : Nat → Nat

namespace Axes
variable (a : Axes)

def size (i : Nat) := (a.key i).length
def root (i : Nat) := (a.key i).getLast?.getD 0
def span (i : Nat) := if i < a.w then a.w else a.len i
def addr (i t k : Nat) := field (a.route i) 8 (15*t+k)
def prev (i : Nat) := a.addr i 0 (a.size i-1)

def part (xs : List Nat) (l r : Nat) :=
  ((xs.take r).drop l).zipWith min (List.range' 1 (r-l))

def row (i : Nat) :=
  let xs := a.key i
  let m := a.size i
  let n := a.len i
  m ≤ 14 && xs == part xs 0 m && (i == 0) == xs.isEmpty &&
    0 < n && n ≤ a.w && n ≤ a.reach i && a.reach i ≤ a.span i &&
    (if i < a.w then n == i+1 && a.root i == m
     else a.root i < m && ((a.key (n-1)).take m == xs)) &&
    every (m+1) fun k ↦
      let p := a.addr i 0 k
      let y := a.addr i 1 k
      p < a.h && a.key p == xs.take k && a.reach i ≤ a.reach p &&
      y < a.w && a.key y == part xs (max k (m-a.root i)) m &&
      (i ≥ a.w ||
        let s := a.addr i 2 k
        let q := a.addr i 3 k
        let v := (xs[k-1]?).getD 0
        s ≤ i && q ≤ i && a.key s == part xs k m && a.key q == part xs (k-v) k)

def layout :=
  0 < a.w && a.w ≤ a.h && a.h ≤ 256 && every a.h fun i ↦
    a.row i && every i fun j ↦ a.key i != a.key j

def read (pages : List Nat) (i j : Nat) :=
  decode (field (pages[max i j]?.getD 0) 42 (min i j))

def owns (pages : List Nat) :=
  pages.length == a.h && every a.h fun i ↦
    Nat.shiftRight (pages[i]?.getD 0) (42*a.len i) == i+1

abbrev View := Nat → Nat

def value (cache : View) (i j : Nat) := field (cache i) 65 j

def mirrors (pages : List Nat) (cache : View) :=
  every a.h fun i ↦ every (a.span i) fun j ↦
    value cache i j == read pages i j

/-- Each mirrored field equals the page read at the larger index even when the
opposite orientation supplies the word. -/
theorem lookup {pages : List Nat} {cache : View} (ok : a.mirrors pages cache = true)
    {i j : Nat} (hi : i < a.h) (hj : j < a.span i) :
    value cache i j = read pages i j := by
  simp [mirrors,every] at ok
  exact ok i hi j hj

theorem owner {pages : List Nat} (ok : a.owns pages = true) {i : Nat} (hi : i < a.h) :
    i < pages.length ∧ Nat.shiftRight (pages[i]?.getD 0) (42*a.len i) = i+1 := by
  simp [owns,every] at ok
  exact ⟨ok.1.symm ▸ hi,ok.2 i hi⟩

def K : Nat := 2^33
def S : Nat := 2^37
def guard : Nat := 2^191

/-- Numerical side conditions for lengths at most fourteen. The geometric
first-moment tail starts at degree 129. -/
def parameters :=
  0 < a.den && 11*a.den < a.num && 64*a.den*3 ≤ 9*2*a.num &&
    2^56*393*2^129 < 3^129 && 129 < K &&
    225*2^130 < 2^139 && 225*2^130*a.den*K < guard &&
    a.num*S*(K+1)*2^65 < guard

def sandwich (v z : Nat) :=
  let lhs := a.num*S*v
  let rhs := a.den*z
  Nat.ble lhs rhs && Nat.ble (K*rhs) ((K+1)*lhs)

def origin (r : Nat) :=
  S ≤ r && 2*r*a.den < a.num*S && a.sandwich (r-S) (r*r)

def setup (pages : List Nat) (cache : View) :=
  a.parameters && a.layout && a.owns pages && a.mirrors pages cache &&
  a.origin (value cache 0 0)

def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => Nat.add (sum f k) (f k)

def blocks (f : Nat → Nat) (w n : Nat) :=
  sum (fun k ↦ Nat.shiftLeft (f k) (k*w)) n

abbrev Matrix := Nat → Nat → Nat

def delta (v : Matrix) (i j : Nat) :=
  if i == 0 then v i j else Nat.sub (v i j) (v (a.prev i) j)

def positive (v : Matrix) :=
  every (a.h-1) fun k ↦ force (k+1) fun i ↦
    every (a.reach i) fun j ↦ Nat.ble (v (a.prev i) j) (v i j)

def x (v : Matrix) (w i j : Nat) :=
  blocks (fun k ↦ force (a.addr i 0 k) fun p ↦ a.delta v p j) w (a.size i+1)

def y (v : Matrix) (w i j : Nat) :=
  blocks (fun k ↦ force (a.addr i 1 (a.size i-k)) fun q ↦ v q j) w (a.size i+1)

def term (v : Matrix) (i j k : Nat) :=
  let l := force (a.addr j 2 k) (a.x v 139 i)
  let r := force (a.addr j 3 k) (a.y v 139 i)
  Nat.mul l r

def simple (v : Matrix) (i j : Nat) :=
  a.sandwich (a.delta v i j) (field (sum (a.term v i j) (a.size j+1)) 139 (a.size i))

/-- Compute one boundary contraction across all partners. `parallel` combines both orientations.
The empty column occurs once. -/
def edge (v : Matrix) (i : Nat) (left : Bool) :=
  let n := a.len i
  sum (fun k ↦
    let x := a.delta v (a.addr i 0 k)
    let y := v (a.addr i 1 k)
    if left then blocks x 192 n * y 0 else blocks y 192 n * x 0) (a.size i+1)

def interior (v : Matrix) (i j : Nat) :=
  sum (fun l ↦
    let k := l+1
    if a.addr j 3 k == 0 then field (a.edge v i true) 192 (a.addr j 2 k)
    else field (a.term v i j k) 139 (a.size i)) (a.size j-1)

def parallel (v : Matrix) (i : Nat) :=
  let n := a.len i
  let u := a.edge v i true
  let t := a.edge v i false
  let rhs := (u + (t - field t 192 0) + blocks (a.interior v i) 192 n) * a.den
  let lhs := blocks (a.delta v i) 192 n * (a.num*S)
  let g := guard*((2^(192*n)-1)/(2^192-1))
  Nat.beq (Nat.land (rhs+g-lhs) g) g &&
    Nat.beq (Nat.land ((K+1)*lhs+g-K*rhs) g) g

def rows (cache : View) (vector : Bool) :=
  let v := value cache
  a.positive v && every (a.h-1) fun l ↦ force (l+1) fun i ↦
    if vector then a.parallel v i else every (a.len i) (a.simple v i)

/-- The dual reference has two independent 128-bit endpoint rectangles.
Self terms are masked before the middle digit is extracted. -/
def masked (v : Matrix) (i j k : Nat) :=
  let d := 2^(272*a.size i)
  let l := force (a.addr j 2 k) (a.x v 272 i)
  let r := force (a.addr j 3 k) (a.y v 272 i)
  Nat.mul (if k == 0 then l%d else l)
    (if a.root i == a.size i && k == a.size j then r%d else r)

def round (v : Matrix) (up : Bool) (i j : Nat) :=
  let r := v 0 0
  let full := a.root i == a.size i
  let prev := v (a.prev i) j
  let t := field (sum (a.masked v i j) (a.size j+1)) 272 (a.size i)
  let z := if full then t+r*prev else t
  let b := a.num*10^24/a.den - (if full then 2 else 1)*r
  Nat.beq (v i j) (prev + (if up then z+b-1 else z)/b)

def dual (data : View) :=
  let v := fun i j ↦ field (data i) 128 j
  let r := v 0 0
  let u := v a.h 0
  let g := a.num*10^24/a.den
  a.num*10^24 == g*a.den && 10^24 ≤ r && r ≤ u && 2*u < g &&
    g*(r-10^24) ≤ r*r && u*u ≤ g*(u-10^24) &&
    [false,true].all fun up ↦
      let m := fun i j ↦ v (if up then i+a.h else i) j
      every a.w (fun j ↦ Nat.beq (m 0 j) (m j 0)) &&
      every (a.h-1) fun k ↦ force (k+1) fun i ↦ every a.w (a.round m up i)

/-- Extract a checked ordinary cell from complete row coverage. -/
theorem covers {cache : View} (ok : a.rows cache false = true)
    {i j : Nat} (hi : 0 < i) (hh : i < a.h) (hj : j < a.len i) :
    a.simple (value cache) i j = true := by
  cases i with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ k =>
    simp [rows,every,force] at ok
    exact ok.2 k (by omega) j hj

/-- A consumer can use an independently expanded cache for a page set
only when both views agree throughout the checked domain. -/
theorem agree {pages : List Nat} {v w : View} (hv : a.mirrors pages v = true)
    (hw : a.mirrors pages w = true) {i j : Nat} (hi : i < a.h) (hj : j < a.span i) :
    value v i j = value w i j :=
  (a.lookup hv hi hj).trans (a.lookup hw hi hj).symm

end Axes
end Domino.Matched
