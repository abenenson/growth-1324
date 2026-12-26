module

public import Growth1324.Lower.Finite.Prices.Cuts.CutTest

/-! # Shared cut coordinates and a single middle digit

An axis binds a profile to two arrays of indices. The reader checks
the rows and columns separately, matching each column to a row. The innermost loop uses only natural
indices and the same endpoint table for every orientation. It adds
all packed products before extracting the middle digit.
-/
@[expose] public section
namespace Domino.Checker.Direct.Chart

def base : Nat := 2^272
def cap : Nat := 2^128

def every (n : Nat) (P : Nat → Bool) := (List.range n).all P

structure Line where
  key : Code
  x : Nat → Nat
  y : Nat → Nat

structure Grid where
  height : Nat
  breadth : Nat
  row : Nat → Line
  col : Nat → Line
  axis : Nat → Nat
  data : Nat → Nat → Entry

/-- Force a computed index once before building a shared lookup. -/
def atNat {α : Type} (i : Nat) (f : Nat → α) :=
  Nat.casesOn (motive := fun _ ↦ α) i (f 0) (fun n ↦ f n.succ)

namespace Grid
variable (g : Grid)

def rowOk (a : Line) :=
  let m := a.key.length
  let z := m - width a.key m
  Nat.ble m 18 && (clip a.key 1 == a.key) &&
    every (m+1) fun k ↦
      Nat.blt (a.x k) g.height && Nat.blt (a.y k) g.height &&
      ((g.row (a.x k)).key == a.key.take k) &&
      ((g.row (a.y k)).key == part a.key (max (m-k) z) m)

def colOk (j : Nat) :=
  let b := g.col j
  let n := b.key.length
  Nat.ble n 18 && Nat.blt (g.axis j) g.height && ((g.row (g.axis j)).key == b.key) &&
    every (n+1) fun v ↦
      Nat.blt (b.x v) g.breadth && Nat.blt (b.y v) g.breadth &&
      ((g.col (b.x v)).key == part b.key v n) &&
      ((g.col (b.y v)).key == part b.key (v-width b.key v) v)

def layout :=
  Nat.blt 0 g.height && Nat.blt 0 g.breadth &&
  (g.row 0).key.isEmpty && (g.col 0).key.isEmpty &&
  every g.height (fun i ↦ ((g.row i).key.isEmpty == (i == 0)) && g.rowOk (g.row i)) &&
  every g.breadth g.colOk

def get (i j : Nat) : Entry :=
  if i == 0 then
    let t := (g.data (g.axis j) 0).total
    ⟨t,t⟩
  else g.data i j

def vector (f : Nat → Box) : Nat → Box
  | 0 => ⟨0,0⟩
  | k+1 =>
    let p := vector f k
    let a := f k
    let d := base^k
    ⟨Nat.add p.lo (Nat.mul a.lo d), Nat.add p.hi (Nat.mul a.hi d)⟩

def xs (i j n : Nat) :=
  vector (fun k ↦ (g.get ((g.row i).x k) j).last) n

def ys (i j n : Nat) :=
  vector (fun k ↦ (g.get ((g.row i).y k) j).total) n

def cut (i j v : Nat) :=
  let p := (g.row i).key
  let m := p.length
  let b := g.col j
  let x := atNat (b.x v) (fun r ↦ g.xs i r (if v == 0 then m else m+1))
  let y := atNat (b.y v) (fun l ↦ g.ys i l
    (if width p m == m && v == b.key.length then m else m+1))
  x.mul y

def combine (i j : Nat) : Nat → Box
  | 0 => ⟨0,0⟩
  | k+1 => (combine i j k).add (g.cut i j k)

def result (h : Params) (i j : Nat) :=
  let a := g.row i
  let m := a.key.length
  let full := width a.key m == m
  let x := (g.get (a.x (m-1)) j).total
  let s := g.combine i j ((g.col j).key.length+1)
  let z : Box := ⟨Packed.digit base m s.lo, Packed.digit base m s.hi⟩
  let u := if full then z.add (x.mul h.root) else z
  let e := u.quot (h.den full)
  (⟨x.add e,e⟩ : Entry)

def fits (t : Entry) :=
  Nat.blt t.total.lo cap && Nat.blt t.total.hi cap &&
    Nat.blt t.last.lo cap && Nat.blt t.last.hi cap

def agrees (x y : Entry) :=
  Nat.beq x.total.lo y.total.lo && Nat.beq x.total.hi y.total.hi &&
    Nat.beq x.last.lo y.last.lo && Nat.beq x.last.hi y.last.hi

def cell (h : Params) (i j : Nat) :=
  let t := g.data i j
  fits t && agrees t (g.result h i j)

/-- The row at zero is obtained from the column at zero.
Only its first position needs to be stored. -/
def verify (h : Params) :=
  g.layout && fits (g.data 0 0) && agrees (g.data 0 0) ⟨h.root,h.root⟩ &&
    every (g.height-1) fun i ↦ every g.breadth fun j ↦
      atNat (i+1) fun a ↦ atNat j fun b ↦ g.cell h a b

/-- A routing hint may choose any copy of a profile. Each use is
checked against the profile that the score computation requested. -/
def cache (g : Grid) (x y : Code → Nat) : Cache := fun a b ↦
  if x a < g.height ∧ y b < g.breadth ∧
      (g.row (x a)).key = a ∧ (g.col (y b)).key = b then some (g.get (x a) (y b))
  else none

def prices (g : Grid) (h : Params) (x y : Code → Nat) (ps : List (Code × Mark)) :=
  ps.zipIdx.all fun (a,i) ↦ (ps.take (i+1)).all (test h (g.cache x y) a)

end Grid
end Domino.Checker.Direct.Chart
