module

public import Growth1324.Lower.Analytic.Slope.Sum.Chunks.OverTables
public import Growth1324.Lower.Analytic.Slope.Sum.Pages.FourteenCells

/-! # Chains of accepted chunks

The interface shared by the page proofs in `Growth1324.Lower.Data.Facts.Spans`. It needs what a page needs and
`Growth1324.Lower.Analytic.Slope.Sum.Pages.FourteenCells`, not the soundness of the Boolean.

* `mixedPlaces k` lists at most ten positions for `k < 5141` and at most five thereafter.
* `Chain a e l`: the chunks `a` to `e-1` are accepted, with the cells listed in `l`.
* `Span a e l s`: such a chain whose cells add up to `s`. A shard gives one for each of its pages.
* `Span.join`: two neighbours give one. The new total is any `u` equal to the sum of the two. -/
@[expose] public section
namespace Domino.Motif.Bind
open Eight Eight.Trajectory Eight.Trajectory.SlopePage Eight.Arith
open Arith.Pack.Stored (Row)
noncomputable section

deriving instance DecidableEq for Arith.Vec
deriving instance DecidableEq for Row
deriving instance DecidableEq for Wide

/-! ## 1. Sums of cells over a list -/

theorem cell_eq {p : ℕ} {a b c d : ℤ} {x y : Bool} (h : a = c) (k : b = d) (o : x = y) :
    (⟨a,b,x⟩ : Compact.Cell p) = ⟨c,d,y⟩ := by
  subst h k o
  rfl

theorem cell_assoc {p : ℕ} (x y z : Compact.Cell p) : x+y+z = x+(y+z) := by
  have e := cell_eq (p := p) (add_assoc x.lo y.lo z.lo) (add_assoc x.hi y.hi z.hi) (Bool.and_assoc x.ok y.ok z.ok)
  exact e

theorem cell_zero {p : ℕ} (x : Compact.Cell p) : .zero+x = x := by
  have e := cell_eq (p := p) (zero_add x.lo) (zero_add x.hi) (Bool.true_and x.ok)
  exact e

def noRow : Row := ⟨⟨.zero,.zero,.zero,.zero,.zero,.zero⟩,⟨.zero,.zero,.zero,.zero,.zero,.zero⟩⟩
def noWide : Wide := ⟨noRow,noRow,.zero⟩

/-- The sum of the cells of a list of chunks. -/
def total (l : List Wide) : Wide := l.foldr wideAdd noWide

theorem wide_assoc (a b c : Wide) : wideAdd (wideAdd a b) c = wideAdd a (wideAdd b c) := by
  simp only [wideAdd,rowAdd,cell_assoc]

theorem wide_zero (x : Wide) : wideAdd noWide x = x := by
  obtain ⟨⟨⟨_,_,_,_,_,_⟩,⟨_,_,_,_,_,_⟩⟩,⟨⟨_,_,_,_,_,_⟩,⟨_,_,_,_,_,_⟩⟩,_⟩ := x
  simp only [wideAdd,rowAdd,noWide,noRow,cell_zero]

theorem total_append (l m : List Wide) : total (l++m) = wideAdd (total l) (total m) := by
  induction l with
  | nil => exact (wide_zero _).symm
  | cons c l ih => exact (congrArg (wideAdd c) ih).trans (wide_assoc _ _ _).symm

/-! ## 2. Chains -/

/-- The first place of chunk `k`. The same formula as `mixedCut`. -/
def startOf (k : ℕ) : ℕ := if k ≤ 5140 then max 1 (10*k) else min (51408+5*(k-5141)) 60000

/-- The places of chunk `k`. -/
def mixedPlaces (k : ℕ) : List ℕ := List.range' (startOf k) (startOf (k+1)-startOf k)

/-- The chunks `a` to `e-1` are accepted with these cells. -/
inductive Chain : ℕ → ℕ → List Wide → Prop
  | nil (a : ℕ) : Chain a a []
  | cons {a e : ℕ} {c : Wide} {l : List Wide} (ok : chunkAt (mixedPlaces a) c = true) (rest : Chain (a+1) e l) :
      Chain a e (c::l)

/-- One theorem of a page, whose places are written out, in front of a chain. -/
theorem Chain.link {a e : ℕ} {c : Wide} {l : List Wide} {I : List ℕ} (places : mixedPlaces a = I) (ok : chunkAt I c = true)
    (rest : Chain (a+1) e l) : Chain a e (c::l) := .cons (by rw [places]; exact ok) rest

theorem Chain.append {a b e : ℕ} {l m : List Wide} (h : Chain a b l) (k : Chain b e m) : Chain a e (l++m) := by
  induction h with
  | nil => exact k
  | cons ok _ ih => exact .cons ok (ih k)

theorem Chain.long {a e : ℕ} {l : List Wide} (h : Chain a e l) : a+l.length = e := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [List.length_cons]; omega

theorem Chain.read (d : Wide) {a e : ℕ} {l : List Wide} (h : Chain a e l) :
    ∀ k < l.length, chunkAt (mixedPlaces (a+k)) (l.getD k d) = true := by
  induction h with
  | nil => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | @cons a e c l ok rest ih =>
    rintro (_|k) hk
    · exact ok
    · rw [show a+(k+1) = a+1+k by omega]
      exact ih k (Nat.lt_of_succ_lt_succ hk)

/-- A chain and the sum of its cells. -/
structure Span (a e : ℕ) (l : List Wide) (s : Wide) : Prop where
  chain : Chain a e l
  sum : total l = s

theorem Span.join {a b e : ℕ} {l m : List Wide} {s t u : Wide} (h : Span a b l s) (k : Span b e m t)
    (add : wideAdd s t = u) : Span a e (l++m) u :=
  ⟨h.chain.append k.chain,by rw [total_append,h.sum,k.sum,add]⟩

/-- The same with the sum left as it is. -/
theorem Span.next {a b e : ℕ} {l m : List Wide} {s t : Wide} (h : Span a b l s) (k : Span b e m t) :
    Span a e (l++m) (wideAdd s t) := h.join k rfl

end
end Domino.Motif.Bind
