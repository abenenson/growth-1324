import Growth1324.Upper.Check.Rows.Decode.LocalRows

/-! A shorter first half of the row test. Core Lean only, and no table is named.

`RowLeaf.before` tests ranges, the norm and eight reads. The two input words are cut from the same
eight vectors that the reads compare them with, so a read says nothing about the reading row beyond
this: its word is not 0, its 26 fields are in range, and its padding is zero. `clean` says the
last two, once for each vector. `light` keeps what is left: the gauge, the signs of the 48 extra
fields and the square test.

`Growth1324.Upper.Check.Rows.Windows.ShortTestSound` proves that this implies the test
`Decode.rowOK`. Nothing here replaces another definition. -/
namespace WindowLight
open Decode
open P9Leaf (force each field fld)
open RowLeaf (within nonneg isZero forceZ allow bowl ball slopeAt leaf rowOf)

noncomputable section

/-- Fields 0 to 25 are at most `2^58` in size, and fields `n` to 19 are zero. -/
def clean (n w : Nat) : Bool :=
  force w fun w => each (fun j => and (within (i64 w j) valueCap)
    (or (or (Nat.blt j n) (Nat.ble 20 j)) (isZero (i64 w j)))) 26

/-- The top bit of each of the 48 extra fields. A biased field with this bit is not negative. -/
def signs : Nat :=
  Nat.mul (Nat.pow 2 63) (Nat.div (Nat.pred (Nat.pow 2 3072)) (Nat.pred (Nat.pow 2 64)))

/-- Gauge, signs and the square test, on the three words of a row. -/
def lightOn (T : RowLeaf.Tier) (x : Nat) (g : Int) (w : Nat) : Bool :=
  and (and (within g valueCap) (nonneg g)) (and (Nat.beq (Nat.land w signs) signs)
    (forceZ (allow T x g) fun q => forceZ (bowl T x) fun y => ball T y q))

/-- The shorter first half for row `b`. The windows evaluate `quickRow`, which has the same value. -/
def lightRow (F : Files) (t : Bool) (X : Tables) (b : Nat) : Bool :=
  force (xWord F b) fun x => forceZ (gaugeZ F b) fun g => force (bWord F b) fun w =>
    lightOn (tierWith t X) x g w

def light (F : Files) (b : Nat) : Bool :=
  lightRow F (tierE (edge F b)) (tablesOf F (tierE (edge F b))) b

/-- The second half, as in `Decode.rowOK`. -/
def second (F : Files) (b : Nat) : Bool :=
  leaf (sizeOf (tierE (edge F b))) (lanesOf (tierE (edge F b)))
    (rowOf (tierOf F (tierE (edge F b))) (rowsOf F) b)

/-- The vector of copy record `a`, without its gauge. -/
def copyVec (F : Files) (a : Nat) : Nat := Nat.shiftRight (F.copy.get copyBytes a) 64
def labelVec (F : Files) (a : Nat) : Nat := F.label.get labelBytes a
end

variable {F G : Files} {ks : Nat → List Nat}

theorem x_def (F : Files) (b : Nat) : (rowsOf F).x b = xWord F b := by dsimp only [rowsOf]
theorem g_def (F : Files) (b : Nat) : (rowsOf F).g b = gaugeZ F b := by dsimp only [rowsOf]
theorem b_def (F : Files) (b : Nat) : (rowsOf F).b b = bWord F b := by dsimp only [rowsOf]

/-! ### A shard decides `light` and `second` for every layout with its chunks and tables -/

theorem allow_congr {t : Bool} {X Y : Tables} (h : Alike t X Y) (x : Nat) (g : Int) :
    allow (tierWith t X) x g = allow (tierWith t Y) x g := by
  unfold allow
  refine congrArg (Int.sub _) (sumZ_congr fun c hc => ?_)
  have s : slopeAt (tierWith t X) x c = slopeAt (tierWith t Y) x c := by
    unfold slopeAt
    exact congrArg (fun p => Int.mul p _) (h.a c hc)
  rw [s]

theorem bowl_congr {t : Bool} {X Y : Tables} (h : Alike t X Y) (x : Nat) :
    bowl (tierWith t X) x = bowl (tierWith t Y) x := by
  unfold bowl
  exact sumZ_congr fun c hc => congrArg (Int.mul _) (h.H c hc)

theorem light_congr {t : Bool} {X Y : Tables} (h : Alike t X Y) (x : Nat) (g : Int) (w : Nat) :
    lightOn (tierWith t X) x g w = lightOn (tierWith t Y) x g w := by
  unfold lightOn
  rw [allow_congr h,bowl_congr h]
  rfl

theorem light_same (h : Shares F G ks) {t : Bool} {X : Tables} (a : Alike t (tablesOf F t) X)
    {b : Nat} (c : covers G ks b = true) (e : tierE (edge F b) = t) :
    light F b = lightRow G t X b := by
  have s := rows_same h c
  have x := s.x
  have g := s.g
  have w := s.b
  rw [x_def,x_def] at x
  rw [g_def,g_def] at g
  rw [b_def,b_def] at w
  unfold light lightRow
  rw [e,x,g,w]
  simp only [light_congr a]

theorem second_same (h : Shares F G ks) {t : Bool} {X : Tables} (a : Alike t (tablesOf F t) X)
    {b : Nat} (c : covers G ks b = true) (e : tierE (edge F b) = t) :
    second F b = leaf (sizeOf t) (lanesOf t) (rowOf (tierWith t X) (rowsOf G) b) := by
  unfold second
  rw [e,← tier_with,row_congr a (rows_same h c)]

end WindowLight
