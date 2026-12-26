import Growth1324.Upper.Check.Rows.Windows.ShortTest

/-! The square test of a row with its two sums over the columns taken in natural numbers.

A signed field is a stored natural number minus a constant. So the sum in `allow` is one sum of
squares of differences, and `bowl` is one sum of products and two plain sums. The kernel adds and
multiplies natural numbers directly, while every step of a signed sum unfolds the integers.
`quick_eq` proves that the test keeps its value for all words and tables. -/
namespace Growth1324.Upper.Check.Rows.Windows
open Decode WindowLight
open P9Leaf (force sumZ field fld)
open RowLeaf (within nonneg forceZ allow bowl ball slopeAt square)

noncomputable section
/-- The sum of `f 0` to `f (n-1)`. -/
def sumN (f : Nat → Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i s => Nat.add s (f i)) n

/-- The distance of two natural numbers. -/
def gap (u v : Nat) : Nat := Nat.add (Nat.sub u v) (Nat.sub v u)

/-- The square of the slope at column `c`. The factor from the table is the same for every row. -/
def slopeN (a : Nat → Int) (k x c : Nat) : Nat :=
  force (gap (field 64 x c) (cond (Nat.blt c k) (Nat.pow 2 63) (field 64 x (Nat.sub c k)))) fun d =>
    Nat.mul (Nat.mul d d) (Nat.mul (Int.natAbs (a c)) (Int.natAbs (a c)))

/-- `RowLeaf.allow` with a sum of natural numbers. -/
def allowN (a : Nat → Int) (k x : Nat) (g : Int) : Int :=
  Int.sub (square (Int.mul g (Int.ofNat (Nat.pow 2 inputScale))))
    (Int.ofNat (sumN (slopeN a k x) (Nat.mul 8 k)))

/-- `RowLeaf.bowl` with sums of natural numbers. Column `c` of the table is `h c - E`. -/
def bowlN (h : Nat → Nat) (E n x : Nat) : Int :=
  Int.subNatNat
    (Nat.add (sumN (fun c => Nat.mul (field 64 x c) (h c)) n) (Nat.mul n (Nat.mul (Nat.pow 2 63) E)))
    (Nat.add (Nat.mul (Nat.pow 2 63) (sumN h n)) (Nat.mul E (sumN (field 64 x) n)))

/-- `WindowLight.lightRow` with sums of natural numbers. -/
def quickRow (F : Files) (t : Bool) (X : Tables) (h : Nat → Nat) (E : Nat) (b : Nat) : Bool :=
  force (xWord F b) fun x => forceZ (gaugeZ F b) fun g => force (bWord F b) fun w =>
    and (and (within g valueCap) (nonneg g)) (and (Nat.beq (Nat.land w signs) signs)
      (forceZ (allowN X.a (colsOf t) x g) fun q =>
        forceZ (bowlN h E (Nat.mul 8 (colsOf t)) x) fun y => ball (tierWith t X) y q))
end

/-- A signed field as a difference of natural numbers. -/
theorem fld_nat (w x i : Nat) : fld w x i = (field w x i : Int) - ((2^(w-1) : Nat) : Int) :=
  Int.subNatNat_eq_coe

/-- A signed sum with natural terms is a natural sum. -/
theorem sum_nat {f : Nat → Nat} {g : Nat → Int} : ∀ {n : Nat}, (∀ i, i < n → g i = (f i : Int)) →
    sumZ g n = (sumN f n : Int)
  | 0, _ => rfl
  | n+1, h => by
      have a : sumZ g n = (sumN f n : Int) := sum_nat fun i hi => h i (Nat.lt_succ_of_lt hi)
      have b := h n (Nat.lt_succ_self n)
      change sumZ g n + g n = ((sumN f n + f n : Nat) : Int)
      rw [a,b,Int.natCast_add]

/-- The square of the distance is the square of the difference. -/
theorem gap_sq (u v : Nat) : ((gap u v : Nat) : Int) * (gap u v : Nat) = ((u : Int)-v)*((u : Int)-v) := by
  have e : ((gap u v : Nat) : Int) = (u : Int)-v ∨ ((gap u v : Nat) : Int) = -((u : Int)-v) := by
    change ((u - v + (v - u) : Nat) : Int) = _ ∨ ((u - v + (v - u) : Nat) : Int) = _
    omega
  rcases e with e | e
  · rw [e]
  · rw [e,Int.neg_mul_neg]

/-! The kernel must not unfold a field of an unknown word, so the steps are stated on variables. -/

/-- One square of `allow`, for any fields with the given difference. -/
theorem slope_sq (a p q : Int) (u v : Nat) (h : p - q = (u : Int) - v) :
    square (Int.mul a (Int.sub p q)) =
      ((gap u v * gap u v * (a.natAbs * a.natAbs) : Nat) : Int) := by
  have e : square (Int.mul a (Int.sub p q)) = a*(p-q)*(a*(p-q)) := rfl
  rw [e,h,Int.natCast_mul,Int.natCast_mul,gap_sq,Int.natAbs_mul_self]
  ac_rfl

/-- The first slot has no column before it, which counts as zero. -/
theorem drop_zero (i : Bool) (u v z : Nat) :
    ((u : Int) - z) - cond i (Int.ofNat 0) ((v : Int) - z) = (u : Int) - (cond i z v : Nat) := by
  cases i with
  | true =>
    change ((u : Int)-z)-0 = (u : Int)-z
    omega
  | false =>
    change ((u : Int)-z)-((v : Int)-z) = (u : Int)-v
    omega

/-- `fld_nat` for fields of 64 bits. -/
theorem fld_top (x i : Nat) : fld 64 x i = (field 64 x i : Int) - ((Nat.pow 2 63 : Nat) : Int) :=
  fld_nat 64 x i

/-- `slopeN` is the square of the slope. -/
theorem slope_nat (t : Bool) (X : Tables) (x c : Nat) :
    square (slopeAt (tierWith t X) x c) = (slopeN X.a (colsOf t) x c : Int) := by
  have k : (tierWith t X).z.k = colsOf t := rfl
  have w : (tierWith t X).z.wx = 64 := rfl
  have a : (tierWith t X).a = X.a := rfl
  unfold slopeN slopeAt
  rw [force_eq,k,w,a]
  refine slope_sq _ _ _ _ _ ?_
  rw [fld_top,fld_top]
  exact drop_zero _ _ _ _

/-- `allowN` has the value of `RowLeaf.allow`. -/
theorem allow_nat (t : Bool) (X : Tables) (x : Nat) (g : Int) :
    allowN X.a (colsOf t) x g = allow (tierWith t X) x g := by
  unfold allow allowN
  exact congrArg (Int.sub _) (sum_nat fun c _ => slope_nat t X x c).symm

/-- One step of the sum in `bowl_nat`. -/
theorem bowl_step (P u h B E Q S n : Int) :
    P + n*(B*E) - (B*Q + E*S) + (u-B)*(h-E) = P + u*h + (n+1)*(B*E) - (B*(Q+h) + E*(S+u)) := by
  grind

/-- `bowlN` has the value of the signed sum. -/
theorem bowl_nat {h : Nat → Nat} {E x : Nat} {H : Nat → Int} : ∀ {n : Nat},
    (∀ c, c < n → H c = Int.subNatNat (h c) E) →
      sumZ (fun c => Int.mul (fld 64 x c) (H c)) n = bowlN h E n x := by
  have goal (n : Nat) : bowlN h E n x =
      (sumN (fun c => Nat.mul (field 64 x c) (h c)) n : Int) +
        (n : Int)*(((Nat.pow 2 63 : Nat) : Int)*E) -
        (((Nat.pow 2 63 : Nat) : Int)*(sumN h n : Int) + (E : Int)*(sumN (field 64 x) n : Int)) := by
    unfold bowlN
    rw [Int.subNatNat_eq_coe]
    change ((_ + n*(Nat.pow 2 63*E) : Nat) : Int) - ((Nat.pow 2 63*_ + E*_ : Nat) : Int) = _
    simp only [Int.natCast_add,Int.natCast_mul]
  intro n hH
  rw [goal]
  induction n with
  | zero =>
    change (0 : Int) = 0 + 0*_ - (_*0 + _*0)
    simp
  | succ n ih =>
    have a := ih fun c hc => hH c (Nat.lt_succ_of_lt hc)
    have b := hH n (Nat.lt_succ_self n)
    change sumZ (fun c => Int.mul (fld 64 x c) (H c)) n + fld 64 x n * H n =
      ((sumN (fun c => Nat.mul (field 64 x c) (h c)) n + field 64 x n * h n : Nat) : Int) +
        ((n+1 : Nat) : Int)*(((Nat.pow 2 63 : Nat) : Int)*E) -
        (((Nat.pow 2 63 : Nat) : Int)*((sumN h n + h n : Nat) : Int) +
          (E : Int)*((sumN (field 64 x) n + field 64 x n : Nat) : Int))
    rw [a,b,fld_nat,Int.subNatNat_eq_coe]
    have p : (2^(64-1) : Nat) = Nat.pow 2 63 := rfl
    rw [p]
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one]
    exact bowl_step _ _ _ _ _ _ _ _

/-- **The test with natural sums has the same value.** The premise says how the table column is stored. -/
theorem quick_eq (F : Files) (t : Bool) (X : Tables) (h : Nat → Nat) (E b : Nat)
    (e : ∀ c, c < Nat.mul 8 (colsOf t) → X.H c = Int.subNatNat (h c) E) :
    quickRow F t X h E b = lightRow F t X b := by
  have y (x : Nat) : bowlN h E (Nat.mul 8 (colsOf t)) x = bowl (tierWith t X) x := (bowl_nat e).symm
  unfold quickRow lightRow lightOn
  simp only [allow_nat,y]

end Growth1324.Upper.Check.Rows.Windows
