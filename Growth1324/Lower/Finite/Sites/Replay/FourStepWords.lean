module

/-! # Bounded packed calculations for a four-step predictor

All eighty sites stay in their original order. The narrow source has
64 bits per site. The arithmetic uses 192 bits per site and reserves
a separate overflow marker beyond the last field. These are executable
tests. Their connection to real inequalities is a separate obligation.
-/
@[expose] public section
namespace Domino.D4Pack

def S : Nat := 10^12
def ones : Nat := (2^(192*80)-1)/(2^192-1)
def bad : Nat := 2^(192*80)
def rep (n : Nat) := Nat.mul ones n
def mask (n : Nat) := rep (2^n-1)
def unit := rep S
def valid (x : Nat) := Nat.beq (Nat.land x (mask 52)) x
def checked (x : Nat) := if valid x then x else bad

/-- At stride 2k, separate the two consecutive k-word halves. -/
def separate (x k : Nat) :=
  let n := 192*2*k
  let stripe := (2^(64*k)-1)*((2^(n*((80+2*k-1)/(2*k)))-1)/(2^n-1))
  let lo := Nat.land x stripe
  Nat.add lo (Nat.shiftLeft (Nat.sub x lo) (128*k))

def load (x : Nat) :=
  if Nat.blt x (2^5120) then checked ([64,32,16,8,4,2,1].foldl separate x) else bad

/-- Comparison with a guard in each digit. Both operands must have
digits below 2^191 and nothing above the last field. -/
def bits (x y : Nat) :=
  let guard := rep (2^191)
  Nat.shiftRight (Nat.land (Nat.sub (Nat.add x guard) y) guard) 191

def ge (x y : Nat) := Nat.beq (bits x y) ones

def maximum (x y : Nat) :=
  if valid x && valid y then
    let take := Nat.mul (bits x y) (2^52-1)
    Nat.add (Nat.land x take) (Nat.land y (Nat.sub (mask 52) take))
  else bad

def minimum (x y : Nat) :=
  if valid x && valid y then Nat.sub (Nat.add x y) (maximum x y) else bad

/-- Round up the multiplier. For a field below 2^52 and b below
2^44 the excess after scaling is strictly below 1/b. Test the
multiplier before multiplying, and the full 96-bit quotient after. -/
def scale (x a b : Nat) :=
  let inv := Nat.div (Nat.add (Nat.shiftLeft a 96) (b-1)) b
  if valid x && Nat.blt 0 b && Nat.blt b (2^44) && Nat.blt inv (2^139) then
    checked (Nat.land (Nat.shiftRight (Nat.mul x inv) 96) (mask 96))
  else bad

def residual (x r h : Nat) :=
  let q := scale x S r
  let m := maximum q (Nat.add unit h)
  if valid m then Nat.sub m unit else bad

/-- Exact rounded minimum. Failure of the stronger simultaneous
comparison certifies existence of an attaining site when r is cut. -/
def win (y f r proposal : Nat) :=
  let x := Nat.mul y S
  let d := Nat.add unit f
  valid y && valid f && Nat.blt 0 r && Nat.ble r proposal &&
    Nat.blt proposal (2^44) && ge x (Nat.mul d r) &&
    (Nat.beq r proposal || !(ge x (Nat.mul d (r+1))))

/-- Reference minimum using scalar divisions on the same lane inputs. -/
def scalar (y f r proposal : Nat) :=
  let get := fun x i ↦ Nat.mod (Nat.shiftRight x (192*i)) (2^52)
  valid y && valid f && Nat.blt 0 r && Nat.blt proposal (2^44) &&
  Nat.beq r ((List.range 80).foldl (fun a i ↦
    min a (Nat.div (Nat.mul (get y i) S) (Nat.add S (get f i)))) proposal)

/-- Distribute every 64-bit site to its own field. This test uses the
site number as the value, including zero and the last lane. -/
def ordered (width : Nat) :=
  (List.range 80).foldl (fun a i ↦ a + (i <<< (width*i))) 0

theorem routing : load (ordered 64) = ordered 192 := by decide +kernel

theorem limits :
    (load (2^5120) == bad && load (2^(79*64+52)) == bad &&
     scale (rep (2^52-1)) 1 1 == rep (2^52-1) &&
     scale (rep (2^51)) 2 1 == bad && scale unit S 0 == bad &&
     scale unit S (2^44) == bad && scale unit (2^43) 1 == bad) = true := by
  decide +kernel

theorem binding :
    let y := rep (2*S) - (S <<< (192*79))
    (win y 0 S (2*S) && scalar y 0 S (2*S) &&
      !win y 0 (S+1) (2*S) && !win y 0 (S-1) (2*S) &&
      !win y (1 <<< (192*79)) S S) = true := by
  decide +kernel

end Domino.D4Pack
