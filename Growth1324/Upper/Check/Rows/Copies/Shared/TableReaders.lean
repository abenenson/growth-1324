import Growth1324.Upper.Check.Rows.Dense.StoreTest

/-! Readers and checks for the tables that both tiers share. Core Lean only, no proof about them.

All tables are raw words of little-endian 64-bit records. `int` is the signed reading of one record.
A packed column holds lanes with offset `mid`, so it is a natural number, and `signed` takes the
offset out again. Each check cuts the records it needs out of the big word once. -/
namespace SharedRead
open P9Leaf
noncomputable section

def mid : Nat := nat_lit 0x8000000000000000

/-- Record `a`, moved up by `mid`. -/
def raw (w a : Nat) : Nat := Nat.xor (field 64 w a) mid

/-- Record `a` in two's complement. -/
def int (w a : Nat) : Int := Int.subNatNat (raw w a) mid

/-- `n` records from record `a`. -/
def cut (w a n : Nat) : Nat :=
  Nat.mod (Nat.shiftRight w (Nat.mul 64 a)) (Nat.pow 2 (Nat.mul 64 n))

/-- `f i` at bit `s*i`, for `i < n`. -/
def join (s : Nat) (f : Nat → Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun i a => Nat.add a (Nat.shiftLeft (f i) (Nat.mul s i))) n

/-- `n` lanes of `s` bits, each with the offset `mid`, as one signed word. -/
def signed (s n p : Nat) : Int := Int.subNatNat p (join s (fun _ => mid) n)

/-! ### Entries below 2^50 -/

def small (x : Nat) : Bool :=
  and (Nat.blt (nat_lit 0x7ffc000000000000) x) (Nat.blt x (nat_lit 0x8004000000000000))

def range (w a n : Nat) : Bool :=
  force (cut w a n) fun b => each (fun i => small (raw b i)) n

/-! ### Columns -/

/-- Lane `i` of column `c`: row `i` of one slot of a square table, zero from row `k` on. -/
def laneA (b k c i : Nat) : Nat :=
  cond (Nat.blt i k) (raw b (Nat.add (Nat.mul (Nat.mul 8 k) i) c)) mid

/-- Lane `i` of a vector stored as seven records, for the fields 0 and 20 to 25. -/
def lane7 (b q i : Nat) : Nat :=
  cond (Nat.beq i 0) (raw b q) (cond (Nat.blt i 20) mid (raw b (Nat.add q (Nat.sub i 19))))

/-- Where the last 49 columns of slot `s` start, counted from record 32000. -/
def place7 (up s c : Nat) : Nat :=
  cond (Nat.beq c 0) (Nat.add up (Nat.mul 7 s))
    (Nat.add 119 (Nat.mul 7 (Nat.add (Nat.mul 8 (Nat.pred c)) s)))

/-- All columns of slot `s`. The table starts at record `t`, and `p` has no bit beyond them. -/
def columns (w p k t up s : Nat) : Bool :=
  and (Nat.blt p (Nat.pow 2 (Nat.mul 3328 (Nat.add (Nat.mul 8 k) 49))))
    (and
      (force (cut w (Nat.add t (Nat.mul (Nat.mul 8 k) (Nat.mul k s))) (Nat.mul (Nat.mul 8 k) k)) fun b =>
        each (fun c => Nat.beq (field 3328 p c) (join 128 (laneA b k c) 26)) (Nat.mul 8 k))
      (force (cut w 32000 2807) fun b =>
        each (fun c => Nat.beq (field 3328 p (Nat.add (Nat.mul 8 k) c))
          (join 128 (lane7 b (place7 up s c)) 26)) 49))

/-- Row `i` and then the rows once more in reverse order. -/
def fold (r i : Nat) : Nat := cond (Nat.blt i r) i (Nat.sub (Nat.pred (Nat.mul 2 r)) i)

def mirrors (w p k r t : Nat) : Bool :=
  and (Nat.blt p (Nat.pow 2 (Nat.mul (Nat.mul 640 r) (Nat.mul 8 k))))
    (force (cut w t (Nat.mul (Nat.mul 8 k) r)) fun b =>
      each (fun c => Nat.beq (field (Nat.mul 640 r) p c)
        (join 320 (fun i => raw b (Nat.add (Nat.mul (Nat.mul 8 k) (fold r i)) c)) (Nat.mul 2 r)))
        (Nat.mul 8 k))

/-! ### The copy layout: ten full rows, then a diagonal -/

def laneM (b i j : Nat) : Nat :=
  cond (Nat.blt i 10) (raw b (Nat.add (Nat.mul 10 i) j))
    (cond (Nat.beq (Nat.sub i 10) j) (raw b (Nat.add 100 j)) mid)

def moves (w p : Nat) : Bool :=
  and (Nat.blt p (Nat.pow 2 128000))
    (force (cut w 42136 110) fun b =>
      each (fun j => Nat.beq (field 12800 p j) (join 320 (fun i => laneM b (fold 20 i) j) 40)) 10)

/-! ### Label marks: records of 32 bits -/

def marked (w l : Nat) : Bool := not (Nat.beq (field 32 w l) 0)

def unmarked (w n : Nat) : Bool := each (fun l => not (marked w l)) n

end
end SharedRead
