import Growth1324.Upper.Check.Payments.Codes.SingleCode
import Growth1324.Upper.Check.Rows.Dense.StoreTest

/-! The payment test of one code with its row, its transformed row and its rounded row bound once.

`fast` makes the comparisons of `PayOrig.run`. The three rows are lists of numerals, and every sum
is a fold over them. The fixed coefficients come as lists too: `Agrees` compares those once with
the functions that `run` reads. Recursors are named directly, so that a step costs the kernel one
recursor rule. -/
namespace PayFold
open FreeRound PayPack PayCheck
open P9Leaf (force)

noncomputable section

/-! ### Evaluation -/

/-- Reduces an integer to a numeral once and hands it on. -/
def forceZ {α : Type} (x : ℤ) (K : ℤ → α) : α :=
  Int.rec (motive := fun _ => α) (fun m => force m fun m => K (Int.ofNat m))
    (fun m => force m fun m => K (Int.negSucc m)) x

/-- The numerals `f i` in order, each reduced once. -/
def listK {ι α : Type} (f : ι → ℤ) (is : List ι) : (List ℤ → α) → α :=
  List.rec (motive := fun _ => (List ℤ → α) → α) (fun K => K [])
    (fun i _ go K => forceZ (f i) fun y => go fun ys => K (y :: ys)) is

/-- `s` plus the sum of the products of the paired entries. -/
def dotK {α : Type} (xs : List ℤ) : List ℤ → ℤ → (ℤ → α) → α :=
  List.rec (motive := fun _ => List ℤ → ℤ → (ℤ → α) → α) (fun _ s K => K s)
    (fun x _ go ys s K => List.rec (motive := fun _ => α) (K s)
      (fun y ys _ => forceZ (Int.add s (Int.mul x y)) fun s => go ys s K) ys) xs

/-- `s` plus the sum of the squared products of the paired entries. -/
def squareK {α : Type} (xs : List ℤ) : List ℤ → ℤ → (ℤ → α) → α :=
  List.rec (motive := fun _ => List ℤ → ℤ → (ℤ → α) → α) (fun _ s K => K s)
    (fun x _ go ys s K => List.rec (motive := fun _ => α) (K s)
      (fun y ys _ => forceZ (Int.mul x y) fun t =>
        forceZ (Int.add s (Int.mul t t)) fun s => go ys s K) ys) xs

/-- `s` plus the squares of the products of `xs` with each row. -/
def normK {α : Type} (xs : List ℤ) (m : List (List ℤ)) : ℤ → (ℤ → α) → α :=
  List.rec (motive := fun _ => ℤ → (ℤ → α) → α) (fun s K => K s)
    (fun r _ go s K => dotK r xs (Int.ofNat 0) fun t =>
      forceZ (Int.add s (Int.mul t t)) fun s => go s K) m

/-- Each entry plus its rounding term, divided by `U`. The first entry gains `e`. -/
def roundK {α : Type} (zs : List ℤ) : List ℤ → ℤ → (List ℤ → α) → α :=
  List.rec (motive := fun _ => List ℤ → ℤ → (List ℤ → α) → α) (fun _ _ K => K [])
    (fun z _ go rs e K => List.rec (motive := fun _ => α) (K [])
      (fun r rs _ => forceZ (Int.add (Int.ediv (Int.add z r) (Int.ofNat 1099511627776)) e)
        fun y => go rs (Int.ofNat 0) fun ys => K (y :: ys)) rs) zs

/-- The positive products with the words in `p`, the negative ones in `q`, the sum of the factors
and the size of the result. The two large sums stay unevaluated until the end: a step then leaves
two large numerals in the kernel's cache, its product and its sum, and no predecessors. -/
def mixK {α : Type} (vs : List ℤ) : List Cell → ℕ → ℕ → ℤ → ℤ → (ℕ → ℕ → ℤ → ℤ → α) → α :=
  List.rec (motive := fun _ => List Cell → ℕ → ℕ → ℤ → ℤ → (ℕ → ℕ → ℤ → ℤ → α) → α)
    (fun _ p q s a K => K p q s a)
    (fun v _ go cs p q s a K => List.rec (motive := fun _ => α) (K p q s a)
      (fun c cs _ => Prod.rec (motive := fun _ => α) (fun word size =>
        forceZ (Int.add s v) fun s =>
        forceZ (Int.add a (Int.mul (Int.ofNat (Int.natAbs v)) size)) fun a =>
        Int.rec (motive := fun _ => α)
          (fun w => Int.rec (motive := fun _ => α)
            (fun m => go cs (Nat.add p (Nat.mul m w)) q s a K)
            (fun m => go cs p (Nat.add q (Nat.mul (Nat.succ m) w)) s a K) v)
          (fun w => Int.rec (motive := fun _ => α)
            (fun m => go cs p (Nat.add q (Nat.mul m (Nat.succ w))) s a K)
            (fun m => go cs (Nat.add p (Nat.mul (Nat.succ m) (Nat.succ w))) q s a K) v)
          word) c) cs) vs

/-- One packed combination with its bias removed. -/
def cellK {α : Type} (o β : ℤ) (vs : List ℤ) (cs : List Cell) (K : ℤ → ℤ → α) : α :=
  mixK vs cs 0 0 (Int.ofNat 0) (Int.ofNat 0) fun p q s a =>
    forceZ (Int.sub (Int.subNatNat p q) (Int.mul (Int.mul s β) o)) fun p => K p a

/-- The size guard and the sign test of a packed word. -/
def signs (t : ℕ) (o p a : ℤ) : Bool :=
  and (decide (a < Int.ofNat (Nat.pow 2 t)))
    (force (Int.toNat (Int.mul (Int.ofNat (Nat.pow 2 t)) o)) fun m =>
      Nat.beq (Nat.land (Int.toNat (Int.add p (Int.ofNat m))) m) m)

def allK (p : ℕ → Bool) (ls : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun l _ go => and (p l) go) ls

/-! ### The test -/

/-- The coefficients that no code changes, as lists. A row of `tr` holds the constant, the twenty
ordinary and the six auxiliary coefficients of one transformed field. -/
structure Lists where
  hf : List (List ℤ)
  sigma : List ℤ
  tr : List (List ℤ)
  wide : List Cell
  thin : List Cell
  psi : List Cell

def fin26 : List (Fin 26) :=
  [⟨0,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩,
    ⟨6,by decide⟩,⟨7,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨10,by decide⟩,⟨11,by decide⟩,
    ⟨12,by decide⟩,⟨13,by decide⟩,⟨14,by decide⟩,⟨15,by decide⟩,⟨16,by decide⟩,⟨17,by decide⟩,
    ⟨18,by decide⟩,⟨19,by decide⟩,⟨20,by decide⟩,⟨21,by decide⟩,⟨22,by decide⟩,⟨23,by decide⟩,
    ⟨24,by decide⟩,⟨25,by decide⟩]

/-- What a field gains before the division: upward for the first and the last six, to nearest for
the other nineteen. -/
def gain : List ℤ :=
  [Int.ofNat 1099511627775,
    Int.ofNat 549755813888,Int.ofNat 549755813888,Int.ofNat 549755813888,Int.ofNat 549755813888,
    Int.ofNat 549755813888,Int.ofNat 549755813888,Int.ofNat 549755813888,Int.ofNat 549755813888,
    Int.ofNat 549755813888,Int.ofNat 549755813888,Int.ofNat 549755813888,Int.ofNat 549755813888,
    Int.ofNat 549755813888,Int.ofNat 549755813888,Int.ofNat 549755813888,Int.ofNat 549755813888,
    Int.ofNat 549755813888,Int.ofNat 549755813888,Int.ofNat 549755813888,
    Int.ofNat 1099511627775,Int.ofNat 1099511627775,Int.ofNat 1099511627775,
    Int.ofNat 1099511627775,Int.ofNat 1099511627775,Int.ofNat 1099511627775]

variable {n : ℕ}

/-- The gauge inequality. -/
def gaugeK (M : Lists) (vs : List ℤ) (g : ℤ) : Bool :=
  and (decide (0 ≤ g)) (normK vs M.hf (Int.ofNat 0) fun s => squareK vs M.sigma s fun s =>
    forceZ (Int.mul g (Int.ofNat 1099511627776)) fun t => decide (s ≤ Int.mul t t))

/-- The step, the cap and the labels of one row. -/
def rowK (M : Lists) (C : PayShare.Columns) (L : ℕ → Cell) (vs : List ℤ) (g h bf : ℤ)
    (tags : List ℕ) : Bool :=
  cellK C.wide (Int.ofNat (Nat.pow 2 42)) vs M.wide fun p a =>
  listK (fun r => dotK r (g :: vs) (Int.ofNat 0) fun s => s) M.tr fun zs =>
  cellK C.wide (Int.ofNat (Nat.pow 2 374)) zs M.psi fun q b =>
  forceZ stepFactor fun f =>
  and (signs 479 C.wide (Int.sub q (Int.mul f p))
    (Int.add b (Int.mul (Int.ofNat (Int.natAbs f)) a))) <|
  roundK zs gain bf fun rs =>
  cellK C.thin (Int.ofNat (Nat.pow 2 42)) rs M.thin fun r c =>
  forceZ (Int.mul h (Int.ofNat 1099511627776)) fun u =>
  and (signs 151 C.thin (Int.sub (Int.mul u C.thin) r) (Int.add (Int.ofNat (Int.natAbs u)) c)) <|
  cellK C.thin (Int.ofNat (Nat.pow 2 42)) vs M.thin fun x y =>
  forceZ (Int.mul (Int.ofNat 1099511627776) x) fun x =>
  forceZ (Int.mul (Int.ofNat 1099511627776) y) fun y =>
  allK (fun l => Prod.rec (motive := fun _ => Bool) (fun word size =>
    signs 151 C.thin (Int.sub (Int.mul h word) x)
      (Int.add (Int.mul (Int.ofNat (Int.natAbs h)) size) y)) (L l)) tags

/-- The original test with every row bound once. -/
def fast (M : Lists) (C : PayShare.Columns) (L : ℕ → Cell) (d : Graph.Binding.Tables) (b : Book n)
    (w : Graph.Word) : Bool :=
  and (decide (0 < b.h w)) (if w = [] then decide (b.h w = ExactGap.U) else
    match PayShard.direct d w with
    | none => false
    | some a => and (decide (0 < a)) (and (decide (b.tags w = PayShard.expected w))
        (listK (PayShard.vector b a) fin26 fun vs => forceZ (b.g w) fun g => forceZ (b.h w) fun h =>
          forceZ b.free.bf fun bf =>
          and (gaugeK M vs g) (rowK M C L vs g h bf (b.tags w)))))

/-- The lists hold the coefficients that `run` reads. -/
structure Agrees (M : Lists) (C : PayShare.Columns) (m : MapF) : Prop where
  hf : M.hf = (List.finRange 20).map fun i => (List.finRange 20).map fun j => m.hf i j
  sigma : M.sigma = (List.finRange 20).map m.sigma
  tr : M.tr = (List.finRange 26).map fun k => m.vf k ::
    ((List.finRange 20).map (fun j => m.tf j k) ++ (List.finRange 6).map fun j => m.wf j k)
  wide : M.wide = (List.finRange 26).map C.phiWide
  thin : M.thin = (List.finRange 26).map C.phiThin
  psi : M.psi = (List.finRange 26).map C.psi

end

end PayFold
