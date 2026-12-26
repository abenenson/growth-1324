module

public import Growth1324.Lower.Finite.Prices.Chart.Store.OnePassPresence
public import Growth1324.Lower.Finite.Pages.Shards.GuardedShards
public import Growth1324.Lower.Finite.Pages.ExponentialWords

/-! # Pages of a price shard, from quotes, partners and lists

A page covers up to 64 partners of one row. `computed` makes its numbers from the quotes of the row, the partner
table and the list of lanes that leave the bulk test. `stored` reads the same numbers from a record. Both
hand literals on, so each number is made once and then only read. The page test is `guardRow`, and it
decides about both forms alike. A partner budget keeps its field of 54 bits.

The quote of row `i` and partner `j ≤ i` is field `i*(i+1)/2+j` of 80 bits, 32 fields in a word. The record
of 64 partners holds their budgets, their two coordinates (64 bits each, coordinates plus `2^63`) and their
budgets cut off at 54 bits.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.PageCells
open Checker.Direct.Chart (Bank atNat atNat_eq)
open Shard Shard.Cut

/-- `n` bits of a word from bit `at_` on. -/
def slice (w at_ n : Nat) : Nat := Nat.mod (Nat.shiftRight w at_) (Nat.pow 2 n)

/-! ## Quotes -/

/-- The quote of row `i` and partner `j ≤ i`. -/
noncomputable def quote (q : Bank) (i j : Nat) : Nat :=
  atNat (Nat.add (Nat.div (Nat.mul i (Nat.succ i)) 2) j) fun s ↦
    slice (atNat (Nat.div s 32) q.get) (Nat.mul 80 (Nat.mod s 32)) 80

/-- The same for any two rows. -/
noncomputable def pair (q : Bank) (i j : Nat) : Nat :=
  bif Nat.ble j i then quote q i j else quote q j i

/-- For `64*n+63 ≤ i`, the first 64 fields from three 2,560-bit words give quotes for partners `64*n, …, 64*n+63`. -/
noncomputable def strip (q : Bank) (i n : Nat) : Nat :=
  atNat (Nat.add (Nat.div (Nat.mul i (Nat.succ i)) 2) (Nat.mul 64 n)) fun s ↦
    atNat (Nat.div s 32) fun k ↦ Nat.shiftRight
      (Nat.add (q.get k) (Nat.add (Nat.shiftLeft (atNat (Nat.add k 1) q.get) 2560)
        (Nat.shiftLeft (atNat (Nat.add k 2) q.get) 5120))) (Nat.mul 80 (Nat.mod s 32))

/-- The quotes of one page. Only the last page of a row can hold later partners of its group. -/
noncomputable def quotes {α : Type} (q : Bank) (i n : Nat) (f : (Nat → Nat) → α) : α :=
  bif Nat.ble (Nat.add (Nat.mul 64 n) 63) i then
    atNat (strip q i n) fun w ↦ f fun k ↦ slice w (Nat.mul 80 k) 80
  else f fun k ↦ pair q i (Nat.add (Nat.mul 64 n) k)

noncomputable def quotesVal (q : Bank) (i n : Nat) : Nat → Nat := quotes q i n id

theorem quotes_eq {α : Type} (q : Bank) (i n : ℕ) (f : (ℕ → ℕ) → α) :
    quotes q i n f = f (quotesVal q i n) := by
  simp only [quotesVal,quotes,atNat_eq]
  cases Nat.ble (Nat.add (Nat.mul 64 n) 63) i <;> rfl

/-! ## Words of a page -/

/-- The words of the positive channel and of the stored credit, from the last lane down. -/
def spread {α : Type} (g : Nat → Nat) (f : Nat → Nat → α) : Nat → Nat → Nat → α
  | 0,p,c => f p c
  | k+1,p,c => atNat (g k) fun v ↦
      atNat (Nat.add (Nat.shiftLeft p 192) (Nat.shiftLeft v 37)) fun p ↦
        atNat (Nat.add (Nat.shiftLeft c 352) (Nat.shiftLeft (Nat.mul v 10000000000000000) 72)) fun c ↦
          spread g f k p c

def spreadVal (g : Nat → Nat) (m p c : Nat) : Nat × Nat := spread g Prod.mk m p c

theorem spread_eq {α : Type} (g : ℕ → ℕ) (f : ℕ → ℕ → α) (m p c : ℕ) :
    spread g f m p c = f (spreadVal g m p c).1 (spreadVal g m p c).2 := by
  unfold spreadVal
  induction m generalizing p c with
  | zero => rfl
  | succ k ih =>
    simp only [spread,atNat_eq]
    exact ih _ _

/-- The offset scores, cut off at 59 bits. -/
def scores {α : Type} (c : Column) (p : Page) (f : Nat → α) : Nat → Nat → α
  | 0,s => f s
  | k+1,s => atNat (Cut.seat (p.score c k)) fun v ↦
      atNat (Nat.add (Nat.shiftLeft s 59)
        (bif Nat.ble v 576460752303423487 then v else 576460752303423487)) fun s ↦ scores c p f k s

def scoresVal (c : Column) (p : Page) (m s : Nat) : Nat := scores c p id m s

theorem scores_eq {α : Type} (c : Column) (p : Page) (f : ℕ → α) (m s : ℕ) :
    scores c p f m s = f (scoresVal c p m s) := by
  unfold scoresVal
  induction m generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [scores,atNat_eq]
    exact ih _

/-- The lanes whose bit is set, in increasing order. -/
def listed {α : Type} (w : Nat) (f : List Nat → α) : Nat → List Nat → α
  | 0,l => f l
  | k+1,l => bif Nat.beq (Nat.mod (Nat.shiftRight w k) 2) 1 then listed w f k (k::l) else listed w f k l

def listedVal (w m : Nat) (l : List Nat) : List Nat := listed w id m l

theorem listed_eq {α : Type} (w : ℕ) (f : List ℕ → α) (m : ℕ) (l : List ℕ) :
    listed w f m l = f (listedVal w m l) := by
  unfold listedVal
  induction m generalizing l with
  | zero => rfl
  | succ k ih =>
    simp only [listed]
    cases Nat.beq (Nat.mod (Nat.shiftRight w k) 2) 1
    · exact ih _
    · exact ih _

/-- The representative of row `i`, from its own place in the partner table. -/
noncomputable def own {α : Type} (P : Bank) (i : Nat) (f : Column → α) : α :=
  atNat (atNat (Nat.div i 64) P.get) fun r ↦ atNat (Nat.mul 64 (Nat.mod i 64)) fun k ↦
    atNat (slice r k 64) fun b ↦ forceInt (signed (slice r (Nat.add 4096 k) 64)) fun x ↦
      forceInt (signed (slice r (Nat.add 8192 k) 64)) fun y ↦ f ⟨b,x,y,0,[]⟩

noncomputable def ownVal (P : Bank) (i : Nat) : Column := own P i id

theorem own_eq {α : Type} (P : Bank) (i : ℕ) (f : Column → α) : own P i f = f (ownVal P i) := by
  simp only [ownVal,own,atNat_eq,forceInt_eq,id]

/-- A page and its stored row, from the record `r` of its partners. The channel, the credit and the
scores come from the caller. -/
def finish {α : Type} (r : Nat) (c : Column) (m plus credit list : Nat) (score : Page → (Nat → α) → α)
    (f : Page × Tier.Cost.Cells → α) : α :=
  atNat (slice r 0 4096) fun b ↦ atNat (slice r 4096 4096) fun x ↦ atNat (slice r 8192 4096) fun y ↦
    score ⟨m,plus,0,b,x,y,0⟩ fun s ↦ atNat (slice r 12288 3456) fun w ↦
      atNat (Nat.shiftLeft c.budget 72) fun rate ↦
        listed list (fun l ↦ f (⟨m,plus,0,b,x,y,0⟩,⟨m,rate,credit,0,w,s,l⟩)) m []

/-- Page `n` of row `i` with `m` lanes, computed. `L` has the lists under the keys `38*i+n`. -/
noncomputable def computed {α : Type} (q P L : Bank) (c : Column) (i n m : Nat)
    (f : Page × Tier.Cost.Cells → α) : α :=
  atNat (P.get n) fun r ↦ atNat (atNat (Nat.add (Nat.mul 38 i) n) L.get) fun list ↦
    quotes q i n fun g ↦ spread g (fun plus credit ↦
      finish r c m plus credit list (fun p f ↦ scores c p f m 0) f) m 0 0

/-- The same page with its channel, credit and scores read from the record `38*i+n` of `S`. -/
noncomputable def stored {α : Type} (S P L : Bank) (c : Column) (i n m : Nat)
    (f : Page × Tier.Cost.Cells → α) : α :=
  atNat (P.get n) fun r ↦ atNat (Nat.add (Nat.mul 38 i) n) fun key ↦ atNat (L.get key) fun list ↦
    atNat (S.get key) fun t ↦ atNat (slice t 0 12288) fun plus ↦ atNat (slice t 12288 22528) fun credit ↦
      finish r c m plus credit list (fun _ f ↦ atNat (slice t 34816 3776) f) f

noncomputable def computedVal (q P L : Bank) (c : Column) (i n m : Nat) : Page × Tier.Cost.Cells :=
  computed q P L c i n m id
noncomputable def storedVal (S P L : Bank) (c : Column) (i n m : Nat) : Page × Tier.Cost.Cells :=
  stored S P L c i n m id

theorem computed_eq {α : Type} (q P L : Bank) (c : Column) (i n m : ℕ)
    (f : Page × Tier.Cost.Cells → α) : computed q P L c i n m f = f (computedVal q P L c i n m) := by
  simp only [computedVal,computed,finish,atNat_eq,quotes_eq,spread_eq,scores_eq,listed_eq,id]

theorem stored_eq {α : Type} (S P L : Bank) (c : Column) (i n m : ℕ)
    (f : Page × Tier.Cost.Cells → α) : stored S P L c i n m f = f (storedVal S P L c i n m) := by
  simp only [storedVal,stored,finish,atNat_eq,listed_eq,id]

/-! ## Shards -/

/-- How a page is made, for one representative, row, page number and length. -/
abbrev Form (α : Type) := Column → Nat → Nat → Nat → (Page × Tier.Cost.Cells → α) → α
abbrev Value := Column → Nat → Nat → Nat → Page × Tier.Cost.Cells

/-- All pages of a row, in order. `ns` holds page numbers and lengths. -/
def walk {α : Type} (form : Nat → Nat → (Page × Tier.Cost.Cells → α) → α)
    (f : List (Page × Tier.Cost.Cells) → α) : List (Nat × Nat) → List (Page × Tier.Cost.Cells) → α
  | [],out => f out.reverse
  | x::r,out => form x.1 x.2 fun p ↦ walk form f r (p::out)

theorem walk_eq {α : Type} {form : ℕ → ℕ → (Page × Tier.Cost.Cells → α) → α}
    {val : ℕ → ℕ → Page × Tier.Cost.Cells} (h : ∀ n m f, form n m f = f (val n m))
    (f : List (Page × Tier.Cost.Cells) → α) (ns : List (ℕ × ℕ)) (out : List (Page × Tier.Cost.Cells)) :
    walk form f ns out = f (out.reverse ++ ns.map fun x ↦ val x.1 x.2) := by
  induction ns generalizing out with
  | nil => simp only [walk,List.map_nil,List.append_nil]
  | cons x r ih => simp only [walk,h,ih,List.reverse_cons,List.append_assoc,List.singleton_append,List.map_cons]

/-- A column with its pages, and the stored rows of the pages. -/
def tie (c : Column) (xs : List (Page × Tier.Cost.Cells)) : Column × List Tier.Cost.Cells :=
  ({c with pages := xs.map Prod.fst},xs.map Prod.snd)

/-- The rows of a shard, in order. -/
noncomputable def group {α : Type} (form : Form α) (P : Bank) (ns : List (Nat × Nat))
    (f : List (Column × List Tier.Cost.Cells) → α) : List Nat → List (Column × List Tier.Cost.Cells) → α
  | [],out => f out.reverse
  | i::r,out => own P i fun c ↦ walk (form c i) (fun xs ↦ group form P ns f r (tie c xs::out)) ns []

theorem group_eq {α : Type} {form : Form α} {val : Value}
    (h : ∀ c i n m f, form c i n m f = f (val c i n m)) (P : Bank) (ns : List (ℕ × ℕ))
    (f : List (Column × List Tier.Cost.Cells) → α) (is : List ℕ)
    (out : List (Column × List Tier.Cost.Cells)) : group form P ns f is out =
      f (out.reverse ++ is.map fun i ↦ tie (ownVal P i) (ns.map fun x ↦ val (ownVal P i) i x.1 x.2)) := by
  induction is generalizing out with
  | nil => simp only [group,List.map_nil,List.append_nil]
  | cons i r ih =>
    simp only [group,own_eq,walk_eq (h _ _),ih,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.append_assoc,List.singleton_append,List.map_cons]

/-- A shard of denominator one with its stored rows and the page lengths that are asked for. -/
def packOf (ns : List (Nat × Nat)) (l : List (Column × List Tier.Cost.Cells)) : Pack :=
  ⟨ns.map Prod.snd,⟨1,l.map Prod.fst⟩,l.map Prod.snd⟩

noncomputable def build {α : Type} (form : Form α) (P : Bank) (is : List Nat) (ns : List (Nat × Nat))
    (f : Pack → α) : α := group form P ns (fun l ↦ f (packOf ns l)) is []

/-- The shard of the rows `is` with the pages `ns`, as a value. -/
noncomputable def packVal (val : Value) (P : Bank) (is : List Nat) (ns : List (Nat × Nat)) : Pack :=
  packOf ns (is.map fun i ↦ tie (ownVal P i) (ns.map fun x ↦ val (ownVal P i) i x.1 x.2))

theorem build_eq {α : Type} {form : Form α} {val : Value}
    (h : ∀ c i n m f, form c i n m f = f (val c i n m)) (P : Bank) (is : List ℕ) (ns : List (ℕ × ℕ))
    (f : Pack → α) : build form P is ns f = f (packVal val P is ns) := by
  simp only [build,group_eq h,List.reverse_nil,List.nil_append,packVal]

/-! ## Tests -/

/-- The test of one shard on the certified bank, with the two bank words evaluated once. -/
def good (K : Pack) : Bool :=
  atNat Cut.Bank.shortC fun C ↦ atNat Cut.Bank.shortF fun F ↦ packsOk C F [K]

theorem good_eq (K : Pack) : good K = packsOk Cut.Bank.shortC Cut.Bank.shortF [K] := by
  simp only [good,atNat_eq]

/-- Only the exact price test, on every lane. -/
def exact (K : Pack) : Bool := K.shard.cols.all fun c ↦ c.pages.all fun p ↦
  Matched.every p.n fun j ↦ alone (rowRate c.budget K.shard.den) (ofPage K.shard.den c p j)

theorem good_of {form : Form Bool} {val : Value} (h : ∀ c i n m f, form c i n m f = f (val c i n m))
    {P : Bank} {is : List ℕ} {ns : List (ℕ × ℕ)} (ok : build form P is ns good = true) :
    packsOk Cut.Bank.shortC Cut.Bank.shortF [packVal val P is ns] = true := by
  rwa [build_eq h,good_eq] at ok

end Domino.Motif.PageCells
