module

public import Growth1324.Lower.Finite.Prices.Chart.Store.StoredBanks
public import Growth1324.Lower.Finite.Prices.Chart.Store.SplitHeader

/-! # Stored charts: one data function, rows cut into words, and presence of what is read

`Store.data` is the only data function. A table module supplies a `Store`, which is column zero of every
row and the words of the rows it keeps. A range checked on one store holds on every store that has the
same column zero, word size and kept words, provided the kept rows are in range, closed under prefixes and cover the reads (`range_of`).

A cell has 192 bits: a lower endpoint of 128 bits and a width of 64. A word holds `step` cells and is
read with a shift. `box_cut` proves that this gives the box of the reader that keeps a row in one word.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Checker.Direct.Chart

/-! ## Reading a cell -/

/-- The box in the lowest 192 bits of a word. -/
def box (w : Nat) : Box :=
  let l := Nat.mod w cap
  ⟨l,Nat.add l (Nat.mod (Nat.shiftRight w 128) (Nat.pow 2 64))⟩

/-- The reader for a row kept in one word, with `b` bits for each column. -/
def wide (b row j : Nat) : Box :=
  let w := Nat.div row (Nat.pow 2 (Nat.mul j b))
  let l := Nat.mod w cap
  ⟨l,Nat.add l (Nat.mod (Nat.div w cap) (Nat.pow 2 64))⟩

/-- The reader for a row cut into words of `n` columns with `b` bits each. The index of the word is
computed before the word is read. Columns in the same group use the same word index. -/
def cut (n b : Nat) (part : Nat → Nat) (j : Nat) : Box :=
  atNat (Nat.div j n) fun k ↦ box (Nat.shiftRight (part k) (Nat.mul b (Nat.mod j n)))

theorem cut_def (n b : ℕ) (part : ℕ → ℕ) (j : ℕ) :
    cut n b part j = box (Nat.shiftRight (part (j/n)) (b*(j%n))) := by
  rw [cut,atNat_eq]; rfl

theorem beq_off {a b : ℕ} (ne : a ≠ b) : Nat.beq a b = false := by
  rw [← Bool.not_eq_true,Nat.beq_eq]; exact ne

theorem box_low {x y : ℕ} (same : x % 2^192 = y % 2^192) : box x = box y := by
  have low (z : ℕ) : z % cap = z % 2^192 % 2^128 :=
    (Nat.mod_mod_of_dvd z (pow_dvd_pow 2 (by norm_num))).symm
  have high (z : ℕ) : z / 2^128 % 2^64 = z % 2^192 / 2^128 := by
    rw [show (2:ℕ)^192 = 2^128*2^64 by norm_num,Nat.mod_mul_right_div_self]
  have form (z : ℕ) : box z = ⟨z % cap,z % cap+z / 2^128 % 2^64⟩ := by
    rw [← Nat.shiftRight_eq_div_pow]; rfl
  rw [form,form,low,low,high,high,same]

theorem wide_eq (b row j : ℕ) : wide b row j = box (row / 2^(j*b)) := by
  unfold wide box
  have e : Nat.shiftRight (row / 2^(j*b)) 128 = Nat.div (row / 2^(j*b)) cap :=
    Nat.shiftRight_eq_div_pow _ _
  rw [e]
  rfl

/-- For `0 < n` and `192 ≤ b`, digits in base `2^(b*n)` give the same box as the whole row. -/
theorem box_cut {n b row : ℕ} {part : ℕ → ℕ} (pos : 0 < n) (room : 192 ≤ b)
    (digit : ∀ k, part k = row / 2^(b*n*k) % 2^(b*n)) (j : ℕ) : cut n b part j = wide b row j := by
  rw [wide_eq,cut_def]
  apply box_low
  have lt : j % n < n := Nat.mod_lt j pos
  have shape : b*n = b*(j%n)+b*(n-j%n) := by
    rw [← Nat.mul_add]; congr 1; omega
  have place : j*b = b*n*(j/n)+b*(j%n) := by
    calc j*b = b*(n*(j/n)+j%n) := by rw [Nat.div_add_mod,Nat.mul_comm]
      _ = _ := by ring
  have wideEnough : 192 ≤ b*(n-j%n) := le_trans room (Nat.le_mul_of_pos_right b (by omega))
  rw [show Nat.shiftRight (part (j/n)) (b*(j%n)) = part (j/n) / 2^(b*(j%n)) from
    Nat.shiftRight_eq_div_pow _ _,digit,shape,pow_add 2 (b*(j%n)),Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 wideEnough),Nat.div_div_eq_div_mul,← pow_add,← shape,place]

/-! ## The shared data function -/

/-- Column zero of every row, and the words of the stored rows, with `step` columns in a word. -/
structure Store where
  step : Nat
  zero : Nat → Nat
  word : Nat → Nat → Nat

namespace Store
variable (s : Store)

/-- Column zero has its own table, because the empty row reads it in almost every row. -/
def total (i j : Nat) : Box :=
  bif Nat.beq j 0 then box (s.zero i) else cut s.step 192 (s.word i) j

/-- The data function of every table module. The increment is the difference to the prefix row. The row
index is computed first, so a total read for one row serves the rows that extend it. -/
def data (row : Nat → Line) (i j : Nat) : Entry :=
  atNat i fun u ↦
    let t := s.total u j
    bif Nat.beq u 0 then ⟨t,t⟩ else
      let a := row u
      let p := atNat (a.x (a.key.length-1)) fun k ↦ s.total k j
      ⟨t,⟨Nat.sub t.lo p.lo,Nat.sub t.hi p.hi⟩⟩

/-- The addresses of `g` with the cells of a store. -/
def on (g : Grid) : Grid := {g with data := s.data g.row}

end Store

/-- The data function of a chart that keeps each row in one word. -/
def wideData (cells : Nat → Nat) (row : Nat → Line) (i j : Nat) : Entry :=
  let t := wide 192 (cells i) j
  if i == 0 then ⟨t,t⟩ else
    let a := row i
    let p := atNat (a.x (a.key.length-1)) fun k ↦ wide 192 (cells k) j
    ⟨t,⟨Nat.sub t.lo p.lo,Nat.sub t.hi p.hi⟩⟩

/-- For positive step, matching low 192 bits in column zero and matching word digits, both readers agree everywhere. -/
theorem data_wide {s : Store} {cells : ℕ → ℕ} (pos : 0 < s.step)
    (zero : ∀ i, s.zero i % 2^192 = cells i % 2^192)
    (digit : ∀ i k, s.word i k = cells i / 2^(192*s.step*k) % 2^(192*s.step))
    (row : ℕ → Line) : s.data row = wideData cells row := by
  have total (i j : ℕ) : s.total i j = wide 192 (cells i) j := by
    rcases eq_or_ne j 0 with rfl|ne
    · rw [wide_eq]
      change box (s.zero i) = _
      exact box_low (by rw [zero i,Nat.zero_mul,pow_zero,Nat.div_one])
    unfold Store.total
    rw [beq_off ne,Bool.cond_false]
    exact box_cut pos le_rfl (digit i) j
  funext i j
  cases i with
  | zero => simp [Store.data,wideData,total,atNat_eq]
  | succ n => simp [Store.data,wideData,total,atNat_eq]

/-! ## Agreement of two stores -/

/-- For each kept row below the grid height, its prefix row is kept. -/
def closed (g : Grid) (keep : Nat → Bool) : Bool :=
  every g.height fun i ↦ atNat i fun a ↦
    !keep a || atNat ((g.row a).x ((g.row a).key.length-1)) keep

/-- Equal step, equal column zero, and equal words in the kept rows. -/
structure Store.Agrees (s u : Store) (keep : ℕ → Bool) : Prop where
  step : u.step = s.step
  zero : ∀ i, u.zero i = s.zero i
  word : ∀ i, keep i = true → ∀ k, u.word i k = s.word i k

section
variable {g : Grid} {h : Params} {s u : Store} {keep : ℕ → Bool} {a b c d : ℕ}

theorem Store.Agrees.total (same : s.Agrees u keep) {i j : ℕ} (ok : j = 0 ∨ keep i = true) :
    u.total i j = s.total i j := by
  unfold Store.total
  rcases eq_or_ne j 0 with rfl|ne
  · simp [same.zero]
  rw [beq_off ne,Bool.cond_false,Bool.cond_false,cut_def,cut_def,same.step,
    same.word i (ok.resolve_left ne)]

theorem Store.Agrees.matches (same : s.Agrees u keep) (inside : ∀ i, keep i = true → i < g.height)
    (prefixes : closed g keep = true) : (s.on g).Matches keep (u.on g).data := by
  intro i j ok
  have next : j = 0 ∨ keep ((g.row i).x ((g.row i).key.length-1)) = true := by
    rcases ok with z|own
    · exact .inl z
    refine .inr ?_
    have x := Grid.every_iff.mp prefixes i (inside i own)
    simpa only [atNat_eq,own,Bool.not_true,Bool.false_or] using x
  change u.data g.row i j = s.data g.row i j
  simp only [Store.data,atNat_eq,same.total ok,same.total next]

/-- A range checked on the store `u` holds on every store `s` that agrees with it. The tests
`prefixes` and `reads` say that every row read is kept. -/
theorem range_of (same : s.Agrees u keep) (inside : ∀ i, keep i = true → i < g.height)
    (prefixes : closed g keep = true) (reads : g.sources keep a b = true)
    (ok : (u.on g).tile h a b c d = true) : (s.on g).Region h a b c d :=
  Grid.tile_sound (g := s.on g) (source := (u.on g).data) (same.matches inside prefixes) reads ok

/-- The header reads column zero of the first row and no other cell. -/
theorem header_on (zero : u.zero 0 = s.zero 0) (ok : (u.on g).header h = true) :
    (s.on g).header h = true := by
  have e : (s.on g).data 0 0 = (u.on g).data 0 0 := by
    change s.data g.row 0 0 = u.data g.row 0 0
    simp [Store.data,Store.total,atNat_eq,zero]
  unfold Grid.header at ok ⊢
  rwa [e]

end

/-! ## Banks of stored numbers -/

namespace Bank

/-- All keys `a, …, b-1` are stored. -/
noncomputable def full (t : Bank) (a b : Nat) : Bool :=
  every (b-a) fun i ↦ atNat (Nat.add a i) fun k ↦ (t.find k).isSome

theorem full_find {t : Bank} {a b : ℕ} (ok : t.full a b = true) :
    ∀ i, a ≤ i → i < b → ∃ w, t.find i = some w := by
  simp only [full,Grid.every_iff,atNat_eq,Option.isSome_iff_exists] at ok
  intro i ai ib
  have x := ok (i-a) (by omega)
  rwa [show Nat.add a (i-a) = i from Nat.add_sub_of_le ai] at x

/-- All stored keys are below `n`. -/
noncomputable def under (t : Bank) (n : Nat) : Bool :=
  Bank.rec (motive := fun _ ↦ Bool) (fun k _ ↦ Nat.blt k n) (fun _ _ _ l r ↦ l && r) t

theorem get_high {t : Bank} {n i : ℕ} (ok : t.under n = true) (hi : n ≤ i) : t.get i = 0 := by
  have none : t.find i = none := by
    induction t with
    | slot k w =>
      have lt : k < n := by simpa only [under,Nat.blt_eq] using ok
      simp only [find,beq_off (show k ≠ i by omega),Bool.cond_false]
    | fork p l r left right =>
      have both : l.under n = true ∧ r.under n = true := by
        simpa only [under,Bool.and_eq_true] using ok
      change (bif Nat.ble i p then l.find i else r.find i) = none
      cases Nat.ble i p
      · exact right both.2
      · exact left both.1
  simp only [get,none,Option.getD_none]

/-- The store of a bank of column zero and a bank whose key `i*size+k` holds word `k` of row `i`.
A word past the end of a row reads as zero and never as the next row. -/
noncomputable def store (zero cells : Bank) (size step : Nat) : Store :=
  ⟨step,zero.get,fun i k ↦ bif Nat.blt k size then cells.get (Nat.add (Nat.mul i size) k) else 0⟩

/-- Row `i` is below the height and all its words are stored. -/
noncomputable def keeps (cells : Bank) (size height i : Nat) : Bool :=
  Nat.blt i height && every size fun k ↦ (cells.find (Nat.add (Nat.mul i size) k)).isSome

theorem keeps_lt {cells : Bank} {size height i : ℕ} (ok : cells.keeps size height i = true) :
    i < height := by
  simp only [keeps,Bool.and_eq_true,Nat.blt_eq] at ok
  exact ok.1

/-- What `keeps` promises: every column in range reads a word that is stored. -/
theorem keeps_word {cells : Bank} {size step height i j : ℕ}
    (ok : cells.keeps size height i = true) (pos : 0 < step) (hj : j < size*step) :
    ∃ w, cells.find (i*size+j/step) = some w := by
  simp only [keeps,Bool.and_eq_true,Grid.every_iff,Option.isSome_iff_exists] at ok
  exact ok.2 (j/step) (by rwa [Nat.div_lt_iff_lt_mul pos])

end Bank

/-! ## Packed addresses

One number of 563 bits for each row and each column: the length in 5 bits, 18 digits of 5 bits,
two lists of 19 addresses with 12 bits each, and the axis of a column in 12 bits. -/

def field (w at_ bits : Nat) : Nat := Nat.mod (Nat.shiftRight w at_) (Nat.pow 2 bits)

def digits (w n : Nat) : Code :=
  (List.range n).foldr (fun k rest ↦ atNat (field w (Nat.add 5 (Nat.mul 5 k)) 5) fun d ↦ d :: rest) []

def unpack (w : Nat) : Line :=
  ⟨digits w (field w 0 5),fun k ↦ field w (Nat.add 95 (Nat.mul 12 k)) 12,
    fun k ↦ field w (Nat.add 323 (Nat.mul 12 k)) 12⟩

/-- The addresses of a chart from two banks. The cells come from a store. -/
noncomputable def frame (height breadth : Nat) (rows cols : Bank) : Grid :=
  ⟨height,breadth,fun i ↦ unpack (rows.get i),fun j ↦ unpack (cols.get j),
    fun j ↦ field (cols.get j) 551 12,fun _ _ ↦ ⟨⟨0,0⟩,⟨0,0⟩⟩⟩

end Domino.Checker.Direct.Chart
