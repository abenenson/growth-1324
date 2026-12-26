module

public import Growth1324.Lower.Finite.Prices.Quotes.ShardPages

/-! # Full pages: the exact price of 64 lanes, with one multiplication for each field

The budgets and coordinates of 64 partners are cut out once and put into words with 192 bits a lane, and one
multiplication then serves all lanes of a page. Each lane cuts its three numbers and evaluates the exponential.

`row_eq` proves that this test is `guardRow` on the computed page when the list of the page names every
lane. The list is a premise, so a bulk run needs no stored list. `sweep` runs over many rows of one partner page.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Full
open Checker.Direct.Chart (Bank atNat atNat_eq)
open Shard Shard.Cut
open Tier (pack pack_mul pack_add pack_digit pack_congr pack_zero)

/-! ## Definitions -/

/-- The numbers `g 0, …, g (m-1)` with `w` bits for each. -/
def gather {α : Type} (w : Nat) (g : Nat → Nat) (f : Nat → α) : Nat → Nat → α
  | 0,a => f a
  | k+1,a => atNat (g k) fun v ↦ atNat (Nat.add (Nat.shiftLeft a w) v) fun a ↦ gather w g f k a

/-- The scores of all lanes plus `2^128`. `G` is `2^63*(X+Y)` and `one` has a one in each lane. -/
def turn (a c X Y G one : Nat) : Nat :=
  Nat.sub (Nat.add (Nat.add (Nat.mul a X) (Nat.mul c Y))
    (Nat.mul (Nat.sub 510423550381407695195061911147652317184 (Nat.shiftLeft (Nat.add a c) 63)) one)) G

/-- The exact test of one lane: a score plus `2^128`, the product of the budgets and the quote times `10^32`. -/
def lane (t w u : Nat) : Bool :=
  bif Nat.ble 340282366920938463463374607431768211456 t then
    atNat (Nat.sub t 340282366920938463463374607431768211456) fun v ↦
      Nat.ble v 320000000000000000 && Nat.ble (Nat.mul w (Checker.squareSix (Checker.positiveGrid v))) u
  else atNat (Nat.sub 340282366920938463463374607431768211456 t) fun v ↦
    Nat.ble v 320000000000000000 && Nat.ble (Nat.mul w (Checker.squareSix (Checker.negativeGrid v))) u

/-- Four words for the partner page, giving its coordinates `X`, `Y`, budgets `B` and `G = 2^63*(X+Y)`. -/
def words {α : Type} (r : Nat) (f : Nat → Nat → Nat → Nat → α) : α :=
  gather 192 (fun j ↦ slice r (Nat.add 4096 (Nat.mul 64 j)) 64) (fun X ↦
    gather 192 (fun j ↦ slice r (Nat.add 8192 (Nat.mul 64 j)) 64) (fun Y ↦
      gather 192 (fun j ↦ slice r (Nat.mul 64 j) 64) (fun B ↦
        atNat (Nat.shiftLeft (Nat.add X Y) 63) fun G ↦ f X Y B G) 64 0) 64 0) 64 0

/-- Budget and coordinates of row `i`, as they are stored. -/
noncomputable def raw {α : Type} (P : Bank) (i : Nat) (f : Nat → Nat → Nat → α) : α :=
  atNat (atNat (Nat.div i 64) P.get) fun r ↦ atNat (Nat.mul 64 (Nat.mod i 64)) fun k ↦
    atNat (slice r k 64) fun b ↦ atNat (slice r (Nat.add 4096 k) 64) fun a ↦
      atNat (slice r (Nat.add 8192 k) 64) fun c ↦ f b a c

/-- One page of one row. `source` gives the word of its 64 quotes. -/
def row (test : Nat → Nat → Nat → Bool) (source : (Nat → Bool) → Bool) (X Y B G one b a c : Nat) : Bool :=
  source fun V ↦
    atNat (Nat.mul 100000000000000000000000000000000 V) fun U ↦ atNat (Nat.mul b B) fun W ↦
      atNat (turn a c X Y G one) fun T ↦ Matched.every 64 fun j ↦ atNat (Nat.mul 192 j) fun k ↦
        atNat (slice T k 192) fun t ↦ atNat (slice W k 192) fun w ↦ atNat (slice U k 192) fun u ↦ test t w u

/-- The quotes of a page in one word, computed. -/
noncomputable def fresh (q : Bank) (i n : Nat) (f : Nat → Bool) : Bool := quotes q i n fun g ↦ gather 192 g f 64 0

/-- The tests of `m` rows from row `i` on. -/
def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0,_ => true
  | m+1,i => f i && atNat (Nat.succ i) fun j ↦ span f m j

/-- Partner page `n` in the rows `lo, …, lo+m-1`, with the words of the partner page made once. -/
noncomputable def sweepWith (test : Nat → Nat → Nat → Bool) (q P : Bank) (n lo m : Nat) : Bool :=
  gather 192 (fun _ ↦ 1) (fun one ↦ atNat (P.get n) fun r ↦ words r fun X Y B G ↦
    span (fun i ↦ raw P i fun b a c ↦ row test (fresh q i n) X Y B G one b a c) m lo) 64 0

noncomputable def sweep (q P : Bank) (n lo m : Nat) : Bool := sweepWith lane q P n lo m

theorem span_get {f : ℕ → Bool} {m : ℕ} : ∀ {lo i : ℕ}, span f m lo = true → lo ≤ i → i < lo+m →
    f i = true := by
  induction m with
  | zero => intro lo i _ a b; omega
  | succ m ih =>
    intro lo i ok a b
    simp only [span,atNat_eq,Bool.and_eq_true] at ok
    rcases Nat.eq_or_lt_of_le a with e|h
    · rw [← e]
      exact ok.1
    · exact ih ok.2 h (by omega)

/-! ## Cutting and packing -/

theorem slice_eq (w a n : ℕ) : slice w a n = w / 2^a % 2^n := by
  change (w >>> a) % 2^n = _
  rw [Nat.shiftRight_eq_div_pow]

theorem slice_lt (w a n : ℕ) : slice w a n < 2^n := by
  rw [slice_eq]
  exact Nat.mod_lt _ (Nat.two_pow_pos n)

theorem slice_slice {r s n a w : ℕ} (h : a+w ≤ n) : slice (slice r s n) a w = slice r (s+a) w := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [slice_eq,← Nat.shiftRight_eq_div_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases hi : i < w
  · have lt : a+i < n := by omega
    simp only [hi,lt,decide_true,Bool.true_and,Nat.add_assoc]
  · simp only [hi,decide_false,Bool.false_and]

theorem field_eq (z w j : ℕ) : Matched.field z w j = slice z (w*j) w := by
  rw [slice_eq]
  change Nat.land (z >>> (w*j)) (2^w-1) = _
  rw [Tier.land_mask,Nat.shiftRight_eq_div_pow]

theorem field_zero (w j : ℕ) : Matched.field 0 w j = 0 := by
  rw [field_eq,slice_eq,Nat.zero_div,Nat.zero_mod]

theorem gather_eq {α : Type} (w : ℕ) (g : ℕ → ℕ) (f : ℕ → α) (m a : ℕ) :
    gather w g f m a = f (a*2^(w*m)+pack w g m) := by
  induction m generalizing a with
  | zero => simp only [gather,pack,Nat.mul_zero,pow_zero,Nat.mul_one,Nat.add_zero]
  | succ k ih =>
    have e : Nat.add (Nat.shiftLeft a w) (g k) = a*2^w+g k := by
      rw [← Nat.shiftLeft_eq]
      rfl
    simp only [gather,atNat_eq,ih,pack,e]
    congr 1
    rw [Nat.mul_succ,pow_add]
    ring

theorem gather_zero {α : Type} (w : ℕ) (g : ℕ → ℕ) (f : ℕ → α) (m : ℕ) :
    gather w g f m 0 = f (pack w g m) := by
  rw [gather_eq,Nat.zero_mul,Nat.zero_add]

theorem cut_pack {w n j : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j < 2^w) (hj : j < n) :
    slice (pack w f n) (w*j) w = f j := by
  rw [slice_eq,pack_digit h hj]

theorem pack_sub {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, g j ≤ f j) :
    pack w f n - pack w g n = pack w (fun j ↦ f j - g j) n := by
  have e : pack w (fun j ↦ f j - g j) n + pack w g n = pack w f n := by
    rw [pack_add]
    exact pack_congr fun j hj ↦ Nat.sub_add_cancel (h j hj)
  omega

/-! ## The score -/

/-- The score of one lane plus `2^128`, in natural numbers. -/
def turned (x y a c : ℕ) : ℕ := a*x+c*y+(3*2^127-2^63*(a+c))-2^63*(x+y)

theorem corner_low {u v : ℕ} (hu : u < 2^64) (hv : v < 2^64) : 2^63*u+2^63*v ≤ u*v+2^127 := by
  have a : (0:ℤ) ≤ u*v := by positivity
  have b : (0:ℤ) ≤ (2^64-u)*(2^64-v) := mul_nonneg (by zify at hu; linarith) (by zify at hv; linarith)
  zify
  nlinarith

theorem turned_spec {x y a c : ℕ} (hx : x < 2^64) (hy : y < 2^64) (ha : a < 2^64) (hc : c < 2^64) :
    2^63*(x+y) ≤ a*x+c*y+(3*2^127-2^63*(a+c)) ∧ turned x y a c < 2^192 ∧
      ((turned x y a c : ℕ):ℤ) = signed x*signed a+signed y*signed c+340282366920938463463374607431768211456 := by
  have s (u : ℕ) : signed u = (u:ℤ)-2^63 := by
    unfold signed
    rw [Int.subNatNat_eq_coe]
    norm_num
  have p := corner_low ha hx
  have q := corner_low hc hy
  have l : a*x < 2^64*2^64 := Nat.mul_lt_mul'' ha hx
  have m : c*y < 2^64*2^64 := Nat.mul_lt_mul'' hc hy
  have e : turned x y a c+2^63*(x+y)+2^63*(a+c) = a*x+c*y+3*2^127 := by
    unfold turned
    generalize a*x = A at *
    generalize c*y = C at *
    omega
  refine ⟨?_,?_,?_⟩
  · generalize a*x = A at *
    generalize c*y = C at *
    omega
  · generalize a*x = A at *
    generalize c*y = C at *
    omega
  · have z : ((turned x y a c : ℕ):ℤ)+2^63*(x+y)+2^63*(a+c) = a*x+c*y+3*2^127 := by exact_mod_cast e
    rw [s,s,s,s]
    linear_combination z

theorem turn_eq {x y : ℕ → ℕ} {a c n : ℕ} (hx : ∀ j, x j < 2^64) (hy : ∀ j, y j < 2^64) (ha : a < 2^64)
    (hc : c < 2^64) : turn a c (pack 192 x n) (pack 192 y n) (Nat.shiftLeft (Nat.add (pack 192 x n) (pack 192 y n)) 63)
      (pack 192 (fun _ ↦ 1) n) = pack 192 (fun j ↦ turned (x j) (y j) a c) n := by
  have k (u : ℕ) : Nat.shiftLeft u 63 = 2^63*u := by
    rw [Nat.mul_comm,← Nat.shiftLeft_eq]
    rfl
  change (a*pack 192 x n+c*pack 192 y n+(510423550381407695195061911147652317184-Nat.shiftLeft (a+c) 63)*
    pack 192 (fun _ ↦ 1) n)-Nat.shiftLeft (pack 192 x n+pack 192 y n) 63 = _
  rw [k,k,pack_add,pack_mul,pack_mul,pack_mul,pack_mul,pack_add,pack_add,
    pack_sub fun j _ ↦ by
      have h := (turned_spec (hx j) (hy j) ha hc).1
      norm_num at h ⊢
      exact h]
  refine pack_congr fun j _ ↦ ?_
  unfold turned
  norm_num

/-! ## One lane -/

theorem lane_iff {t w u : ℕ} {z : ℤ} (h : (t:ℤ) = z+340282366920938463463374607431768211456) :
    lane t w u = true ↔ z.natAbs ≤ 320000000000000000 ∧ w*Matched.expUp z ≤ u := by
  rw [expUp_eq,← Checker.fastGrid_eq]
  unfold lane Checker.fastGrid
  simp only [atNat_eq]
  cases b : Nat.ble 340282366920938463463374607431768211456 t with
  | true =>
    have le := Nat.le_of_ble_eq_true b
    have n : ¬ z < 0 := by omega
    have e : Nat.sub t 340282366920938463463374607431768211456 = z.natAbs := by
      change t-340282366920938463463374607431768211456 = _
      omega
    rw [Bool.cond_true,ite_eq_right n,e,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq]
    rfl
  | false =>
    have lt : t < 340282366920938463463374607431768211456 := by
      by_contra x
      rw [Nat.ble_eq.mpr (Nat.le_of_not_lt x)] at b
      exact Bool.false_ne_true b.symm
    have n : z < 0 := by omega
    have e : Nat.sub 340282366920938463463374607431768211456 t = z.natAbs := by
      change 340282366920938463463374607431768211456-t = _
      omega
    rw [Bool.cond_false,ite_eq_left n,e,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq]
    rfl

/-- The common factor of rate and credit cancels. -/
theorem price_iff (f b e v s : ℕ) :
    rowRate f 1*b*e+(Matched.B+Matched.penalty)*0*Matched.D^3 ≤
      Matched.B*(v*2^37)*Matched.D^3+0*s*Matched.Axes.S*Matched.B*1 ↔
        f*b*e ≤ 100000000000000000000000000000000*v := by
  have pos : 0 < Matched.D*Matched.Axes.S*Matched.B := by decide
  have l : rowRate f 1*b*e+(Matched.B+Matched.penalty)*0*Matched.D^3 =
      Matched.D*Matched.Axes.S*Matched.B*(f*b*e) := by
    unfold rowRate
    ring
  have two : (2:ℕ)^37 = Matched.Axes.S := rfl
  have ten : 100000000000000000000000000000000 = Matched.D*Matched.D := by decide
  have r : Matched.B*(v*2^37)*Matched.D^3+0*s*Matched.Axes.S*Matched.B*1 =
      Matched.D*Matched.Axes.S*Matched.B*(100000000000000000000000000000000*v) := by
    rw [two,ten]
    ring
  rw [l,r]
  exact Nat.mul_le_mul_left_iff pos

/-- The fast test of a lane is the exact test on the numbers of the page. -/
theorem lane_alone {c : Column} {p : Page} {j t b v : ℕ} (plus : Matched.field p.plus 192 j = v*2^37)
    (minus : p.minus = 0) (single : p.single = 0) (budget : Matched.field p.budget 64 j = b)
    (h : (t:ℤ) = p.score c j+340282366920938463463374607431768211456) :
    lane t (c.budget*b) (100000000000000000000000000000000*v) =
      alone (rowRate c.budget 1) (ofPage 1 c p j) := by
  apply Bool.eq_iff_iff.mpr
  rw [lane_iff h]
  unfold alone ofPage
  rw [old_iff]
  unfold Page.debit Page.credit
  rw [plus,minus,single,budget,field_zero,field_zero,price_iff]
  exact Iff.rfl

/-! ## One row -/

theorem beq_of {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  subst h
  exact Nat.beq_refl a

theorem every_congr {n : ℕ} {f g : ℕ → Bool} (h : ∀ j < n, f j = g j) :
    Matched.every n f = Matched.every n g := by
  apply Bool.eq_iff_iff.mpr
  simp only [Matched.every,List.all_eq_true,List.mem_range]
  exact ⟨fun x j hj ↦ (h j hj).symm.trans (x j hj),fun x j hj ↦ (h j hj).trans (x j hj)⟩

set_option exponentiation.threshold 512 in
theorem spread_pack (g : ℕ → ℕ) (m p c : ℕ) : spreadVal g m p c =
    (p*2^(192*m)+pack 192 (fun j ↦ g j*2^37) m,
      c*2^(352*m)+pack 352 (fun j ↦ g j*10000000000000000*2^72) m) := by
  induction m generalizing p c with
  | zero => simp only [spreadVal,spread,pack,Nat.mul_zero,pow_zero,Nat.mul_one,Nat.add_zero]
  | succ k ih =>
    have a : Nat.add (Nat.shiftLeft p 192) (Nat.shiftLeft (g k) 37) = p*2^192+g k*2^37 := by
      rw [← Nat.shiftLeft_eq,← Nat.shiftLeft_eq]
      rfl
    have b : Nat.add (Nat.shiftLeft c 352) (Nat.shiftLeft (Nat.mul (g k) 10000000000000000) 72) =
        c*2^352+g k*10000000000000000*2^72 := by
      rw [← Nat.shiftLeft_eq,← Nat.shiftLeft_eq]
      rfl
    have s : spreadVal g (k+1) p c = spreadVal g k (Nat.add (Nat.shiftLeft p 192) (Nat.shiftLeft (g k) 37))
        (Nat.add (Nat.shiftLeft c 352) (Nat.shiftLeft (Nat.mul (g k) 10000000000000000) 72)) := by
      simp only [spreadVal,spread,atNat_eq]
    rw [s,a,b,ih]
    simp only [pack]
    refine Prod.ext ?_ ?_
    · rw [show 192*(k+1) = 192*k+192 from rfl,pow_add]
      ring
    · rw [show 352*(k+1) = 352*k+352 from rfl,pow_add]
      ring

theorem computed_page (q P L : Bank) (c : Column) (i n m : ℕ) : computedVal q P L c i n m =
    (⟨m,(spreadVal (quotesVal q i n) m 0 0).1,0,slice (P.get n) 0 4096,slice (P.get n) 4096 4096,
        slice (P.get n) 8192 4096,0⟩,
      ⟨m,Nat.shiftLeft c.budget 72,(spreadVal (quotesVal q i n) m 0 0).2,0,slice (P.get n) 12288 3456,
        scoresVal c ⟨m,(spreadVal (quotesVal q i n) m 0 0).1,0,slice (P.get n) 0 4096,
          slice (P.get n) 4096 4096,slice (P.get n) 8192 4096,0⟩ m 0,
        listedVal (L.get (Nat.add (Nat.mul 38 i) n)) m []⟩) := by
  simp only [computedVal,computed,finish,atNat_eq,quotes_eq,spread_eq,scores_eq,listed_eq,id]

theorem quote_lt (q : Bank) (i n k : ℕ) : quotesVal q i n k < 2^80 := by
  simp only [quotesVal,quotes,atNat_eq]
  cases Nat.ble (Nat.add (Nat.mul 64 n) 63) i with
  | true => exact slice_lt _ _ _
  | false =>
    simp only [Bool.cond_false,id,pair]
    cases Nat.ble (Nat.add (Nat.mul 64 n) k) i with
    | true =>
      simp only [Bool.cond_true,quote,atNat_eq]
      exact slice_lt _ _ _
    | false =>
      simp only [Bool.cond_false,quote,atNat_eq]
      exact slice_lt _ _ _

theorem listed_full : listedVal 18446744073709551615 64 [] = List.range 64 := by decide +kernel

/-- With every lane on the list the bulk comparison says nothing. -/
theorem bulk_full (A B : ℕ) : Tier.rowTest 351 64 A B (List.range 64) = true := by
  have e : Tier.excused 351 (List.range 64) = Tier.tops 351 64 := by decide +kernel
  simp only [Tier.rowTest,Tier.once_eq,e]
  apply beq_of
  generalize Tier.tops 351 64 = G
  apply Nat.eq_of_testBit_eq
  intro i
  change ((_ &&& G) ||| G).testBit i = G.testBit i
  rw [Nat.testBit_or,Nat.testBit_and]
  cases G.testBit i
  · rw [Bool.and_false,Bool.or_false]
  · rw [Bool.or_true]

set_option exponentiation.threshold 512 in
/-- For 64 lanes with every lane listed, the specified rate and packed credit, bounded budgets and quotes and zero debit, `guardRow` reduces to the exact lane tests. -/
theorem guard_full {Cs Fs : ℕ} {c : Column} {p : Page} {d : Tier.Cost.Cells} {g : ℕ → ℕ} (pn : p.n = 64)
    (dn : d.n = 64) (miss : d.miss = List.range 64) (rate : d.rate = c.budget*2^72) (cb : c.budget < 2^64)
    (credit : d.credit = pack 352 (fun j ↦ g j*10000000000000000*2^72) 64) (hg : ∀ j, g j < 2^80)
    (debit : d.debit = 0) : guardRow 64 Cs Fs 1 c p d =
      Matched.every 64 fun j ↦ alone (rowRate c.budget 1) (ofPage 1 c p j) := by
  have mem (j : ℕ) (hj : j < 64) : d.miss.contains j = true := by
    rw [miss]
    exact List.contains_iff_mem.mpr (List.mem_range.mpr hj)
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro ok
    have page := (guardRow_elim ok).2.2.2.2
    simp only [pageRow,Bool.and_eq_true] at page
    have each := (ties_elim page.2.2.2.2.2).2.2
    simp only [Matched.every,List.all_eq_true,List.mem_range]
    intro j hj
    rcases each j (by rw [pn]; exact hj) with ⟨out,_⟩|h
    · rw [mem j hj] at out
      cases out
    · exact h
  · intro ok
    simp only [Matched.every,List.all_eq_true,List.mem_range] at ok
    have small (j : ℕ) : g j*10000000000000000*2^72 < 2^210 := by
      have h := hg j
      omega
    have fine (j : ℕ) : g j*10000000000000000*2^72 < 2^343 :=
      (small j).trans_le (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    have wide (j : ℕ) : g j*10000000000000000*2^72 < 2^352 :=
      (small j).trans_le (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    have cell (j : ℕ) (hj : j < 64) : d.column.credit j = g j*10000000000000000*2^72 := by
      change (d.credit >>> (352*j)) % 2^343 = _
      rw [credit,Nat.shiftRight_eq_div_pow,
        ← Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by norm_num : 343 ≤ 352)),pack_digit (fun j _ ↦ wide j) hj]
      exact Nat.mod_eq_of_lt (fine j)
    have none (j : ℕ) : d.column.debit j = 0 := by
      change (d.debit >>> (352*j)) % 2^342 = 0
      rw [debit,Nat.zero_shiftRight,Nat.zero_mod]
    simp only [guardRow,Bool.and_eq_true]
    refine ⟨rfl,beq_of pn,?_,?_,?_⟩
    · unfold rangeOk
      rw [pn]
      simp only [Matched.every,List.all_eq_true,List.mem_range,Nat.ble_eq]
      exact fun j hj ↦ (old_iff.mp (ok j hj)).1
    · unfold tiedOk
      rw [pn]
      simp only [Matched.every,List.all_eq_true,List.mem_range]
      intro j hj
      rw [mem j hj,Bool.true_or]
    · simp only [pageRow,Bool.and_eq_true]
      refine ⟨beq_of (dn.trans pn.symm),?_,beq_of ?_,beq_of ?_,?_,?_⟩
      · unfold Tier.Cost.fitsOk
        rw [rate]
        exact Nat.ble_eq.mpr (show c.budget*2^72+1 ≤ 2^239 by omega)
      · rw [dn]
        exact credit.trans (pack_congr fun j hj ↦ (cell j hj).symm)
      · rw [debit,dn,pack_congr fun j _ ↦ none j,pack_zero]
      · change Tier.rowTest 351 d.n _ _ d.miss = true
        rw [dn,miss]
        exact bulk_full _ _
      · simp only [pageTies,ties,Bool.and_eq_true]
        refine ⟨rfl,Nat.ble_eq.mpr ?_,?_⟩
        · rw [rate_split,rate,storedRate,Nat.mul_one]
        · rw [pn]
          simp only [Matched.every,List.all_eq_true,List.mem_range]
          intro j hj
          rw [ok j hj,Bool.or_true]

theorem words_eq {α : Type} (r : ℕ) (f : ℕ → ℕ → ℕ → ℕ → α) : words r f =
    f (pack 192 (fun j ↦ slice r (Nat.add 4096 (Nat.mul 64 j)) 64) 64)
      (pack 192 (fun j ↦ slice r (Nat.add 8192 (Nat.mul 64 j)) 64) 64)
      (pack 192 (fun j ↦ slice r (Nat.mul 64 j) 64) 64)
      (Nat.shiftLeft (Nat.add (pack 192 (fun j ↦ slice r (Nat.add 4096 (Nat.mul 64 j)) 64) 64)
        (pack 192 (fun j ↦ slice r (Nat.add 8192 (Nat.mul 64 j)) 64) 64)) 63) := by
  simp only [words,gather_zero,atNat_eq]

theorem raw_eq {α : Type} (P : Bank) (i : ℕ) (f : ℕ → ℕ → ℕ → α) : raw P i f =
    f (slice (P.get (Nat.div i 64)) (Nat.mul 64 (Nat.mod i 64)) 64)
      (slice (P.get (Nat.div i 64)) (Nat.add 4096 (Nat.mul 64 (Nat.mod i 64))) 64)
      (slice (P.get (Nat.div i 64)) (Nat.add 8192 (Nat.mul 64 (Nat.mod i 64))) 64) := by
  simp only [raw,atNat_eq]

theorem own_raw (P : Bank) (i : ℕ) : ownVal P i =
    ⟨slice (P.get (Nat.div i 64)) (Nat.mul 64 (Nat.mod i 64)) 64,
      signed (slice (P.get (Nat.div i 64)) (Nat.add 4096 (Nat.mul 64 (Nat.mod i 64))) 64),
      signed (slice (P.get (Nat.div i 64)) (Nat.add 8192 (Nat.mul 64 (Nat.mod i 64))) 64),0,[]⟩ := by
  simp only [ownVal,own,atNat_eq,forceInt_eq,id]

/-- The test of one row on one page, as `sweep` runs it. -/
noncomputable def rowTest (q P : Bank) (i n : Nat) : Bool :=
  words (P.get n) fun X Y B G ↦ raw P i fun b a c ↦
    row lane (fresh q i n) X Y B G (pack 192 (fun _ ↦ 1) 64) b a c

set_option exponentiation.threshold 512 in
/-- **Equality.** When the list names every lane, the packed test of a row is the test `guardRow` of the
computed page. -/
theorem row_eq (Cs Fs : ℕ) {q P L : Bank} {i n : ℕ} (ps : List Page)
    (full : L.get (Nat.add (Nat.mul 38 i) n) = 18446744073709551615) : rowTest q P i n =
      guardRow 64 Cs Fs 1 {ownVal P i with pages := ps} (computedVal q P L (ownVal P i) i n 64).1
        (computedVal q P L (ownVal P i) i n 64).2 := by
  rw [rowTest,words_eq,raw_eq]
  simp only [row,atNat_eq]
  simp only [fresh,quotes_eq,gather_zero]
  have g80 := quote_lt q i n
  have cb : (ownVal P i).budget < 2^64 := by
    rw [own_raw]
    exact slice_lt _ _ _
  have list : listedVal (L.get (Nat.add (Nat.mul 38 i) n)) 64 [] = List.range 64 := by
    rw [full]
    exact listed_full
  have credit : (spreadVal (quotesVal q i n) 64 0 0).2 =
      pack 352 (fun j ↦ quotesVal q i n j*10000000000000000*2^72) 64 := by
    rw [spread_pack]
    change 0*_+pack 352 _ 64 = _
    rw [Nat.zero_mul,Nat.zero_add]
  have rate : Nat.shiftLeft (ownVal P i).budget 72 = (ownVal P i).budget*2^72 := by
    rw [← Nat.shiftLeft_eq]
    rfl
  have page := guard_full (Cs := Cs) (Fs := Fs) (c := {ownVal P i with pages := ps}) (g := quotesVal q i n)
    (p := (computedVal q P L (ownVal P i) i n 64).1) (d := (computedVal q P L (ownVal P i) i n 64).2)
    (by rw [computed_page]) (by rw [computed_page]) (by rw [computed_page]; exact list)
    (by rw [computed_page]; exact rate) cb (by rw [computed_page]; exact credit) g80 (by rw [computed_page])
  rw [page]
  refine every_congr fun j hj ↦ ?_
  have x64 (j : ℕ) : slice (P.get n) (Nat.add 4096 (Nat.mul 64 j)) 64 < 2^64 := slice_lt _ _ _
  have y64 (j : ℕ) : slice (P.get n) (Nat.add 8192 (Nat.mul 64 j)) 64 < 2^64 := slice_lt _ _ _
  have a64 := slice_lt (P.get (Nat.div i 64)) (Nat.add 4096 (Nat.mul 64 (Nat.mod i 64))) 64
  have c64 := slice_lt (P.get (Nat.div i 64)) (Nat.add 8192 (Nat.mul 64 (Nat.mod i 64))) 64
  have b64 := slice_lt (P.get (Nat.div i 64)) (Nat.mul 64 (Nat.mod i 64)) 64
  have w192 (j : ℕ) : slice (P.get (Nat.div i 64)) (Nat.mul 64 (Nat.mod i 64)) 64*
      slice (P.get n) (Nat.mul 64 j) 64 < 2^192 :=
    (Nat.mul_lt_mul'' b64 (slice_lt _ _ _)).trans_le (by norm_num)
  have u192 (j : ℕ) : 100000000000000000000000000000000*quotesVal q i n j < 2^192 := by
    have h := g80 j
    omega
  have t192 (j : ℕ) := (turned_spec (x64 j) (y64 j) a64 c64).2.1
  have e1 := cut_pack (fun j _ ↦ t192 j) hj
  have e2 := cut_pack (fun j _ ↦ w192 j) hj
  have e3 := cut_pack (fun j _ ↦ u192 j) hj
  rw [turn_eq x64 y64 a64 c64]
  change lane (slice _ (192*j) 192) (slice (_*pack 192 _ 64) (192*j) 192) (slice (_*pack 192 _ 64) (192*j) 192) = _
  rw [pack_mul,pack_mul,e1,e2,e3]
  have cutx (s : ℕ) : Matched.field (slice (P.get n) s 4096) 64 j = slice (P.get n) (s+64*j) 64 := by
    rw [field_eq,slice_slice (by omega)]
  have same : (ownVal P i).budget = slice (P.get (Nat.div i 64)) (Nat.mul 64 (Nat.mod i 64)) 64 := by rw [own_raw]
  rw [← same]
  refine lane_alone (c := {ownVal P i with pages := ps}) ?_ ?_ ?_ ?_ ?_
  · rw [computed_page]
    change Matched.field (spreadVal (quotesVal q i n) 64 0 0).1 192 j = _
    rw [spread_pack,field_eq]
    change slice (0*_+pack 192 _ 64) _ _ = _
    rw [Nat.zero_mul,Nat.zero_add]
    exact cut_pack (fun j _ ↦ by have h := g80 j; omega) hj
  · rw [computed_page]
  · rw [computed_page]
  · rw [computed_page]
    exact (cutx 0).trans (by rw [Nat.zero_add]; rfl)
  · rw [(turned_spec (x64 j) (y64 j) a64 c64).2.2,computed_page,own_raw]
    change _ = signed (Matched.field (slice (P.get n) 4096 4096) 64 j)*_+
      signed (Matched.field (slice (P.get n) 8192 4096) 64 j)*_+_
    rw [cutx,cutx]
    rfl

/-! ## A whole shard -/

theorem packs_of {Cs Fs : ℕ} {val : Value} {P : Bank} {is : List ℕ} {ns : List (ℕ × ℕ)} (four : is.length = 4)
    (some : 1 ≤ (ns.map Prod.snd).sum) (len : ∀ c i n m, (val c i n m).1.n = m) (short : ∀ x ∈ ns, x.2 ≤ 64)
    (ok : ∀ i ∈ is, ∀ x ∈ ns, ∀ ps, guardRow x.2 Cs Fs 1 {ownVal P i with pages := ps}
      (val (ownVal P i) i x.1 x.2).1 (val (ownVal P i) i x.1 x.2).2 = true) :
    packsOk Cs Fs [packVal val P is ns] = true := by
  have pages (c c' : Column) (i : ℕ) (ms : List (ℕ × ℕ)) (h : ∀ x ∈ ms, guardRow x.2 Cs Fs 1 c'
      (val c i x.1 x.2).1 (val c i x.1 x.2).2 = true) : pagesOk Cs Fs 1 c' (ms.map Prod.snd)
        ((ms.map fun x ↦ val c i x.1 x.2).map Prod.fst) ((ms.map fun x ↦ val c i x.1 x.2).map Prod.snd) = true := by
    induction ms with
    | nil => rfl
    | cons x r ih =>
      simp only [List.map_cons,pagesOk,Bool.and_eq_true]
      exact ⟨h x List.mem_cons_self,ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)⟩
  let T (i : ℕ) := tie (ownVal P i) (ns.map fun x ↦ val (ownVal P i) i x.1 x.2)
  have cols (js : List ℕ) (h : ∀ i ∈ js, i ∈ is) : colsOk (ns.map Prod.snd) Cs Fs 1
      ((js.map T).map Prod.fst) ((js.map T).map Prod.snd) = true := by
    induction js with
    | nil => rfl
    | cons i r ih =>
      simp only [List.map_cons,colsOk,Bool.and_eq_true]
      exact ⟨pages _ _ i ns fun x hx ↦ ok i (h i List.mem_cons_self) x hx _,
        ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)⟩
  have shape : (⟨1,(is.map T).map Prod.fst⟩ : Shard).check (ns.map Prod.snd).sum (fun _ _ _ _ ↦ true) = true := by
    simp only [Shard.check,Bool.and_eq_true,List.all_eq_true]
    refine ⟨beq_of (by rw [List.length_map,List.length_map,four]),fun c hc ↦ ?_⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    refine ⟨beq_of ?_,fun p hp ↦ ?_⟩
    · change ((((ns.map fun x ↦ val (ownVal P i) i x.1 x.2).map Prod.fst).map Page.n).sum) = _
      rw [List.map_map,List.map_map]
      exact congrArg List.sum (List.map_congr_left fun x _ ↦ len _ _ _ _)
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      refine ⟨Nat.ble_eq.mpr (by rw [len]; exact short x hx),?_⟩
      simp only [Matched.every,List.all_eq_true]
      intro j _
      simp only [Page.lane,force_eq,forceInt_eq]
  change (guardShard (ns.map Prod.snd) Cs Fs ⟨1,(is.map T).map Prod.fst⟩ ((is.map T).map Prod.snd) && true) = true
  rw [Bool.and_true]
  simp only [guardShard,Bool.and_eq_true]
  exact ⟨rfl,Nat.ble_eq.mpr some,shape,cols is fun _ h ↦ h⟩

/-! ## Many rows -/

/-- Every row of an accepted sweep passes the test of its page. -/
theorem sweep_get {q P : Bank} {n lo m i : ℕ} (ok : sweep q P n lo m = true) (a : lo ≤ i) (b : i < lo+m) :
    rowTest q P i n = true := by
  simp only [sweep,sweepWith,gather_zero,atNat_eq,words_eq] at ok
  have h := span_get (i := i) ok a b
  beta_reduce at h
  rw [rowTest,words_eq]
  exact h

end Domino.Motif.PageCells.Full
