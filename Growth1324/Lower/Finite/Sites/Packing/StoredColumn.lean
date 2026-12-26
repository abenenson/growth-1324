module

public import Growth1324.Lower.Finite.Sites.Packing.PackedArithmetic
public import Growth1324.Lower.Finite.Sites.SiteRecord

/-! # A stored column from its numbers

`bookOf f n` is the column of `SiteRecord` that holds `f 0, …, f (n-1)`. It passes `Book.ok` if all these numbers are
positive and below `2^63`, and its word `i` is `f i`. It gives each of eighty sites its own columns from words that
hold all of them. It stands in statements only and is never evaluated. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes

private theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : Matched.force n f = f n := Shard.force_eq n f

def pagesOf (f : ℕ → ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | c+1, i, n => if n = 0 then [] else pack 64 (min n 64) (fun j ↦ f (i+j))::pagesOf f c (i+64) (n-64)

def chaptersOf (f : ℕ → ℕ) : ℕ → ℕ → ℕ → Book
  | 0, _, _ => []
  | c+1, i, n => if n = 0 then [] else pagesOf f 32 i (min n 2048)::chaptersOf f c (i+2048) (n-2048)

def bookOf (f : ℕ → ℕ) (n : ℕ) : Book := chaptersOf f (n/2048+1) 0 n

variable {f : ℕ → ℕ}

/-- Positive words of 63 bits. -/
def Words (f : ℕ → ℕ) (i n : ℕ) : Prop := ∀ j < n, 0 < f (i+j) ∧ f (i+j) < 2^63

private theorem Words.tail {i n : ℕ} (h : Words f i n) (k : ℕ) : Words f (i+k) (n-k) := fun j hj ↦ by
  rw [Nat.add_assoc]
  exact h (k+j) (by omega)

private theorem field_lane (x j : ℕ) : Matched.field x 64 j = lane 64 x j := by
  change (x >>> (64*j)) &&& (2^64-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  rfl

private theorem page_field {i w : ℕ} (h : Words f i w) {j : ℕ} (hj : j < w) :
    Matched.field (pack 64 w fun j ↦ f (i+j)) 64 j = f (i+j) := by
  rw [field_lane]
  exact lane_pack (f := fun j ↦ f (i+j)) (fun j hj ↦ (h j hj).2.trans (by norm_num)) hj

private theorem page_ok {i w : ℕ} (h : Words f i w) : Book.pageOk (pack 64 w fun j ↦ f (i+j)) w = true := by
  rw [Book.pageOk,Bool.and_eq_true,Nat.beq_eq,List.all_eq_true]
  refine ⟨?_,fun j hj ↦ ?_⟩
  · change _ >>> _ = 0
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (pack_lt fun j hj ↦ (h j hj).2.trans (by norm_num))
  have hj := List.mem_range.mp hj
  rw [force_eq,page_field h hj,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq]
  exact h j hj

private theorem pages_ok {c i n : ℕ} (h : Words f i n) (room : n ≤ 64*c) : Book.pagesOk (pagesOf f c i n) n = true := by
  induction c generalizing i n with
  | zero => rw [Nat.le_zero.mp room]; rfl
  | succ c ih =>
    rw [pagesOf]
    split
    · next z => rw [z]; rfl
    next ne =>
    rw [Book.pagesOk,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq]
    exact ⟨⟨Nat.pos_of_ne_zero ne,page_ok fun j hj ↦ h j (by omega)⟩,ih (h.tail 64) (by omega)⟩

private theorem pages_word {c i n : ℕ} (h : Words f i n) (room : n ≤ 64*c) {j : ℕ} (hj : j < n) :
    Matched.field ((pagesOf f c i n).getD (j/64) 0) 64 (j%64) = f (i+j) := by
  induction c generalizing i n j with
  | zero => omega
  | succ c ih =>
    rw [pagesOf,ite_eq_right (by omega)]
    by_cases l : j < 64
    · rw [Nat.div_eq_of_lt l,Nat.mod_eq_of_lt l,List.getD_cons_zero]
      exact page_field (fun j hj ↦ h j (by omega)) (by omega)
    have g := ih (h.tail 64) (by omega) (j := j-64) (by omega)
    rw [show (j-64)/64 = j/64-1 by omega,show (j-64)%64 = j%64 by omega,show i+64+(j-64) = i+j by omega] at g
    rw [show j/64 = j/64-1+1 by omega,List.getD_cons_succ]
    exact g

private theorem chapters_ok {c i n : ℕ} (h : Words f i n) (room : n ≤ 2048*c) :
    Book.ok (chaptersOf f c i n) n = true := by
  induction c generalizing i n with
  | zero => rw [Nat.le_zero.mp room]; rfl
  | succ c ih =>
    rw [chaptersOf]
    split
    · next z => rw [z]; rfl
    next ne =>
    rw [Book.ok,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq]
    exact ⟨⟨Nat.pos_of_ne_zero ne,pages_ok (fun j hj ↦ h j (by omega)) (by omega)⟩,ih (h.tail 2048) (by omega)⟩

private theorem chapters_word {c i n : ℕ} (h : Words f i n) (room : n ≤ 2048*c) {j : ℕ} (hj : j < n) :
    (chaptersOf f c i n).word j = f (i+j) := by
  rw [Book.word_eq]
  induction c generalizing i n j with
  | zero => omega
  | succ c ih =>
    rw [chaptersOf,ite_eq_right (by omega)]
    by_cases l : j < 2048
    · rw [show j/64/32 = 0 by omega,show j/64%32 = j/64 by omega,List.getD_cons_zero]
      exact pages_word (fun j hj ↦ h j (by omega)) (by omega) (by omega)
    have g := ih (h.tail 2048) (by omega) (j := j-2048) (by omega)
    rw [show (j-2048)/64/32 = j/64/32-1 by omega,show (j-2048)/64%32 = j/64%32 by omega,
      show (j-2048)%64 = j%64 by omega,show i+2048+(j-2048) = i+j by omega] at g
    rw [show j/64/32 = j/64/32-1+1 by omega,List.getD_cons_succ]
    exact g

/-- For positive entries below `2^63`, the column passes and every in-range read gives a positive word. -/
theorem bookOf_ok {n : ℕ} (h : ∀ i < n, 0 < f i ∧ f i < 2^63) : (bookOf f n).ok n = true :=
  chapters_ok (i := 0) (fun j hj ↦ by rw [Nat.zero_add]; exact h j hj) (by omega)

theorem bookOf_word {n : ℕ} (h : ∀ i < n, 0 < f i ∧ f i < 2^63) {i : ℕ} (hi : i < n) : (bookOf f n).word i = f i := by
  have e := chapters_word (i := 0) (n := n) (c := n/2048+1) (fun j hj ↦ by rw [Nat.zero_add]; exact h j hj) (by omega) hi
  rwa [Nat.zero_add] at e

end Domino.Motif.Bind.Rule.Lanes
