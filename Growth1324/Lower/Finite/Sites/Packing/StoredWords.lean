module

public import Growth1324.Lower.Finite.Sites.Walks.PackedTables
public import Growth1324.Lower.Finite.Sites.Packing.StoredColumn
public import Growth1324.Lower.Finite.Sites.EightySiteWord

/-! # The stored words of eighty sites

One word belongs to one label and holds three numbers of 64 bits for each site: the slack at depth zero in the exact
mode, the one in the masked mode, and `keep + due`. A kept row has two words: its floors at the depths 0, 1, 2 and at
the depths 3, 4, with an empty third field.

`siteOk` and `keptOk` are the tests of presence. A word passes only if nothing stands past the last lane, every number
of every site is positive, and each stays within its bound. A word that is not stored reads as zero and is refused.
The tests run over a whole `Bank`, which proves at once that exactly the words of a range are there. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes
open SiteWords (Bank)

/-- Every lane holds a positive number below `2^m`. -/
def present (m x : ℕ) : Bool := narrow m x && within ones x

def siteOk (w : ℕ) : Bool := Nat.blt w (2^15360) && (present 56 (field w 0 64) && (present 56 (field w 64 64) &&
  present 60 (field w 128 64)))

/-- Word `2*k` of a kept row. -/
def firstOk (w : ℕ) : Bool := Nat.blt w (2^15360) && (present 56 (field w 0 64) && (present 56 (field w 64 64) &&
  present 56 (field w 128 64)))

/-- Word `2*k+1` of a kept row. -/
def secondOk (w : ℕ) : Bool := Nat.blt w (2^15360) && (present 56 (field w 0 64) && (present 56 (field w 64 64) &&
  Nat.beq (field w 128 64) 0))

theorem Fits.of_lt {x : ℕ} (h : x < 2^15360) : Fits (2^192-1) x :=
  ⟨(pack_lane (w := 192) (n := 80) (by rw [show 192*80 = 15360 from rfl]; exact h)).symm,fun i _ ↦ Nat.le_sub_one_of_lt (lane_lt x i)⟩

/-- What the test of a field proves. -/
theorem present_field {m w s : ℕ} (hm : m ≤ 64) (hs : s+64 ≤ 192) (lt : w < 2^15360) (h : present m (field w s 64) = true) :
    Fits (2^m-1) (field w s 64) ∧ ∀ i < 80, 0 < lane 192 (field w s 64) i ∧ lane 192 (field w s 64) i < 2^m := by
  rw [present,Bool.and_eq_true] at h
  have f := (Fits.of_lt lt).field (by norm_num) hs
  have small : 2^m-1 < 2^192 := (Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos).trans_le
    (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have g := (f.narrow (by norm_num) (by omega) h.1).fits small
  have one : Is 1 ones fun _ ↦ 1 := ⟨ones_eq,fun _ _ ↦ le_rfl⟩
  have low := within_sound one g (by norm_num) (lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos)
    (Nat.pow_le_pow_right Nat.two_pos (by omega))) h.2
  exact ⟨g,fun i hi ↦ ⟨low i hi,(Nat.le_sub_one_iff_lt (Nat.two_pow_pos m)).mp (g.small i hi)⟩⟩

/-! ## Banks -/

/-- Word `i`, or zero where nothing is stored. -/
def read (t : Bank) (i : ℕ) : ℕ := (t.get i).getD 0

theorem fork_ok {ok : ℕ → Bool} {p a b : ℕ} {l r : Bank} (hl : l.holds ok a (p+1) = true) (hr : r.holds ok (p+1) b = true) :
    (Bank.fork p l r).holds ok a b = true := by rw [Bank.holds,hl,hr]; rfl

theorem read_ok {ok : ℕ → Bool} {t : Bank} {a b : ℕ} (h : t.holds ok a b = true) {i : ℕ} (lo : a ≤ i) (hi : i < b) :
    ok (read t i) = true := by
  obtain ⟨w,e,o⟩ := Bank.holds_get h lo hi
  rw [read,e]
  exact o

/-! ## Columns of the sites -/

/-- What is stored for eighty sites, apart from what other tables hold. -/
structure Store where
  /-- `a` in every lane. -/
  a : ℕ
  b : ℕ
  z : ℕ → ℕ
  cap : ℕ → ℕ
  /-- One word for each label. -/
  site : ℕ → ℕ
  /-- Two words for each kept row. -/
  kept : ℕ → ℕ

namespace Store
variable (V : Store)

/-- The five floors of a row lie in two words. -/
def word (j : ℕ) : ℕ := Matched.force (Nat.div j 5) fun k ↦ Matched.force (Nat.mod j 5) fun d ↦
  field (V.kept (Nat.add (Nat.mul 2 k) (Nat.div d 3))) (Nat.mul 64 (Nat.mod d 3)) 64

def columns : Columns where
  a := V.a
  b := V.b
  z := V.z
  cap := V.cap
  slack m p := field (V.site p) (bif m then 64 else 0) 64
  own p := field (V.site p) 128 64
  word := V.word

/-- All words are stored: `size` words of labels and `rows` kept rows. -/
structure Full (size rows : ℕ) : Prop where
  a : Fits (2^54) V.a
  b : V.b ≤ 2^54
  z : ∀ d ≤ 4, Fits (2^56-1) (V.z d)
  site : ∀ p < size, siteOk (V.site p) = true
  first : ∀ k < rows, firstOk (V.kept (2*k)) = true
  second : ∀ k < rows, secondOk (V.kept (2*k+1)) = true

variable {V} {size rows : ℕ}

private theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : Matched.force n f = f n := Shard.force_eq n f

theorem Full.slack (F : V.Full size rows) (m : Bool) {p : ℕ} (hp : p < size) : Fits (2^56-1) (V.columns.slack m p) ∧
    ∀ i < 80, 0 < lane 192 (V.columns.slack m p) i ∧ lane 192 (V.columns.slack m p) i < 2^56 := by
  have h := F.site p hp
  simp only [siteOk,Bool.and_eq_true,Nat.blt_eq] at h
  cases m
  exacts [present_field (by norm_num) (by norm_num) h.1 h.2.1,present_field (by norm_num) (by norm_num) h.1 h.2.2.1]

theorem Full.own (F : V.Full size rows) {p : ℕ} (hp : p < size) : Fits (2^60) (V.columns.own p) ∧
    ∀ i < 80, 0 < lane 192 (V.columns.own p) i := by
  have h := F.site p hp
  simp only [siteOk,Bool.and_eq_true,Nat.blt_eq] at h
  have g := present_field (by norm_num) (by norm_num) h.1 h.2.2.2
  exact ⟨g.1.mono (by norm_num),fun i hi ↦ (g.2 i hi).1⟩

theorem Full.word (F : V.Full size rows) {j : ℕ} (hj : j < 5*rows) : Fits (2^56-1) (V.word j) ∧
    ∀ i < 80, 0 < lane 192 (V.word j) i ∧ lane 192 (V.word j) i < 2^56 := by
  have hk : j/5 < rows := by omega
  have e : V.word j = field (V.kept (2*(j/5)+j%5/3)) (64*(j%5%3)) 64 := by
    rw [Store.word,force_eq,force_eq]
    rfl
  have x := F.first _ hk
  have y := F.second _ hk
  simp only [firstOk,secondOk,Bool.and_eq_true,Nat.blt_eq] at x y
  have five : j%5 < 5 := Nat.mod_lt _ (by norm_num)
  rw [e]
  generalize j%5 = d at five ⊢
  interval_cases d
  exacts [present_field (by norm_num) (by norm_num) x.1 x.2.1,present_field (by norm_num) (by norm_num) x.1 x.2.2.1,
    present_field (by norm_num) (by norm_num) x.1 x.2.2.2,present_field (by norm_num) (by norm_num) y.1 y.2.1,
    present_field (by norm_num) (by norm_num) y.1 y.2.2.1]

/-! ## The record of one site -/

/-- The column of slacks of site `i`. The lanes repeat past the last one, so every number names a site. -/
def slackBook (V : Store) (size : ℕ) (m : Bool) (i : ℕ) : Book := bookOf (fun p ↦ lane 192 (V.columns.slack m p) (i%80)) size
def keptBook (V : Store) (rows i : ℕ) : Book := bookOf (fun j ↦ lane 192 (V.word j) (i%80)) (5*rows)

private theorem turn (i : ℕ) : i%80 < 80 := Nat.mod_lt _ (by norm_num)

private theorem slack_words (F : V.Full size rows) (m : Bool) (i : ℕ) : ∀ p < size,
    0 < lane 192 (V.columns.slack m p) (i%80) ∧ lane 192 (V.columns.slack m p) (i%80) < 2^63 := fun p hp ↦
  have h := (F.slack m hp).2 _ (turn i)
  ⟨h.1,h.2.trans (by norm_num)⟩

private theorem kept_words (F : V.Full size rows) (i : ℕ) : ∀ j < 5*rows,
    0 < lane 192 (V.word j) (i%80) ∧ lane 192 (V.word j) (i%80) < 2^63 := fun j hj ↦
  have h := (F.word hj).2 _ (turn i)
  ⟨h.1,h.2.trans (by norm_num)⟩

/-- **Every site has its slacks**, each a positive stored word. -/
theorem slackBook_ok (F : V.Full size rows) (m : Bool) (i : ℕ) : (V.slackBook size m i).ok size = true :=
  bookOf_ok (slack_words F m i)

/-- **Every site has its kept rows**, all five numbers of each. -/
theorem keptBook_ok (F : V.Full size rows) (i : ℕ) : (V.keptBook rows i).ok (5*rows) = true := bookOf_ok (kept_words F i)

/-- Records that hold the columns of the store hold its lanes. What else a record has is free. -/
theorem reads (F : V.Full size rows) {t : KeptIndex} (ht : t.size = size) {n : ℕ} {D : ℕ → SiteRecord t rows n}
    (a : ∀ i < 80, (D i).chain.a.toNat = lane 192 V.a i) (b : ∀ i < 80, (D i).chain.b.toNat = V.b)
    (z : ∀ d ≤ 4, ∀ i < 80, ((D i).chain.z d).toNat = lane 192 (V.z d) i)
    (exact : ∀ i < 80, (D i).exact = V.slackBook size false i) (masked : ∀ i < 80, (D i).masked = V.slackBook size true i)
    (kept : ∀ i < 80, (D i).kept = V.keptBook rows i) : V.columns.Reads t D where
  a := ⟨F.a,a⟩
  b := ⟨F.b,b⟩
  z d hd := ⟨F.z d hd,z d hd⟩
  slack m p hp := by
    rw [ht] at hp
    refine ⟨(F.slack m hp).1,fun i hi ↦ ?_⟩
    have e (m : Bool) : (V.slackBook size m i).word p = lane 192 (V.columns.slack m p) i := by
      rw [slackBook,bookOf_word (slack_words F m i) hp,Nat.mod_eq_of_lt hi]
    rw [exact i hi,masked i hi,e,e]
    cases m <;> rfl
  word j hj := ⟨(F.word hj).1,fun i hi ↦ by
    rw [kept i hi,keptBook,bookOf_word (kept_words F i) hj,Nat.mod_eq_of_lt hi]
    rfl⟩

end Store

end Domino.Motif.Bind.Rule.Lanes
