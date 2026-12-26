module

public import Growth1324.Lower.Finite.Sites.Walks.RealStore
public import Growth1324.Lower.Data.Sites.Labels.Table
public import Growth1324.Lower.Check.RowsAtPlaces
public import Growth1324.Lower.Finite.Bills.PaidLabels

/-! # The charges are the stored bills

The third number of a lane is the sum `keep + due` that a walk charges at a label. Here it is compared with the words
of the bill store, for all sites at once. The scan goes through the places and the rows of the store together, both in
the order of their keys. At a place with the key of a row the number must be `keep` and the lower bill of that row, and
at any other place it must be `keep` alone. All rows must be used.

So `own_row` and `own_none` give the charge at every place of every site from the very words that the bills of the
finite record are read from. No second list of bills is trusted. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open Domino.Motif.Bind.Rule.Real
open BillTest.Store (bills bill_present)

private theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : Matched.force n f = f n := Shard.force_eq n f

/-- Go through the places `i, …, i+n-1` with the next row `j`, and stand at row `e` in the end. -/
def scanDue (name row : ℕ → ℕ) (paid : ℕ → ℕ → Bool) (bare : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, j, e => Nat.beq j e
  | n+1, i, j, e => Matched.force (Nat.succ i) fun k ↦ bif Nat.beq (name i) (row j) then
      paid i j && Matched.force (Nat.succ j) fun l ↦ scanDue name row paid bare n k l e
    else bare i && scanDue name row paid bare n k j e

theorem scanDue_sound {name row : ℕ → ℕ} {paid : ℕ → ℕ → Bool} {bare : ℕ → Bool} {n i j e : ℕ}
    (h : scanDue name row paid bare n i j e = true) : j ≤ e ∧
      (∀ p, i ≤ p → p < i+n → (∃ t < e, name p = row t) ∨ bare p = true) ∧
      ∀ t, j ≤ t → t < e → ∃ p, i ≤ p ∧ p < i+n ∧ name p = row t ∧ paid p t = true := by
  induction n generalizing i j with
  | zero =>
    obtain rfl := Nat.beq_eq.mp h
    exact ⟨le_rfl,fun p _ _ ↦ by omega,fun t _ _ ↦ by omega⟩
  | succ n ih =>
    rw [scanDue,force_eq] at h
    cases c : Nat.beq (name i) (row j) with
    | true =>
      rw [c,Bool.cond_true,force_eq,Bool.and_eq_true] at h
      obtain ⟨le,places,rows⟩ := ih h.2
      have here := Nat.beq_eq.mp c
      refine ⟨by omega,fun p l r ↦ ?_,fun t l r ↦ ?_⟩
      · rcases Nat.eq_or_lt_of_le l with rfl|lt
        · exact .inl ⟨j,by omega,here⟩
        exact places p lt (by omega)
      rcases Nat.eq_or_lt_of_le l with rfl|lt
      · exact ⟨i,le_rfl,by omega,here,h.1⟩
      obtain ⟨p,a,b,x⟩ := rows t lt r
      exact ⟨p,by omega,by omega,x⟩
    | false =>
      rw [c,Bool.cond_false,Bool.and_eq_true] at h
      obtain ⟨le,places,rows⟩ := ih h.2
      refine ⟨le,fun p l r ↦ ?_,fun t l r ↦ ?_⟩
      · rcases Nat.eq_or_lt_of_le l with rfl|lt
        · exact .inr h.1
        exact places p lt (by omega)
      obtain ⟨p,a,b,x⟩ := rows t l r
      exact ⟨p,by omega,by omega,x⟩

/-- `keep` and the lower bill of row `j`, in every lane. -/
noncomputable def paidAt (site : ℕ → ℕ) (i j : ℕ) : Bool :=
  Nat.beq (field (site i) 128 64) (Nat.add (all (keep i)) (field ((bills.find j).getD 0) 0 104))
/-- `keep` alone, in every lane. -/
noncomputable def bareAt (site : ℕ → ℕ) (i : ℕ) : Bool := Nat.beq (field (site i) 128 64) (all (keep i))

/-- The scan over `n` places from `i` on that uses the rows `j, …, e-1`. -/
noncomputable def dueOk (site : ℕ → ℕ) (n i j e : ℕ) : Bool := scanDue nameAt rowKey (paidAt site) (bareAt site) n i j e

theorem due0 : dueOk (read sites) 4096 0 0 4095 = true := by decide +kernel
theorem due1 : dueOk (read sites) 4096 4096 4095 8191 = true := by decide +kernel
theorem due2 : dueOk (read sites) 4096 8192 8191 12287 = true := by decide +kernel
theorem due3 : dueOk (read sites) 4096 12288 12287 16383 = true := by decide +kernel
theorem due4 : dueOk (read sites) 4096 16384 16383 20479 = true := by decide +kernel
theorem due5 : dueOk (read sites) 4096 20480 20479 24575 = true := by decide +kernel
theorem due6 : dueOk (read sites) 4096 24576 24575 28671 = true := by decide +kernel
theorem due7 : dueOk (read sites) 4096 28672 28671 32767 = true := by decide +kernel
theorem due8 : dueOk (read sites) 4096 32768 32767 36863 = true := by decide +kernel
theorem due9 : dueOk (read sites) 4096 36864 36863 40959 = true := by decide +kernel
theorem due10 : dueOk (read sites) 4096 40960 40959 45054 = true := by decide +kernel
theorem due11 : dueOk (read sites) 4096 45056 45054 49149 = true := by decide +kernel
theorem due12 : dueOk (read sites) 4096 49152 49149 53245 = true := by decide +kernel
theorem due13 : dueOk (read sites) 4096 53248 53245 57341 = true := by decide +kernel
theorem due14 : dueOk (read sites) 2656 57344 57341 59649 = true := by decide +kernel

/-- What the scans say together, with the keys of the places. -/
theorem due_all : (∀ p < 60000, (∃ t < 59649, key p = rowKey t) ∨ bareAt (read sites) p = true) ∧
    ∀ t < 59649, ∃ p < 60000, key p = rowKey t ∧ paidAt (read sites) p t = true := by
  have named {p : ℕ} (hp : p < 60000) : nameAt p = key p := (rate_present hp).2
  constructor
  · intro p hp
    have part {n i j e : ℕ} (h : dueOk (read sites) n i j e = true) (top : e ≤ 59649) (lo : i ≤ p) (hi : p < i+n) :
        (∃ t < 59649, key p = rowKey t) ∨ bareAt (read sites) p = true :=
      ((scanDue_sound h).2.1 p lo hi).imp (fun ⟨t,ht,x⟩ ↦ ⟨t,ht.trans_le top,(named hp).symm.trans x⟩) id
    have q : p/4096 < 15 := by omega
    have lo := Nat.div_mul_le_self p 4096
    have hi := Nat.lt_div_mul_add (a := p) (b := 4096) (by norm_num)
    generalize p/4096 = k at q lo hi
    interval_cases k
    exacts [part due0 (by norm_num) lo hi,part due1 (by norm_num) lo hi,part due2 (by norm_num) lo hi,
      part due3 (by norm_num) lo hi,part due4 (by norm_num) lo hi,part due5 (by norm_num) lo hi,
      part due6 (by norm_num) lo hi,part due7 (by norm_num) lo hi,part due8 (by norm_num) lo hi,
      part due9 (by norm_num) lo hi,part due10 (by norm_num) lo hi,part due11 (by norm_num) lo hi,
      part due12 (by norm_num) lo hi,part due13 (by norm_num) lo hi,part due14 le_rfl lo hp]
  intro t ht
  have part {n i j e : ℕ} (h : dueOk (read sites) n i j e = true) (top : i+n ≤ 60000) (lo : j ≤ t) (hi : t < e) :
      ∃ p < 60000, key p = rowKey t ∧ paidAt (read sites) p t = true := by
    obtain ⟨p,_,b,x,y⟩ := (scanDue_sound h).2.2 t lo hi
    have hp : p < 60000 := by omega
    exact ⟨p,hp,(named hp).symm.trans x,y⟩
  rcases Nat.lt_or_ge t 4095 with h|h0
  · exact part due0 (by norm_num) (Nat.zero_le _) h
  rcases Nat.lt_or_ge t 8191 with h|h1
  · exact part due1 (by norm_num) h0 h
  rcases Nat.lt_or_ge t 12287 with h|h2
  · exact part due2 (by norm_num) h1 h
  rcases Nat.lt_or_ge t 16383 with h|h3
  · exact part due3 (by norm_num) h2 h
  rcases Nat.lt_or_ge t 20479 with h|h4
  · exact part due4 (by norm_num) h3 h
  rcases Nat.lt_or_ge t 24575 with h|h5
  · exact part due5 (by norm_num) h4 h
  rcases Nat.lt_or_ge t 28671 with h|h6
  · exact part due6 (by norm_num) h5 h
  rcases Nat.lt_or_ge t 32767 with h|h7
  · exact part due7 (by norm_num) h6 h
  rcases Nat.lt_or_ge t 36863 with h|h8
  · exact part due8 (by norm_num) h7 h
  rcases Nat.lt_or_ge t 40959 with h|h9
  · exact part due9 (by norm_num) h8 h
  rcases Nat.lt_or_ge t 45054 with h|h10
  · exact part due10 (by norm_num) h9 h
  rcases Nat.lt_or_ge t 49149 with h|h11
  · exact part due11 (by norm_num) h10 h
  rcases Nat.lt_or_ge t 53245 with h|h12
  · exact part due12 (by norm_num) h11 h
  rcases Nat.lt_or_ge t 57341 with h|h13
  · exact part due13 (by norm_num) h12 h
  exact part due14 le_rfl h13 ht

/-! ## The charge at one place of one site -/

theorem key_apart {i j : ℕ} (hi : i < 60000) (hj : j < 60000) (e : key i = key j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt|rfl|lt
  · exact absurd e ((names_up i (by omega)).trans_le (key_le lt hj)).ne
  · rfl
  · exact absurd e ((names_up j (by omega)).trans_le (key_le lt hi)).ne'

/-- What a walk charges at place `p` of site `a`, before the number of the chain is added. -/
noncomputable def ownAt (a p : ℕ) : ℕ := lane 192 ((store (read sites)).columns.own p) a

/-- **At the place of a row the charge is `keep` and the lower bill of that row**, read from the bill store. -/
theorem own_row {i j : ℕ} (hi : i < 60000) (hj : j < 59649) (e : key i = (Ticks.Full.table.cell j).key) :
    ∃ z, bills.find j = some z ∧ ∀ a < 80, ownAt a i = keep i+SiteWords.lower a z := by
  obtain ⟨p,hp,x,ok⟩ := due_all.2 j hj
  obtain rfl := key_apart hi hp (e.trans x.symm)
  obtain ⟨z,hz,word⟩ := bill_present hj
  refine ⟨z,hz,fun a ha ↦ ?_⟩
  have lt : z < 2^15360 := by
    obtain ⟨w,hw,ok,_⟩ := BillTest.Store.word_present hj
    obtain rfl := Option.some.inj (hz.symm.trans hw)
    rw [SiteWords.billWord,SiteWords.wordOk,Bool.and_eq_true,Nat.blt_eq] at ok
    exact ok.1
  have low := (Fits.of_lt lt).field (by norm_num) (s := 0) (m := 104) (by norm_num)
  have sum := (Is.const (keep i)).add low
  have small : keep i+(2^104-1) < 2^192 := by have := (keep_fits hi).2; omega
  have same : (store (read sites)).columns.own i = Nat.add (all (keep i)) (field z 0 104) := by
    have h := Nat.beq_eq.mp ok
    rw [hz] at h
    exact h
  rw [ownAt,same]
  refine (sum.lane small ha).trans ?_
  rw [SiteWords.lower_digit,pow_zero,Nat.div_one,PackedSite.digit,PackedSite.radix,← pow_mul]
  rfl

/-- **At any other place it is `keep` alone.** -/
theorem own_none {i : ℕ} (hi : i < 60000) (no : ∀ j < 59649, (Ticks.Full.table.cell j).key ≠ key i) {a : ℕ} (ha : a < 80) :
    ownAt a i = keep i := by
  have ok := (due_all.1 i hi).resolve_left fun ⟨t,ht,x⟩ ↦ no t ht x.symm
  rw [ownAt,show (store (read sites)).columns.own i = all (keep i) from Nat.beq_eq.mp ok]
  exact (Is.const (keep i)).lane (by have := (keep_fits hi).2; omega) ha

end Domino.Motif.Bind.Rule.Lanes.Data
