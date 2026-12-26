module

public import Growth1324.Lower.Check.SiteTables

/-! # An indexed selector equal to the list search

`pickOf` reads the list of picks from its first entry. Here a code becomes a number in radix 32 and the
number is found by bisection. Two guards make the answer exact:

* a digit above 31 has no key, since `(0,34)` and `(1,2)` would otherwise share one;
* the key at the place where the bisection ends is compared with the key that was asked for.

`firstOk` accepts lists with repeated codes and then proves that the first entry wins. `pickOk` is the
linear test for a list in increasing key order. -/
@[expose] public section
namespace Domino.Motif.Bind.Rule
open Checker Checker.Direct

/-! ## Keys -/

/-- Radix 32 after a leading one. Without a bound on the digits this is not injective. -/
def rawKey (p : Code) : ℕ := p.foldl (fun n d ↦ 32*n+d) 1

def codeKey (p : Code) : Option ℕ := bif p.all (Nat.blt · 32) then some (rawKey p) else none

private theorem rawKey_append (p : Code) (d : ℕ) : rawKey (p++[d]) = 32*rawKey p+d := by
  simp [rawKey]

private theorem rawKey_pos (p : Code) : 0 < rawKey p := by
  induction p using List.reverseRecOn with
  | nil => decide
  | append_singleton p d ih => rw [rawKey_append]; omega

theorem rawKey_inj {p q : Code} (hp : ∀ d ∈ p, d < 32) (hq : ∀ d ∈ q, d < 32)
    (h : rawKey p = rawKey q) : p = q := by
  induction p using List.reverseRecOn generalizing q with
  | nil =>
    rcases q.eq_nil_or_concat with rfl|⟨q,b,rfl⟩
    · rfl
    have := rawKey_pos q
    rw [List.concat_eq_append,rawKey_append,show rawKey [] = 1 from rfl] at h
    omega
  | append_singleton p a ih =>
    have pp := rawKey_pos p
    rcases q.eq_nil_or_concat with rfl|⟨q,b,rfl⟩
    · rw [rawKey_append,show rawKey [] = 1 from rfl] at h
      omega
    rw [List.concat_eq_append] at h hq ⊢
    rw [rawKey_append,rawKey_append] at h
    have ha := hp a (by simp)
    have hb := hq b (by simp)
    have e : a = b := by omega
    rw [ih (q := q) (fun d hd ↦ hp d (List.mem_append_left _ hd))
      (fun d hd ↦ hq d (List.mem_append_left _ hd)) (by omega),e]

theorem codeKey_some {p : Code} {x : ℕ} (h : codeKey p = some x) :
    (∀ d ∈ p, d < 32) ∧ rawKey p = x := by
  unfold codeKey at h
  cases e : p.all (Nat.blt · 32) with
  | false => simp [e] at h
  | true =>
    rw [e,Bool.cond_true,Option.some.injEq] at h
    exact ⟨fun d hd ↦ Nat.blt_eq.mp (List.all_eq_true.mp e d hd),h⟩

theorem codeKey_inj {p q : Code} {x : ℕ} (hp : codeKey p = some x) (hq : codeKey q = some x) : p = q :=
  rawKey_inj (codeKey_some hp).1 (codeKey_some hq).1 ((codeKey_some hp).2.trans (codeKey_some hq).2.symm)

/-! ## Bisection -/

/-- `key` and `val` can read any stored form. Only the first `size` places count. -/
structure PickTable (κ : Type) where
  size : ℕ
  depth : ℕ
  key : ℕ → ℕ
  val : ℕ → κ

namespace PickTable
variable {κ : Type} (t : PickTable κ)

/-- Bisect from `lo` over `2^n` places, defaulting to `lo`. `seek_eq` gives exact hits for strictly increasing keys. -/
def seek (x : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | n+1, lo =>
    bif Nat.blt (lo+2^n) t.size && Nat.ble (t.key (lo+2^n)) x then seek x n (lo+2^n) else seek x n lo

def place (x : ℕ) : ℕ := t.seek x t.depth 0

/-- The key guard. -/
def hits (x : ℕ) : Bool := Nat.blt (t.place x) t.size && Nat.beq (t.key (t.place x)) x

def find (p : Code) : Option κ :=
  match codeKey p with
  | some x => bif t.hits x then some (t.val (t.place x)) else none
  | none => none

/-- Whether a code is picked at all. -/
def paid (p : Code) : Bool := (t.find p).isSome

theorem hits_iff {x : ℕ} : t.hits x = true ↔ t.place x < t.size ∧ t.key (t.place x) = x := by
  simp only [hits,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq]

theorem mono {t : PickTable κ} (h : ∀ i, i+1 < t.size → t.key i < t.key (i+1)) {i j : ℕ} (ij : i < j)
    (hj : j < t.size) : t.key i < t.key j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases (Nat.lt_succ_iff.mp ij).eq_or_lt with rfl|l
    · exact h _ hj
    exact (ih l (by omega)).trans (h j hj)

theorem seek_eq {t : PickTable κ} (h : ∀ i, i+1 < t.size → t.key i < t.key (i+1)) {i : ℕ} (hi : i < t.size)
    (n lo : ℕ) (l : lo ≤ i) (u : i < lo+2^n) : t.seek (t.key i) n lo = i := by
  induction n generalizing lo with
  | zero => rw [seek]; rw [pow_zero] at u; omega
  | succ n ih =>
    rw [pow_succ] at u
    rw [seek]
    by_cases c : lo+2^n ≤ i
    · have k : t.key (lo+2^n) ≤ t.key i := c.eq_or_lt.elim (fun e ↦ (congrArg t.key e).le)
        fun e ↦ (mono h e hi).le
      rw [Nat.blt_eq.mpr (c.trans_lt hi),Nat.ble_eq.mpr k,Bool.and_true,Bool.cond_true]
      exact ih _ c (by omega)
    have g : (Nat.blt (lo+2^n) t.size && Nat.ble (t.key (lo+2^n)) (t.key i)) = false := by
      rw [Bool.and_eq_false_iff]
      by_cases s : lo+2^n < t.size
      · refine .inr (Bool.eq_false_iff.mpr fun e ↦ ?_)
        exact absurd (Nat.le_of_ble_eq_true e) (not_le.mpr (mono h (not_le.mp c) s))
      exact .inl (Bool.eq_false_iff.mpr fun e ↦ s (Nat.blt_eq.mp e))
    rw [g,Bool.cond_false]
    exact ih _ l (by omega)

/-! ## Agreement with the list -/

/-- Place `i` holds entry `row i` of the list, and every entry is found at or before its own position. -/
structure Law (L : List (Code × κ)) (row : ℕ → ℕ) : Prop where
  rows : ∀ i < t.size, ∃ a, L[row i]? = some a ∧ codeKey a.1 = some (t.key i) ∧ a.2 = t.val i
  first : ∀ j a, L[j]? = some a →
    ∃ x, codeKey a.1 = some x ∧ t.hits x = true ∧ row (t.place x) ≤ j

variable {t} {L : List (Code × κ)} {row : ℕ → ℕ}

/-- The first entry with the given code, exactly as the list search returns it. -/
theorem Law.find_eq (h : t.Law L row) (p : Code) : t.find p = pickOf L p := by
  have hit (x : ℕ) (hx : codeKey p = some x) (ok : t.hits x = true) :
      ∃ a, L[row (t.place x)]? = some a ∧ a.1 = p ∧ a.2 = t.val (t.place x) := by
    obtain ⟨lt,eq⟩ := t.hits_iff.mp ok
    obtain ⟨a,ha,k,v⟩ := h.rows _ lt
    exact ⟨a,ha,codeKey_inj (k.trans (congrArg some eq)) hx,v⟩
  unfold pickOf
  cases e : L.find? fun a ↦ a.1 == p with
  | none =>
    rw [List.find?_eq_none] at e
    rw [Option.map_none]
    unfold find
    cases hx : codeKey p with
    | none => rfl
    | some x =>
      cases ok : t.hits x with
      | false => simp [ok]
      | true =>
        obtain ⟨a,ha,eq,_⟩ := hit x hx ok
        exact False.elim (e a (List.mem_of_getElem? ha) (by simp [eq]))
  | some a =>
    obtain ⟨eq,j,hj,ha,before⟩ := List.find?_eq_some_iff_getElem.mp e
    have eq : a.1 = p := by simpa using eq
    obtain ⟨x,hx,ok,le⟩ := h.first j a (List.getElem?_eq_some_iff.mpr ⟨hj,ha⟩)
    rw [eq] at hx
    obtain ⟨b,hb,code,v⟩ := hit x hx ok
    have same : row (t.place x) = j := by
      refine le.eq_or_lt.resolve_right fun lt ↦ ?_
      obtain ⟨_,get⟩ := List.getElem?_eq_some_iff.mp hb
      have no := before _ lt
      rw [get] at no
      simp [code] at no
    rw [same,List.getElem?_eq_getElem hj,ha,Option.some.injEq] at hb
    simp [find,hx,ok,hb,v]

theorem Law.paid_eq (h : t.Law L row) (p : Code) : t.paid p = (pickOf L p).isSome := by
  rw [paid,h.find_eq]

/-! ## Tests -/

variable [DecidableEq κ]

/-- Repeated codes are allowed. For each list key, `row` at the search result must point to its first occurrence. -/
def firstOk (t : PickTable κ) (L : List (Code × κ)) (row : ℕ → ℕ) : Bool :=
  ((List.range t.size).all fun i ↦ match L[row i]? with
    | some a => codeKey a.1 == some (t.key i) && a.2 == t.val i
    | none => false) &&
  (List.range L.length).all fun j ↦ match L[j]? with
    | some a => match codeKey a.1 with
      | some x => t.hits x && Nat.ble (row (t.place x)) j
      | none => false
    | none => true

theorem firstOk_law (h : t.firstOk L row = true) : t.Law L row := by
  rw [firstOk,Bool.and_eq_true,List.all_eq_true,List.all_eq_true] at h
  refine ⟨fun i hi ↦ ?_,fun j a hj ↦ ?_⟩
  · have g := h.1 i (List.mem_range.mpr hi)
    cases e : L[row i]? with
    | none => simp [e] at g
    | some a =>
      simp only [e,Bool.and_eq_true,beq_iff_eq] at g
      exact ⟨a,rfl,g⟩
  have g := h.2 j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hj).1)
  simp only [hj] at g
  cases e : codeKey a.1 with
  | none => simp [e] at g
  | some x =>
    simp only [e,Bool.and_eq_true,Nat.ble_eq] at g
    exact ⟨x,rfl,g⟩

/-- One pass over a list whose keys increase. No search is made. -/
def rowsOk (t : PickTable κ) : ℕ → List (Code × κ) → Bool
  | i, [] => Nat.beq i t.size
  | i, a::l => codeKey a.1 == some (t.key i) && a.2 == t.val i &&
      (Nat.ble t.size (i+1) || Nat.blt (t.key i) (t.key (i+1))) && rowsOk t (i+1) l

def pickOk (t : PickTable κ) (L : List (Code × κ)) : Bool :=
  Nat.ble t.size (2^t.depth) && t.rowsOk 0 L

theorem rowsOk_sound {i : ℕ} {l : List (Code × κ)} (h : t.rowsOk i l = true) :
    i+l.length = t.size ∧ ∀ j a, l[j]? = some a → codeKey a.1 = some (t.key (i+j)) ∧ a.2 = t.val (i+j) ∧
      (i+j+1 < t.size → t.key (i+j) < t.key (i+j+1)) := by
  induction l generalizing i with
  | nil => exact ⟨by simpa [rowsOk] using h,by simp⟩
  | cons b l ih =>
    simp only [rowsOk,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Nat.ble_eq,Nat.blt_eq] at h
    obtain ⟨⟨⟨k,v⟩,up⟩,rest⟩ := h
    obtain ⟨len,all⟩ := ih rest
    refine ⟨by rw [List.length_cons]; omega,fun j a hj ↦ ?_⟩
    cases j with
    | zero =>
      rw [List.getElem?_cons_zero,Option.some.injEq] at hj
      subst hj
      exact ⟨k,v,fun lt ↦ up.resolve_left (by rw [Nat.add_zero] at lt; omega)⟩
    | succ j =>
      rw [List.getElem?_cons_succ] at hj
      have r := all j a hj
      rwa [show i+1+j = i+(j+1) by omega] at r

theorem pickOk_law (h : t.pickOk L = true) : t.Law L id := by
  rw [pickOk,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨len,all⟩ := rowsOk_sound h.2
  simp only [Nat.zero_add] at len all
  have up (i : ℕ) (hi : i+1 < t.size) : t.key i < t.key (i+1) :=
    (all i _ (List.getElem?_eq_getElem (by omega))).2.2 hi
  refine ⟨fun i hi ↦ ?_,fun j a hj ↦ ?_⟩
  · have e := List.getElem?_eq_getElem (l := L) (show i < L.length by omega)
    exact ⟨_,e,(all i _ e).1,(all i _ e).2.1⟩
  have lt : j < t.size := len ▸ (List.getElem?_eq_some_iff.mp hj).1
  have at' : t.place (t.key j) = j := seek_eq up lt _ _ (Nat.zero_le _) (by omega)
  exact ⟨_,(all j a hj).1,t.hits_iff.mpr (by rw [at']; exact ⟨lt,rfl⟩),at'.le⟩

/-- For a list in key order every accepted table is the list search. -/
theorem pickOk_sound (h : t.pickOk L = true) (p : Code) : t.find p = pickOf L p := (pickOk_law h).find_eq p

theorem firstOk_sound (h : t.firstOk L row = true) (p : Code) : t.find p = pickOf L p :=
  (firstOk_law h).find_eq p

end PickTable

/-- A column of integers read through the same guards. A code outside the table reads zero. -/
def readCode (t : PickTable ℤ) (p : Code) : ℤ := (t.find p).getD 0

theorem readCode_eq {t : PickTable ℤ} {K : List (Code × ℤ)} {row : ℕ → ℕ} (h : t.Law K row) (p : Code) :
    readCode t p = (pickOf K p).getD 0 := by
  rw [readCode,h.find_eq]

end Domino.Motif.Bind.Rule
