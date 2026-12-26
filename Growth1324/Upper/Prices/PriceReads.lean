import Growth1324.Upper.Prices.Payments

open Graph.Binding Graph.Binding.Mask Scan
open Contour (Site)
open Signed (Reserve)
noncomputable section
namespace RootBinding

variable {n : ℕ}

/-- Rational values after decompression. A fine source can read either
tier directly. A coarse source uses copies of fine targets and labels. -/
structure Data (n : ℕ) where
  out : ℕ → ℕ → Fin n → ℚ
  copy : ℕ → ℕ → Fin n → ℚ
  tag : ℕ → Fin n → ℚ
  coarseTag : ℕ → Fin n → ℚ

variable (p : Plan) (T : Data n)

def read (c : ℕ) (x : ℤ) (i : Fin n) : ℚ :=
  if x = 0 then 1
  else if x < 0 then
    if p.coarse c then T.coarseTag (-x).toNat i else T.tag (-x).toNat i
  else
    let t := (x.toNat - 1)/8
    let s := (x.toNat - 1)%8
    if p.coarse c = true ∧ p.coarse t = false then T.copy t s i else T.out t s i

structure Copies : Prop where
  target : ∀ t s, Used p t s → p.coarse t = false →
    p.usc t < 256 → (p.usc t).testBit s = true → ∀ i, T.out t s i ≤ T.copy t s i
  label : ∀ l, 0 < l → l ≤ 6918 → p.labc l = true → ∀ i, T.tag l i ≤ T.coarseTag l i

theorem readJump (c t s : ℕ) (hs : s < 8) (i : Fin n) :
    read p T c (jump t s) i =
      if p.coarse c = true ∧ p.coarse t = false then T.copy t s i else T.out t s i := by
  have pos : 0 < jump t s := by unfold jump; omega
  obtain ⟨div,rem⟩ := Graph.decode t s hs
  simp only [read,ite_eq_right pos.ne',ite_eq_right (not_lt.mpr pos.le)]
  simp only [jump,Int.toNat_natCast,div,rem]

theorem readLabel (c l : ℕ) (h : 0 < l) (i : Fin n) :
    read p T c (finish l) i = if p.coarse c then T.coarseTag l i else T.tag l i := by
  have neg : finish l < 0 := by unfold finish; omega
  rw [read,ite_eq_right neg.ne,ite_eq_left neg,finish,Int.neg_neg,Int.toNat_natCast]

variable {p T} (C : Copies p T)
include C

theorem terminalRead (c l : ℕ) (h : Ended p (p.coarse c) l) (i : Fin n) :
    terminal T.tag l i ≤ (read p T c (finish l) i : ℝ) := by
  by_cases hz : l = 0
  · subst l
    change (1 : ℝ) ≤ ((1 : ℚ) : ℝ)
    rw [Rat.cast_one]
  have hl := Nat.pos_of_ne_zero hz
  rw [terminal,ite_eq_right hz,readLabel p T c l hl]
  split
  next hc => exact Rat.cast_le.mpr (C.label l hl h.1 (h.2 hc) i)
  next => exact le_rfl

theorem linkRead (c t s : ℕ) (h : Required p (p.coarse c) t s) (i : Fin n) :
    T.out t s i ≤ read p T c (jump t s) i := by
  rw [readJump p T c t s h.1.2.1]
  split
  next pair =>
    obtain ⟨hu,hm⟩ := h.2 pair.1 pair.2
    exact C.target t s h.1 pair.2 hu hm i
  next => exact le_rfl

variable (e : Site ≃ Fin n) (b : Bias) (α : ℚ) (d : Tables) (p : Plan) (T : Data n)

/-- Under verify, all eight slots exist for c < 392348. The default is removed by the
ordered read equalities in the application. -/
def slot (c : ℕ) (a : Fin 8) := (Tv d c a).getD 0

def Local := ∀ c, c < 392348 → p.use c ≠ 0 →
  ∃ y : Reserve n → ℚ, Signed.Super α (B e b) (fun j ↦ read p T c (slot d c j.1) j.2) y ∧
    ∀ s, Used p c s → ∀ i, y (Floor.cap s,i) ≤ T.out c s i

def rows (copies : Copies p T) (ok : Local e b α d p T) :
    Rows e b α d p (terminal T.tag) where
  out := T.out
  read := read p T
  terminal := fun c _ ↦ terminalRead copies c
  link := fun c _ ↦ linkRead copies c
  localRow := by
    intro c hc hn z hz
    have eq : z = slot d c := by
      funext a
      rw [slot,hz]
      rfl
    rw [eq]
    exact ok c hc hn

end RootBinding
