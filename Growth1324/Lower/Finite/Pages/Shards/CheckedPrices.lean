module

public import Growth1324.Lower.Finite.Pages.Quotes.QuoteCover
public import Growth1324.Lower.Finite.Pages.Quotes.QuoteShards

/-! # From accepted price shards to `Prices.Checked`

`quotes_checked` takes a tie between a pair table, its quotes and a list of shards.
Here the tie comes from the guarded packs and the stored positions, on the structure
`QuoteTie`. Every premise of `stored_checked` is a finite Boolean.

The cap in the tie reads the raw credit of the page. Positions are untrusted, so a wrong one can
only refuse.
-/
@[expose] public section
set_option autoImplicit false

namespace Domino.Shard.Cut.Cover
open Domino.Matched Domino.Tier
open Domino.Checker (Mark dot)

/-! ## An accepted list has one spot for each pair and nothing else -/

theorem spots_length {a : Mark} {g : ℕ → ℕ} {d : ℕ} {c : Column} {bs : List Mark}
    {qs : List Spot} {j : ℕ} (ok : spotsOk a g d c j bs qs = true) : qs.length = bs.length := by
  induction bs generalizing qs j with
  | nil =>
    cases qs with
    | nil => rfl
    | cons q qs => simp [spotsOk] at ok
  | cons b bs ih =>
    cases qs with
    | nil => simp [spotsOk] at ok
    | cons q qs =>
      simp only [spotsOk,force_eq,Bool.and_eq_true] at ok
      rw [List.length_cons,List.length_cons,ih ok.2]

theorem linesOk_length {f : ℕ → ℕ → ℕ} {F : List Shard} {ms as : List Mark} {ls : List Line}
    {i : ℕ} (ok : linesOk f F ms i as ls = true) : ls.length = as.length ∧
      ∀ k l, ls[k]? = some l → l.spots.length = min (i+k+1) ms.length := by
  induction as generalizing ls i with
  | nil =>
    cases ls with
    | nil => exact ⟨rfl,fun k l h ↦ by simp at h⟩
    | cons l ls => simp [linesOk] at ok
  | cons a as ih =>
    cases ls with
    | nil => simp [linesOk] at ok
    | cons l ls =>
      simp only [linesOk,force_eq,Bool.and_eq_true] at ok
      obtain ⟨len,rest⟩ := ih ok.2
      refine ⟨by rw [List.length_cons,List.length_cons,len],fun k m h ↦ ?_⟩
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at h
        subst h
        obtain ⟨s,_,c,_,spots⟩ := lineOk_elim ok.1
        rw [spots_length spots,List.length_take]
      | succ k =>
        rw [List.getElem?_cons_succ] at h
        rw [rest k m h,Nat.add_assoc i 1 k,Nat.add_comm 1 k]

/-- An accepted list has one line for each row, and line `k` has exactly `k+1` spots. -/
theorem cover_exact {ps : List (List ℕ × Mark)} {f : ℕ → ℕ → ℕ} {F : List Shard}
    {ls : List Line} (ok : coverOk ps f F ls = true) : ls.length = ps.length ∧
      ∀ k l, ls[k]? = some l → l.spots.length = k+1 := by
  obtain ⟨len,rest⟩ := linesOk_length ok
  rw [List.length_map] at len
  refine ⟨len,fun k l h ↦ ?_⟩
  have lt : k < ls.length := (List.getElem?_eq_some_iff.mp h).1
  rw [rest k l h,List.length_map,Nat.zero_add]
  omega

/-! ## A pair that no lane holds -/

/-- Some lane of a shard `s` compares `a` and `b` with credit at most `v * (D^3*S*B*s.den)` plus debit. -/
def anyLane (a b : Mark) (v : ℕ) (F : List Shard) : Bool :=
  F.any fun s ↦ s.cols.any fun c ↦ c.pages.any fun p ↦ (List.range p.n).any fun k ↦
    laneOk a b v s.den c p k

theorem covers_need {ps : List (List ℕ × Mark)} {f : ℕ → ℕ → ℕ} {F : List Shard}
    (t : Covers ps f F) {i j : Fin ps.length} (le : j ≤ i) :
    anyLane (ps.get i).2 (ps.get j).2 (f i.val j.val) F = true := by
  obtain ⟨s,hs,c,hc,p,hp,k,hk,lane⟩ := t i j le
  simp only [anyLane,List.any_eq_true,List.mem_range]
  exact ⟨s,hs,c,hc,p,hp,k,hk,laneOk_iff.mpr lane⟩

/-- If a pair with `j ≤ i` has no qualifying lane, no list of positions is accepted. -/
theorem uncovered {ps : List (List ℕ × Mark)} {f : ℕ → ℕ → ℕ} {F : List Shard}
    {i j : Fin ps.length} (le : j ≤ i)
    (no : anyLane (ps.get i).2 (ps.get j).2 (f i.val j.val) F = false) (ls : List Line) :
    coverOk ps f F ls = false :=
  Bool.eq_false_iff.mpr fun ok ↦
    Bool.eq_false_iff.mp no (covers_need (covers_of_lines ok) le)

end Domino.Shard.Cut.Cover

namespace Domino.Checker.Direct.Chart
open Cuts Cuts.Jump
open Domino.Shard.Cut (Pack packsOk packs_paid)
open Domino.Shard.Cut.Cover (Covers coverOk covers_of_lines)
noncomputable section

variable {n d Cs Fs : ℕ} {h : Params} {ps : List (Code × Mark)} {f : Quote}
  {w : Tier.Wide} {l : Tier.Ladder} {K : List Pack} {ls : List Shard.Cut.Cover.Line}

/-! ## The tie -/

/-- `Covers` is the field `cover` of the tie that `quotes_checked` reads. Each direction hands the field
over unchanged, so the two propositions agree by definition. -/
theorem tie_iff {F : List Shard.Shard} :
    QuoteTie ps f F ↔ (∀ s ∈ F, 0 < s.den) ∧ Covers ps f F :=
  ⟨fun t ↦ ⟨t.den,t.cover⟩,fun t ↦ ⟨t.1,t.2⟩⟩

/-- The guard gives the denominators and the positions give the cover. -/
theorem tie_of_lines (bank : w.check l = true) (short : (Tier.Cost.shortBank Cs Fs).check w = true)
    (packed : packsOk Cs Fs K = true) (cover : coverOk ps f (K.map Pack.shard) ls = true) :
    QuoteTie ps f (K.map Pack.shard) :=
  tie_iff.mpr ⟨fun s hs ↦ (packs_paid bank short packed s hs).1,covers_of_lines cover⟩

/-! ## The price table -/

/-- Every code is whole, as one Boolean. -/
def wholeOk (ps : List (Code × Mark)) : Bool :=
  ps.all fun p ↦ clip p.1 1 == p.1 && width p.1 p.1.length == p.1.length

theorem legal_of (ok : wholeOk ps = true) (i : Fin ps.length) : Whole (ps.get i).1 := by
  simpa only [Bool.and_eq_true,beq_iff_eq,Whole,Normal] using
    List.all_eq_true.mp ok _ (List.get_mem ps i)

/-- With a checked target and chart, legal codes and authenticated quotes, certified packs and positions give every comparison. -/
theorem lines_checked {g : Grid} {x y : Code → ℕ} (ok : rationalTarget n d h = true)
    (legal : ∀ i, Whole (ps.get i).1) (cells : g.verify h = true)
    (payment : authenticate ps f h (g.cache x y) = true) (bank : w.check l = true)
    (short : (Tier.Cost.shortBank Cs Fs).check w = true) (packed : packsOk Cs Fs K = true)
    (cover : coverOk ps f (K.map Pack.shard) ls = true) :
    (menu ps legal).Checked (rate h.g) (den h.g (small h.g)) :=
  quotes_checked ok legal cells payment (tie_of_lines bank short packed cover)
    fun s hs ↦ (packs_paid bank short packed s hs).2

/-- The same at a stated grid. With `G = 11000001 * 10^18` this is the price test of the finite
half, for a menu of the form `menu ps legal`. -/
theorem lines_checked_at {g : Grid} {x y : Code → ℕ} {G : ℕ} (at_grid : h.g = G)
    (ok : rationalTarget n d h = true) (legal : ∀ i, Whole (ps.get i).1)
    (cells : g.verify h = true) (payment : authenticate ps f h (g.cache x y) = true)
    (bank : w.check l = true) (short : (Tier.Cost.shortBank Cs Fs).check w = true)
    (packed : packsOk Cs Fs K = true) (cover : coverOk ps f (K.map Pack.shard) ls = true) :
    (menu ps legal).Checked (rate G) (den G (small G)) :=
  at_grid ▸ lines_checked ok legal cells payment bank short packed cover

/-- Finite Booleans only, at the rational target `n/d`. The conclusion is that of `fromLedger`. -/
theorem stored_checked {g : Grid} {x y : Code → ℕ} (ok : rationalTarget n d h = true)
    (whole : wholeOk ps = true) (cells : g.verify h = true)
    (payment : authenticate ps f h (g.cache x y) = true) (bank : w.check l = true)
    (short : (Tier.Cost.shortBank Cs Fs).check w = true) (packed : packsOk Cs Fs K = true)
    (cover : coverOk ps f (K.map Pack.shard) ls = true) :
    (menu ps (legal_of whole)).Checked ((d:ℝ)/n) ((n:ℝ)/d - joint ((d:ℝ)/n) [] []) := by
  obtain ⟨root,_,eq⟩ := rationalTarget_ok ok
  have result := lines_checked ok (legal_of whole) cells payment bank short packed cover
  rwa [den_eq root,eq,inv_div] at result

/-- The table is accepted by the payment theorem `Prices.pays`. -/
theorem stored_pays {g : Grid} {x y : Code → ℕ} (ok : rationalTarget n d h = true)
    (legal : ∀ i, Whole (ps.get i).1) (cells : g.verify h = true)
    (payment : authenticate ps f h (g.cache x y) = true) (bank : w.check l = true)
    (short : (Tier.Cost.shortBank Cs Fs).check w = true) (packed : packsOk Cs Fs K = true)
    (cover : coverOk ps f (K.map Pack.shard) ls = true) {p q : Code} {M N : Fin ps.length → ℝ}
    (left : (menu ps legal).Row (rate h.g) (den h.g (small h.g)) p M)
    (right : (menu ps legal).Row (rate h.g) (den h.g (small h.g)) q N) :
    (menu ps legal).charge M N ≤ paired (rate h.g) (den h.g (small h.g)) p q :=
  Prices.pays (rationalTarget_ok ok).1
    (lines_checked ok legal cells payment bank short packed cover) left right

end
end Domino.Checker.Direct.Chart
