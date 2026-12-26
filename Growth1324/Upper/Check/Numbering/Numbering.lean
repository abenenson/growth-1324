import Growth1324.Upper.Check.Numbering.PendingFrames
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Bool.Basic
import Mathlib.Data.List.Lex
import Mathlib.Order.Preorder.Finite

open Contour
namespace SiteIndex

def rank (i : Site) : Fin 16796 :=
  ⟨index 9 0 (word i),(encode (valid i) (by decide) 18 (by decide)).1⟩

def unrank (j : Fin 16796) : Site :=
  site (readIndex 18 9 0 j.val) (decode 18 9 0 j.val (by decide) (by decide) j.isLt).1
/-- Re-encoding the site of any of the 16796 indices returns that index. -/
theorem rankUnrank (j : Fin 16796) : rank (unrank j) = j := by
  apply Fin.ext
  change index 9 0 (word (unrank j)) = j.val
  unfold unrank
  rw [wordSite]
  exact (decode 18 9 0 j.val (by decide) (by decide) j.isLt).2

theorem unrankRank (i : Site) : unrank (rank i) = i := by
  have inj : Function.Injective word := by
    intro x y e
    rw [← siteWord x,← siteWord y]
    exact Subtype.ext (congrArg stack e)
  apply inj
  unfold unrank rank
  rw [wordSite]
  exact (encode (valid i) (by decide) 18 (by decide)).2.2

def numbering : Site ≃ Fin 16796 := ⟨rank,unrank,unrankRank,rankUnrank⟩

theorem count : Nat.card Site = 16796 := Nat.card_eq_of_equiv_fin numbering

theorem exactWidth {n} (e : Site ≃ Fin n) : n = 16796 :=
  (Nat.card_eq_of_equiv_fin e).symm.trans count

theorem coverage (i : Site) : ∃! j, unrank j = i :=
  ⟨rank i,unrankRank i,fun _ e => numbering.symm.injective (e.trans (unrankRank i).symm)⟩

theorem allSites (P : Site → Prop) : (∀ j, P (unrank j)) ↔ ∀ i, P i :=
  ⟨fun f i => (unrankRank i) ▸ f (rank i),fun f j => f (unrank j)⟩

theorem zero (i : Site) : rank i = 0 ↔ i = start :=
  show numbering i = numbering start ↔ i = start from numbering.injective.eq_iff

theorem lastWord : word (unrank ⟨16795,by decide⟩) =
    List.replicate 9 true ++ List.replicate 9 false := by
  unfold unrank
  rw [wordSite]
  rfl

theorem afterExpiry (a : Stack) (w : Word) (r : Reach (a ++ [w])) (old : size w = 9) :
    (unrank (rank (after (O (a ++ [w])) (.up r)))).val = grow false (grow true a) := by
  have pair : (a ++ [w]).Pairwise Sites.Younger := by
    obtain ⟨s,g,_,e⟩ := Sites.represent r
    rw [← e]
    exact g.1.filter _
  rw [unrankRank]
  change C (O (a ++ [w])) = _
  rw [(Ledger.expiration (fun _ => 0) pair old).2]
  rfl

theorem frames (w : Word) : (collect w).2.length ≤ size w := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons b w ih =>
    rw [collect]
    cases e : collect w with
    | mk d xs =>
      rw [e] at ih
      cases b <;> cases d <;> simp [step,size] at ih ⊢ <;> omega

theorem lookupBounds (i : Site) :
    i.val.length ≤ 9 ∧ (word i).length ≤ 18 ∧ size (word i) ≤ 9 := by
  have p := valid i
  obtain ⟨l,k⟩ := budget p
  refine ⟨?_,l,k⟩
  have val : i.val = stack (word i) := congrArg Subtype.val (siteWord i).symm
  rw [val]
  by_cases e : word i = []
  · rw [e]; exact Nat.zero_le _
  rw [stackEq p e]
  obtain ⟨v,hv⟩ := List.getLast?_eq_some_iff.mp (((pathIff _ _ _).mp p).2.2.resolve_left e)
  rw [hv,Sites.appendWord]
  rw [hv,sizeC] at k
  change (pop (Sites.readWord [[]] v)).length ≤ 9
  rw [action]
  simp [pop,grow]
  have := frames v
  omega

end SiteIndex
