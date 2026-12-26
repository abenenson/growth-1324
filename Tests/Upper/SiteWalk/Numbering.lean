import Growth1324.Upper.Check.Numbering.NumberedColumns
import Tests.Upper.SiteWalk.Order
import Tests.Support.Shared.Refuses

/-! Boundary and order controls on the concrete interface. -/
namespace SiteTests
open Contour SiteIndex SitePacket Sharded GlobalCheck

theorem empty : unrank 0 = start ∧ rank (finish (enter start)) = 0 := by
  exact ⟨unrankRank start,rfl⟩

theorem noEmptyFrame (xs : Stack) :
    ¬ Boundary (xs ++ [[]]) := by
  intro h
  have := h [] (by simp)
  contradiction

theorem noUnderflow (w : Word) : ¬ Path 9 0 (false :: w) := by
  intro h
  cases h

theorem noOpenEnd (w : Word) : ¬ Path 9 0 (w ++ [true]) := by
  rw [pathIff]
  simp

theorem overBudget {w : Word} (large : 10 ≤ size w) (i : Site) : word i ≠ w := by
  rintro rfl
  have := (lookupBounds i).2.2
  omega

theorem noStale {a : Stack} {w : Word} (r : Reach (a ++ [w])) (old : size w = 9) :
    (unrank (rank (after (O (a ++ [w])) (.up r)))).val ≠
      grow false (grow true (a ++ [w])) := by
  rw [afterExpiry a w r old]
  intro eq
  have len := congrArg List.length eq
  simp [grow] at len

theorem loneExpiry (w : Word) (r : Reach [w]) (old : size w = 9) :
    rank (after (O [w]) (.up r)) = 0 := by
  apply (zero _).mpr
  apply Subtype.ext
  have e := afterExpiry [] w r old
  rw [unrankRank] at e
  exact e

theorem last : (unrank ⟨16795,by decide⟩).val =
    [List.replicate 9 true ++ List.replicate 9 false] := by
  let i := unrank ⟨16795,by decide⟩
  have val : i.val = stack (word i) := congrArg Subtype.val (siteWord i).symm
  change i.val = _
  rw [val,show word i = _ from lastWord]
  rfl

theorem lastExpires : rank (finish (advance (enter (unrank ⟨16795,by decide⟩)))) = 0 := by
  have law (i : Site) (e : i.val = [List.replicate 9 true ++ List.replicate 9 false]) :
      rank (finish (advance (enter i))) = 0 := by
    obtain ⟨s,r,b⟩ := i
    change s = _ at e
    subst s
    exact loneExpiry _ r (by decide)
  exact law _ last

theorem edges : rank start = 0 ∧ rank (unrank ⟨16795,by decide⟩) = ⟨16795,by decide⟩ ∧
    unrank ⟨16795,by decide⟩ ≠ start := by
  refine ⟨rfl,rankUnrank _,?_⟩
  intro h
  have e := rankUnrank ⟨16795,by decide⟩
  rw [h] at e
  exact (by decide : (0 : Fin 16796) ≠ ⟨16795,by decide⟩) e

theorem noAlias (i j : Site) (h : i ≠ j) : rank i ≠ rank j :=
  fun e => h (numbering.injective e)

theorem noDuplicate (i j : Fin 16796) (h : i ≠ j) : unrank i ≠ unrank j :=
  fun e => h (numbering.symm.injective e)

theorem orderUnique (f : Fin 16796 → Site) :
    (∀ i, rank (f i) = i) ↔ f = unrank := by
  refine ⟨fun h => funext fun i => numbering.injective ((h i).trans (rankUnrank i).symm),?_⟩
  rintro rfl
  exact rankUnrank

theorem wrongOrder (p : Equiv.Perm (Fin 16796)) (i : Fin 16796) (moved : p i ≠ i) :
    ¬ ∀ j, rank (unrank (p j)) = j := by
  intro h
  exact moved ((rankUnrank _).symm.trans (h i))

theorem wrongSort (p : Equiv.Perm (Fin 16796)) (i : Fin 16796) (moved : p i ≠ i) :
    ∃ j k, j < k ∧ word (unrank (p k)) ≤ word (unrank (p j)) := by
  apply inversion (f := fun j => unrank (p j))
  intro eq
  exact moved (numbering.symm.injective (congrFun eq i))

theorem short {n} (lt : n < 16796) : ¬ Nonempty (Site ≃ Fin n) := by
  rintro ⟨e⟩
  exact lt.ne (exactWidth e)

variable (x : Data) {C : PayPack.Columns} {d : ContourParts.Directory} {cap : ℕ} {ns : List ℕ}

theorem wrongAddress (i : Site) (j : Fin 16796) (bad : j ≠ rank i) :
    Scan.init (input x).data.e j ≠ enter i := by
  intro eq
  have e : unrank j = i := Subtype.ext (congrArg (fun s : State => s.val) eq)
  exact bad ((rankUnrank j).symm.trans (congrArg rank e))

theorem swappedFeature (f : Fin 16796 → List ℕ) (i k : Fin 16796) (j : Fin 26)
    (diff : (f i)[j.val]?.getD 0 ≠ (f k)[j.val]?.getD 0) :
    (payBook (input (fromRows x f)).data).φ i j ≠ ((f k)[j.val]?.getD 0 : ℤ) - 2^42 := by
  rw [fromRowsRead]
  omega

theorem swappedCheckpoint (t : Bool) (i : Site) (j : Fin 16796)
    (seen : (enter i,(x.tiers t).word j) ∈ Folded.Order.trace x.tree
      (fun _ => (x.tiers t).pack.root) (Folded.Order.next8 (x.tiers t).pack))
    (bad : (x.tiers t).word j ≠ (x.tiers t).word (rank i)) :
    ¬ Joint.Bundle (input x) C d cap ns := by
  intro h
  have ok := h.shared.packed t
  rw [Fused.packed,decide_eq_true_eq] at ok
  let D := x.tiers t
  have q := (Fused.visited (input x).data.e D.word D.pack x.tree
    (Folded.Order.next8 D.pack) _).mp ok.2.2.2.2.2.2
  exact bad ((q (enter i,D.word j) seen).1 (rank i) (SitePacket.row x i).symm)

theorem finalFailure
    (bad : PayCheck.base (payBook (packet x)) ⟨16795,show 16795 < 16796 by decide⟩ ≠ true) :
    ¬ Joint.Bundle (input x) C d cap ns := by
  intro h
  have e := h.shared.base
  rw [(layout x).2] at e
  have eq := (SiteClient.windows x).mp e (unrank ⟨16795,by decide⟩)
  rw [rankUnrank] at eq
  exact bad eq

theorem typedControls (y : Data) (e : Site ≃ Fin 16796) (i : Site)
    (_foreign : Joint.Shared (input y) C d cap ns)
    (_other : Scan.init e (rank i) = enter i)
    (_short : Complete (input x) PayShard.foundation 4)
    (h : Joint.Bundle (input x) C d cap ns) :
    Joint.Bundle (input x) C d cap ns ∧ Scan.init (input x).data.e (rank i) = enter i := by
  constructor
  · refuses exact { h with shared := _foreign }
    refuses exact { h with shared := { h.shared with base := _short } }
    exact { h with shared := { h.shared with base := h.shared.base } }
  refuses exact _other
  exact SitePacket.row x i

end SiteTests
