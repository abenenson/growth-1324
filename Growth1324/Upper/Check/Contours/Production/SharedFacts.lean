import Growth1324.Upper.Check.Contours.Production.PackedBanks
import Growth1324.Upper.Check.Contours.Production.FeatureDigits
import Growth1324.Upper.Check.Contours.Production.Chunks.ContourWalk

/-! The real table, and the facts that every contour chunk shares. -/
namespace RealWalk
open Contour Folded.Order ContourParts Word22

/-- Bit 63 marks a stored price. An address outside the table reads as zero, which no test accepts. -/
noncomputable def real : Table :=
  ⟨WalkTables.nodes.nat,fun c => WalkTables.prices.nat c - 2^63,WalkTables.slots.nat⟩

/-- Check states a through a+n−1 using the weight at index 10. In the real table this is the empty stack. -/
def part (t : Table) (a n : ℕ) : Bool :=
  strict (qOf (t.node 10)) fun q => each (fun j => strict (a+j) (good t q)) n

theorem part_ok {t : Table} {a n : ℕ} (h : part t a n = true) {j : ℕ} (l : a ≤ j) (r : j < a+n) :
    good t (qOf (t.node 10)) j = true := by
  rw [part,strict_eq] at h
  have g := each_iff.mp h (j-a) (by omega)
  rw [strict_eq,Nat.add_sub_cancel' l] at g
  exact g

theorem origin : rOf (real.node 10) = 0 ∧ kOf (real.node 10) = 0 := by decide +kernel

theorem first (x : Sharded.Input) (S : Supplied real Tables.phi x) :
    (x.data.q (enter start)).val = qOf (real.node 10) := by
  have e : read real 10 = enter start := by
    rw [read,origin.1,origin.2,st_site (by decide)]
    exact congrArg enter ((SiteIndex.zero _).mp (SiteIndex.rankUnrank _))
  rw [← e]
  exact S.q 10 (by decide)

/-- The tree of the table. The walk starts at its root, before state 0. -/
noncomputable def realTree : Tree :=
  ⟨read real 0,lit real Tables.phi 0,tail real Tables.phi 0 (kidOf (real.node 0))⟩

theorem root : cut real 0 = [(0,0)] ∧ nextOf (real.node 0) = 0 := by decide +kernel

theorem begins : beginTree realTree = frames real Tables.phi (cut real 0) := by
  rw [root.1]
  simp only [frames,List.map_cons,List.map_nil,frame,root.2,decide_true]
  rfl

theorem ends : cut real 23714 = [] := rfl

/-- The cursor before state `i`. No cursor is stored. -/
noncomputable def cursor (i : ℕ) : ContourParts.Cursor := frames real Tables.phi (cut real i)

end RealWalk
