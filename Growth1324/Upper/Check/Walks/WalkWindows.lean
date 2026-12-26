import Growth1324.Upper.Check.Walks.Walk
import Growth1324.Upper.Check.Numbering.Numbering

namespace PayWalk
open Sharded Graph.Binding.Mask GlobalCheck

abbrev Table (n : ℕ) := Vector (Walk n) n

variable (x : Input) (W : Table x.data.n)

def point (i : Fin x.data.n) := walkOK x.data.e x.data.q i W[i.val]

def run := window (point x W)

structure Ticket (x : Input) (W : Table x.data.n) (j : ℕ) : Prop where
  success : run x W j = true

def Full := ∀ j : Fin 5, Ticket x W j.val

theorem live (j : ℕ) : start j < x.data.n ↔ j < 5 := by
  rw [SiteIndex.exactWidth x.data.e]
  unfold start
  omega

theorem sizes :
    PayShard.pieces x.data.n = 5 ∧ (∀ j, j < 4 → width x.data.n j = 4096) ∧
      start 4 = 16384 ∧ width x.data.n 4 = 412 ∧ start 4 + width x.data.n 4 = x.data.n := by
  rw [SiteIndex.exactWidth x.data.e]
  refine ⟨by decide,?_,by decide,by decide,by decide⟩
  intro j hj
  unfold width
  unfold start
  omega

theorem all_iff : Full x W ↔ ∀ i, point x W i = true := by
  rw [← PayCheck.all_sites,← windows_iff 5 _ (live x)]
  exact ⟨fun h j hj => (h ⟨j,hj⟩).success,fun h j => ⟨h j.val j.isLt⟩⟩

theorem owner (h : Full x W) (i : Fin x.data.n) :
    ∃! j, Ticket x W j ∧ start j ≤ i.val ∧ i.val < start j + width x.data.n j := by
  have hit := (ownership (j := i.val / 4096)).mpr ⟨i.isLt,rfl⟩
  exact ⟨_,⟨h ⟨_,(live x _).mp (lt_of_le_of_lt hit.1 i.isLt)⟩,hit⟩,
    fun _ v => (ownership.mp v.2).2.symm⟩

def model : Table x.data.n := Vector.ofFn (canonical x.data.e x.data.q)

theorem full_iff : Full x W ↔ W = model x := by
  rw [all_iff]
  constructor
  · intro h
    apply Vector.ext
    intro i hi
    rw [model,Vector.getElem_ofFn]
    exact (walk_iff _ _ _ _).mp (h ⟨i,hi⟩)
  rintro rfl i
  unfold point
  rw [walk_iff,model,Vector.getElem_ofFn]

theorem site (ok : Full x W) (s : Contour.Site) (t : Fin 11) :
    (W[(x.data.e s).val]).cells[t.val] =
      entry x.data.e x.data.q (Contour.advance^[t.val] (Contour.enter s)) := by
  have h := cell_eq x.data.e x.data.q W[(x.data.e s).val]
    ((all_iff x W).mp ok (x.data.e s)) t
  rw [Scan.init,Equiv.symm_apply_apply] at h
  exact h

theorem position (i : Fin 16796) :
    ∃! k : Fin x.data.n, x.data.e.symm k = SiteIndex.unrank i :=
  ⟨x.data.e (SiteIndex.unrank i),x.data.e.symm_apply_apply _,
    fun _ eq => (x.data.e.symm_apply_eq.mp eq)⟩

theorem rank_cell (q : ExactGap.Weights) (i : Fin 16796) (a : Walk 16796)
    (h : walkOK SiteIndex.numbering q i a = true) (t : Fin 11) :
    let s := Contour.advance^[t.val] (Contour.enter (SiteIndex.unrank i))
    a.cells[t.val] = (SiteIndex.rank (Contour.finish s), ExactGap.num q s) :=
  cell_eq _ _ _ h t

end PayWalk
