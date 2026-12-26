import Growth1324.Upper.Check.Rows.Batches.BatchWindows
import Growth1324.Upper.Check.Rows.Copies.RowsWithCopies

open Graph.Binding Sharded
namespace BatchZ

variable {z : Input} (a : BlockZ.PlanZ z) (v : ReadZ.PlanR a)

theorem quad (ok : ∀ t, ReadZ.shared a v t = true) (j : ℕ) (hj : j < 96) :
    (∀ q : Fin 4, subwindow a v (4*j+q.val) = true) ↔
      window (ReadZ.item a v) j = true := by
  rw [window_iff]
  constructor
  · intro pass
    refine ⟨by unfold Mask.start; omega,?_⟩
    intro i hi
    let q : Fin 4 := ⟨i.val / 1024 - 4*j,by omega⟩
    exact ((subSpec a v ok _).mp (pass q)).2 i (by dsimp [q]; omega)
  rintro ⟨_,pass⟩ q
  exact (subSpec a v ok _).mpr ⟨by omega,fun i hi => pass i (by omega)⟩

def All := ∀ j, j < 384 → subwindow a v j = true

structure Slice (j : ℕ) : Prop where
  valid : subwindow a v j = true

structure Family (count : ℕ) : Prop where
  receipts : ∀ j, j < count → Slice a v j

theorem familySpec : Family a v 384 ↔ All a v :=
  ⟨fun h j hj => (h.receipts j hj).valid,fun h => ⟨fun j hj => ⟨h j hj⟩⟩⟩
/-- Given both shared read checks, the 384 subwindows pass exactly when the 96 row windows pass. -/
theorem windows (ok : ∀ t, ReadZ.shared a v t = true) :
    All a v ↔ ∀ j, j < 96 → window (ReadZ.item a v) j = true := by
  constructor
  · intro pass j hj
    exact (quad a v ok j hj).mp fun q => pass _ (by omega)
  intro pass i hi
  have h : i / 4 < 96 := by omega
  have e := (quad a v ok _ h).mpr (pass _ h) ⟨i%4,by omega⟩
  simpa only [Nat.div_add_mod] using e

theorem complete (bind : ReadZ.Binds a v) (ok : ∀ t, ReadZ.shared a v t = true)
    (pass : All a v) : Complete z block 96 :=
  ReadZ.complete a v bind ok ((windows a v ok).mp pass)

variable (c : CopyZ.PlanC z)
/-- With both plans bound and the shared and tier checks passed, the batch and copy windows give block, destination and label completeness. -/
theorem typed (bind : ReadZ.Binds a v) (ok : ∀ t, ReadZ.shared a v t = true)
    (cb : CopyZ.Binds c) (cs : CopyZ.shared a c = true) (tier : tierGuards z = true)
    (pass : All a v)
    (dst : ∀ j, j < 96 → window (CopyZ.destination c) j = true)
    (lab : ∀ j, j < 2 → window (CopyZ.tag c) j = true) :
    Complete z block 96 ∧ Complete z dest 96 ∧ Complete z label 2 :=
  CopyZ.typed a v c bind ok cb cs tier ((windows a v ok).mp pass) dst lab
/-- Combine shared evidence, keys and masks with bound plans and passing shared checks and windows to obtain the joint bundle. -/
theorem bundle {C : PayPack.Columns} {d : ContourParts.Directory} {cap : ℕ} {ns : List ℕ}
    (common : Joint.Shared z C d cap ns) (keys : Complete z key 128) (masks : Complete z mask 96)
    (bind : ReadZ.Binds a v) (ok : ∀ t, ReadZ.shared a v t = true)
    (cb : CopyZ.Binds c) (cs : CopyZ.shared a c = true) (pass : All a v)
    (dst : ∀ j, j < 96 → window (CopyZ.destination c) j = true)
    (lab : ∀ j, j < 2 → window (CopyZ.tag c) j = true) :
    Joint.Bundle z C d cap ns :=
  CopyZ.bundle a v c common keys masks bind ok cb cs ((windows a v ok).mp pass) dst lab

end BatchZ
