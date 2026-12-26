import Growth1324.Upper.Check.Rows.Copies.CopyReceipt
import Growth1324.Upper.Check.Numbering.JointPacket

open Sharded
namespace CopyZ

variable {z : Sharded.Input} (a : BlockZ.PlanZ z) (r : ReadZ.PlanR a) (c : PlanC z)
/-- Combine the shared, key and mask evidence with bound plans, shared checks and passing windows to obtain the joint bundle. -/
theorem bundle {C : PayPack.Columns} {d : ContourParts.Directory} {cap : ℕ} {ns : List ℕ}
    (common : Joint.Shared z C d cap ns) (keys : Complete z key 128) (masks : Complete z mask 96)
    (rb : ReadZ.Binds a r) (rs : ∀ t, ReadZ.shared a r t = true)
    (bind : Binds c) (h : shared a c = true)
    (blocksOK : ∀ j, j < 96 → window (ReadZ.item a r) j = true)
    (destOK : ∀ j, j < 96 → window (destination c) j = true)
    (labelsOK : ∀ j, j < 2 → window (tag c) j = true) :
    Joint.Bundle z C d cap ns := by
  obtain ⟨copies,labels⟩ := complete a r c bind h common.transfer blocksOK destOK labelsOK
  exact ⟨common,keys,masks,ReadZ.complete a r rb rs blocksOK,copies,labels⟩

end CopyZ
