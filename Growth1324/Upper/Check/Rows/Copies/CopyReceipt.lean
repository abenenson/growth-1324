import Growth1324.Upper.Check.Rows.Copies.CopyPlan

open Coefficient Sharded
namespace CopyZ

variable {z : Sharded.Input} (a : BlockZ.PlanZ z) (r : ReadZ.PlanR a) (c : PlanC z)

theorem destItem (bind : Binds c) (h : shared a c = true)
    (hf : factor (GlobalCheck.payBook z.data) (z.policy true) z.transfer = true)
    (i : Fin 392348) (blockOK : ReadZ.item a r i = true)
    (pass : destination c i = true) : Sharded.destination z i = true := by
  apply PayCheck.all_sites.mpr
  intro s
  have u := PayCheck.all_sites.mp pass s
  change (if requested z.data.p i s then compareCopy (z.policy true) z.transfer
    (z.data.out i s) (z.transfer.dest i s) (z.data.u.dest i s) else true) = true
  split
  next hit =>
    rw [ite_eq_left hit] at u
    rw [bind.2.1 i s hit]
    exact ((compareSpec _ _ _ _ _ _ bind.1 hf (Bool.and_eq_true_iff.mp h).1
      (reuse a r c h i s hit blockOK) _).mp u).2
  next => rfl

theorem labelItem (bind : Binds c) (h : ready c.D = true)
    (hf : factor (GlobalCheck.payBook z.data) (z.policy true) z.transfer = true)
    (l : Fin 6919) (pass : tag c l = true) : Sharded.tag z l = true := by
  change (if marked z.data.p l then compareCopy (z.policy true) z.transfer
    (z.data.label l) (z.transfer.label l) (z.data.u.label l) else true) = true
  split
  next hit =>
    rw [tag,ite_eq_left hit,Bool.and_eq_true] at pass
    rw [bind.2.2 l hit]
    exact ((compareSpec _ _ _ _ _ _ bind.1 hf h pass.1 _).mp pass.2).2
  next => rfl

theorem destWindow (bind : Binds c) (h : shared a c = true)
    (hf : factor (GlobalCheck.payBook z.data) (z.policy true) z.transfer = true)
    (j : ℕ) (blockOK : window (ReadZ.item a r) j = true)
    (pass : window (destination c) j = true) : Receipt z dest j := by
  obtain ⟨valid,all⟩ := (window_iff _).mp pass
  exact ⟨(window_iff _).mpr ⟨valid,fun i hi =>
    destItem a r c bind h hf i (((window_iff _).mp blockOK).2 i hi) (all i hi)⟩⟩

theorem labelWindow (bind : Binds c) (h : ready c.D = true)
    (hf : factor (GlobalCheck.payBook z.data) (z.policy true) z.transfer = true)
    (j : ℕ) (pass : window (tag c) j = true) : Receipt z label j := by
  obtain ⟨valid,all⟩ := (window_iff _).mp pass
  exact ⟨(window_iff _).mpr ⟨valid,fun l hl => labelItem c bind h hf l (all l hl)⟩⟩

theorem complete (bind : Binds c) (h : shared a c = true)
    (hf : factor (GlobalCheck.payBook z.data) (z.policy true) z.transfer = true)
    (blocksOK : ∀ j, j < 96 → window (ReadZ.item a r) j = true)
    (destOK : ∀ j, j < 96 → window (destination c) j = true)
    (labelsOK : ∀ j, j < 2 → window (tag c) j = true) :
    Complete z dest 96 ∧ Complete z label 2 :=
  ⟨fun j hj => destWindow a r c bind h hf j (blocksOK j hj) (destOK j hj),
    fun j hj => labelWindow c bind (Bool.and_eq_true_iff.mp h).1 hf j (labelsOK j hj)⟩
/-- With both plans bound and the shared and tier checks passed, passing the three window families gives all three completeness results. -/
theorem typed (rb : ReadZ.Binds a r) (rs : ∀ t, ReadZ.shared a r t = true)
    (bind : Binds c) (h : shared a c = true) (tier : tierGuards z = true)
    (blocksOK : ∀ j, j < 96 → window (ReadZ.item a r) j = true)
    (destOK : ∀ j, j < 96 → window (destination c) j = true)
    (labelsOK : ∀ j, j < 2 → window (tag c) j = true) :
    Complete z block 96 ∧ Complete z dest 96 ∧ Complete z label 2 :=
  ⟨ReadZ.complete a r rb rs blocksOK,
    complete a r c bind h (fromTier tier) blocksOK destOK labelsOK⟩

end CopyZ
