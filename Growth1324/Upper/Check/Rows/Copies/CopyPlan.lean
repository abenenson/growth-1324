import Growth1324.Upper.Check.Rows.Copies.CopyTest

open Assembly Graph.Binding Graph.Binding.Mask Coefficient
namespace CopyZ

structure PlanC (z : Sharded.Input) where
  D : Layout z.transfer.m
  dest : Fin 392348 → Fin 8 → ℤ
  label : Fin 6919 → ℤ

variable {z : Sharded.Input} (a : BlockZ.PlanZ z) (r : ReadZ.PlanR a) (c : PlanC z)

abbrev requested (p : Plan) (i : Fin 392348) (s : Fin 8) :=
  Used p i s ∧ p.coarse i = false ∧ p.usc i < 256 ∧ (p.usc i).testBit s = true

abbrev marked (p : Plan) (l : Fin 6919) :=
  0 < l.val ∧ l.val ≤ 6918 ∧ p.labc l = true

def Binds := matchesTransfer z.transfer c.D ∧
  (∀ i s, requested z.data.p i s → z.transfer.dest i s = value c.D.g (c.dest i s)) ∧
  ∀ l, marked z.data.p l → z.transfer.label l = value c.D.g (c.label l)

def shared := ready c.D && decide (∀ j, (a.constants false).wc ≤ c.D.cap j)

def destination (i : Fin 392348) :=
  PayCheck.every fun s : Fin 8 =>
    if requested z.data.p i s then
      compareZ (z.policy true) z.transfer c.D (z.data.out i s) (c.dest i s) (z.data.u.dest i s)
    else true

def tag (l : Fin 6919) :=
  if marked z.data.p l then
    fits c.D (z.data.label l) &&
    compareZ (z.policy true) z.transfer c.D (z.data.label l) (c.label l) (z.data.u.label l)
  else true
/-- Under the shared copy check, a passing read supplies the copy input bounds for each requested slot. -/
theorem reuse (h : shared a c = true) (i : Fin 392348) (s : Fin 8)
    (hit : requested z.data.p i s) (pass : ReadZ.item a r i = true) :
    fits c.D (z.data.out i s) = true := by
  simp only [ReadZ.item,ite_eq_right (used_nonzero hit.1),ReadZ.check,
    Bool.and_eq_true] at pass
  have st := pass.2
  unfold BlockZ.storeZ at st
  rw [PayCheck.all_sites] at st
  have store := st s
  rw [BlockZ.write,ite_eq_left hit.1,Bool.and_eq_true] at store
  have u := store.1
  unfold BlockZ.outputOK at u
  rw [decide_eq_true_eq,hit.2.1] at u
  unfold shared at h
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  unfold fits
  apply decide_eq_true
  intro j
  exact (u (c.D.pick j)).trans (h.2 j)

theorem fromTier (h : Sharded.tierGuards z = true) :
    factor (GlobalCheck.payBook z.data) (z.policy true) z.transfer = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

end CopyZ
