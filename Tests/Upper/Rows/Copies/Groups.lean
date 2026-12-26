import Tests.Upper.Rows.Copies.Boundaries
import Tests.Upper.Rows.Copies.Refusals
import Growth1324.Upper.Check.Rows.Copies.RowsWithCopies
import Tests.Support.Shared.Refuses

open Coefficient Graph.Binding.Mask Sharded
namespace CopyZ

variable {z : Input} (a : BlockZ.PlanZ z) (r : ReadZ.PlanR a) (c : PlanC z)
    (i : Fin 392348) (s : Fin 8) (l : Fin 6919)

theorem requiredDest (hit : requested z.data.p i s) (pass : destination c i = true) :
    compareZ (z.policy true) z.transfer c.D (z.data.out i s) (c.dest i s)
      (z.data.u.dest i s) = true := by
  have u := PayCheck.all_sites.mp pass s
  rw [ite_eq_left hit] at u
  exact u

theorem missingDest (hit : requested z.data.p i s) (bad : z.data.u.dest i s = none) :
    destination c i ≠ true := by
  intro pass
  have ok := requiredDest c i s hit pass
  rw [bad,compareZ] at ok
  contradiction

theorem missingLabel (hit : marked z.data.p l) (bad : z.data.u.label l = none) :
    tag c l ≠ true := by simp [tag,hit,bad,compareZ]

theorem labelBounds (hit : marked z.data.p l) (j : Fin c.D.k)
    (bad : c.D.cap j < |z.data.label l (c.D.pick j)|) : tag c l ≠ true := by
  intro pass
  rw [tag,ite_eq_left hit,Bool.and_eq_true] at pass
  exact overCap _ _ j bad pass.1

theorem destBounds (h : shared a c = true) (hit : requested z.data.p i s)
    (j : Fin c.D.k) (bad : c.D.cap j < |z.data.out i s (c.D.pick j)|) :
    ReadZ.item a r i ≠ true := by
  intro pass
  exact overCap _ _ j bad (reuse a r c h i s hit pass)

theorem staleCap (j : Fin c.D.k) (bad : c.D.cap j < (a.constants false).wc) :
    shared a c ≠ true := by
  intro h
  unfold shared at h
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  exact bad.not_ge (h.2 j)

theorem inactive (skipRow : z.data.p.use i = 0 ∨ z.data.p.coarse i = true ∨
    256 ≤ z.data.p.usc i) : destination c i = true := by
  apply PayCheck.all_sites.mpr
  intro j
  split
  next hit =>
    rcases skipRow with h | h | h
    · exact False.elim (used_nonzero hit.1 h)
    · exact False.elim (Bool.noConfusion (h.symm.trans hit.2.1))
    · exact False.elim (h.not_gt hit.2.2.1)
  next => rfl

theorem sentinel (h : l.val = 0) : tag c l = true := by simp [tag,marked,h]
theorem unmarked (h : z.data.p.labc l = false) : tag c l = true := by simp [tag,marked,h]

theorem lastDest (hi : i.val = 392347) (bad : destination c i ≠ true) :
    window (destination c) 95 ≠ true :=
  fun h => bad (((window_iff _).mp h).2 i (by omega))

theorem lastLabel (hl : l.val = 6918) (bad : tag c l ≠ true) :
    window (tag c) 1 ≠ true :=
  fun h => bad (((window_iff _).mp h).2 l (by omega))

theorem staleDest (hit : requested z.data.p i s)
    (bad : z.transfer.dest i s ≠ value c.D.g (c.dest i s)) : ¬ Binds c :=
  fun e => bad (e.2.1 i s hit)

theorem staleLabel (hit : marked z.data.p l)
    (bad : z.transfer.label l ≠ value c.D.g (c.label l)) : ¬ Binds c :=
  fun e => bad (e.2.2 l hit)

theorem staleTransfer (bad : ¬ matchesTransfer z.transfer c.D) : ¬ Binds c :=
  fun e => bad e.1

theorem badFactor (j : Field) (ne : j ≠ 0) (hi : j.val < 20) (bad : z.transfer.V j ≠ 0) :
    tierGuards z ≠ true := by
  intro pass
  have u := (Bool.and_eq_true_iff.mp (fromTier pass)).1
  rw [decide_eq_true_eq] at u
  exact bad (u j ne hi)

def wrongLength (_bad : Fin 25 → ℤ) (v : FreeRound.Vec) : FreeRound.Vec := by
  refuses exact _bad
  exact v

def wrongSlot (_bad : Fin 7 → ℤ) (v : Fin 8 → ℤ) : Fin 8 → ℤ := by
  refuses exact _bad
  exact v

def wrongPacket (y : Input) (_bad : PlanC y) (v : PlanC z) : PlanC z := by
  refuses exact _bad
  exact v

theorem wrongBlock (j k : ℕ) (_bad : Receipt z block k)
    (good : Receipt z block j) : Receipt z block j := by
  refuses exact _bad
  exact good

theorem wrongCopy (d : PlanC z) (_bad : Binds d) (good : Binds c) : Binds c := by
  refuses exact _bad
  exact good

theorem wrongCount (_bad : Complete z dest 95) (good : Complete z dest 96) :
    Complete z dest 96 := by
  refuses exact _bad
  exact good

end CopyZ
