import Tests.Upper.Receipts.OneSourceRefusals

namespace UnifiedTests
open Unified

theorem offset (n : ℕ) (x : ℤ) :
    matchesAt ⟨n,x⟩ (n+1) x = true ↔ x = 0 := by
  rw [rescale _ _ (Nat.le_succ _)]
  change x * (2:ℤ)^(n+1-n) = x ↔ x = 0
  rw [show n+1-n = 1 by omega,pow_one]
  omega

theorem changedSign (n : ℕ) (x : ℤ) :
    matchesAt ⟨n,x⟩ n (-x) = true ↔ x = 0 := by
  rw [fixed]
  omega

variable (p : Packet) (w : Literals p)

theorem staleH (i : Fin p.move.m) (j : Fin 26)
    (bad : matchesAt (w.H i j) p.move.layout.h (p.move.layout.H i j) ≠ true) :
    ¬ Agrees p w := fun h =>
  bad (PayCheck.all_sites.mp (((literal_iff p w).mpr h).2.2.1 i) j)

theorem staleV (j : Fin 26)
    (bad : matchesAt (w.V j) p.move.layout.e (p.move.layout.V j) ≠ true) :
    ¬ Agrees p w := fun h =>
  bad (PayCheck.all_sites.mp ((literal_iff p w).mpr h).2.2.2.1 j)

theorem staleR (t : Bool) (i : Fin 8) (l : Fin (p.decks t).l) (k : Fin 26)
    (bad : matchesAt (w.R t i l k) (p.side t).e ((p.side t).R i l k) ≠ true) :
    ¬ Agrees p w := fun h =>
  bad (PayCheck.all_sites.mp (((literal_iff p w).mpr h).1 t i l).2 k)

theorem staleRow (i : Fin 392348) (active : p.p.use i.val ≠ 0)
    (bad : rowOK (p.side (p.p.coarse i)) (p.values i) (w.block i) ≠ true) :
    ¬ Agrees p w := fun h => bad (((literal_iff p w).mpr h).2.1 i active)

theorem staleCode (i : Fin 392348) (active : p.p.use i.val ≠ 0) (s : Fin 8)
    (bad : (w.block i).code s ≠ (p.values i).code s) :
    ¬ Agrees p w := by
  apply staleRow p w i active
  intro h
  exact bad ((of_decide_eq_true h).2.1 s)

theorem wrongTier (i : Fin 392348) (active : p.p.use i.val ≠ 0)
    (bad : (w.block i).coarse ≠ (p.values i).coarse) :
    ¬ Agrees p w := by
  apply staleRow p w i active
  intro h
  exact bad (of_decide_eq_true h).1

theorem staleG (i : Fin 392348) (active : p.p.use i.val ≠ 0)
    (bad : matchesAt (w.block i).G (p.side (p.p.coarse i)).g (p.values i).G ≠ true) :
    ¬ Agrees p w := by
  apply staleRow p w i active
  intro h
  exact bad (of_decide_eq_true h).2.2.2.2

theorem inactive (i : Fin 392348) (idle : p.p.use i.val = 0) :
    ReadZ.item (blocks p) (reads p) i = true ∧ blockExtra (blocks p) (reads p) i := by
  have off : (input p).data.p.use i.val = 0 := idle
  exact ⟨ReadZ.inactive _ _ i off,fun active => False.elim (active off)⟩

end UnifiedTests
