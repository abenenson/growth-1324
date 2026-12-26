module

public import Growth1324.Lower.Finite.Sites.KeptSums.RecordKeys
public import Growth1324.Lower.Data.Facts.Sites.SameTable.Part000
public import Growth1324.Lower.Data.Facts.Sites.SameTable.Part001
public import Growth1324.Lower.Data.Facts.Sites.SameTable.Part002

/-! # One table of kept sums

The walks read the shared number `keep` by places. The runs and the bills read the kept sums by codes, from the table of
`KeepStore`. Here both are compared at all 60,000 places, so the walks add the very numbers that are proved to be lower
bounds there. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open KeepStore (walkQ equals Stored)

theorem all_same : Stored Rule.Real.nameAt KeepStore.kept.rack.read (equals keep) 0 60000 :=
  (Stored.join (a := 0) (n := 28000) (m := 32000) (Stored.join (a := 0) (n := 12000) (m := 16000) (Stored.join (a := 0) (n := 4000) (m := 8000) (Stored.walk names_ok (by decide) same0)
    (Stored.join (a := 4000) (n := 4000) (m := 4000) (Stored.walk names_ok (by decide) same1)
    (Stored.walk names_ok (by decide) same2)))
    (Stored.join (a := 12000) (n := 8000) (m := 8000) (Stored.join (a := 12000) (n := 4000) (m := 4000) (Stored.walk names_ok (by decide) same3)
    (Stored.walk names_ok (by decide) same4))
    (Stored.join (a := 20000) (n := 4000) (m := 4000) (Stored.walk names_ok (by decide) same5)
    (Stored.walk names_ok (by decide) same6))))
    (Stored.join (a := 28000) (n := 16000) (m := 16000) (Stored.join (a := 28000) (n := 8000) (m := 8000) (Stored.join (a := 28000) (n := 4000) (m := 4000) (Stored.walk names_ok (by decide) same7)
    (Stored.walk names_ok (by decide) same8))
    (Stored.join (a := 36000) (n := 4000) (m := 4000) (Stored.walk names_ok (by decide) same9)
    (Stored.walk names_ok (by decide) same10)))
    (Stored.join (a := 44000) (n := 8000) (m := 8000) (Stored.join (a := 44000) (n := 4000) (m := 4000) (Stored.walk names_ok (by decide) same11)
    (Stored.walk names_ok (by decide) same12))
    (Stored.join (a := 52000) (n := 4000) (m := 4000) (Stored.walk names_ok (by decide) same13)
    (Stored.walk names_ok (by decide) same14)))))

/-- **The number `keep` of each place is the kept sum of its label.** -/
theorem keep_same : ∀ i < 60000, (keep i : ℤ) = keepZ KeepStore.kept.rack.read (widths (Rule.Real.label i)) := all_same.same

/-- One number that is one too large is refused, and so are the numbers of the next places. -/
theorem same_refused : walkQ KeepStore.kept Rule.Real.nameAt (equals keep) 64 44672 = true ∧
    walkQ KeepStore.kept Rule.Real.nameAt (equals fun i ↦ bif Nat.beq i 44680 then Nat.succ (keep i) else keep i) 64 44672 = false ∧
    walkQ KeepStore.kept Rule.Real.nameAt (equals fun i ↦ keep (Nat.succ i)) 64 44672 = false := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
