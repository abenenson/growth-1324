import Growth1324.Upper.Check.Contours.Production.Checkpoints.FineStep
import Growth1324.Upper.Check.Contours.Production.Checkpoints.CoarseCheckpoints
import Growth1324.Upper.Data.Sites.Coarse.Plan.AllConstants

/-! The step and the site test of the coarse walk, as in the fine tier. No close word is stored. -/
namespace RealPacket
open Word22 RealWalk

/-- The close word of a coarse site, computed. -/
noncomputable def closeC (i : ℕ) : ℕ :=
  strict (CloseRule.raw _root_.Tables.coarseKit 26 fun j => feat (26*i+j)) fun p =>
    (p - (p &&& _root_.Tables.coarseKit.mask)) >>> 60 + _root_.Tables.coarseKit.lift

theorem closeC_eq (i : ℕ) :
    closeC i = CloseRule.rule _root_.Tables.coarseKit _root_.Tables.phi i := by
  have e : (fun j => feat (26*i+j)) = CloseRule.feature _root_.Tables.phi i :=
    funext fun j => feat_eq _
  rw [closeC,strict_eq,e]
  rfl

/-- Bits of one reserve: 185 lanes of 192 bits. -/
def laneBitsC : ℕ := (30+162)*(2*92+1)

noncomputable def stepC (i u : ℕ) : ℕ :=
  strict (qOf (RealWalk.real.node i)) fun q => strict (siteOf (RealWalk.real.node i)) fun s =>
    strict (q * Packed.saturate laneBitsC 7 u +
      (Packed.Q - q) * Packed.insertZero laneBitsC FoldTables.coarseBlank (closeC s) +
      FoldTables.coarseOffsets) fun p => (p - (p &&& FoldTables.coarseMask)) >>> 30
/-- The coarse step agrees with the packed token step on the state record and the computed close word. -/
theorem stepC_eq (i u : ℕ) : stepC i u =
    Packed.token ((30+162)*(2*92+1)) 7 (qOf (RealWalk.real.node i)) u
      (CloseRule.rule _root_.Tables.coarseKit _root_.Tables.phi (siteOf (RealWalk.real.node i)))
      FoldTables.coarseBlank FoldTables.coarseOffsets FoldTables.coarseMask := by
  rw [stepC,strict_eq,strict_eq,strict_eq,closeC_eq]
  rfl

/-- `P` gives the parts of the coarse fold bank by number. -/
noncomputable def goodC (P : ℕ → ℕ) (i v : ℕ) : Bool :=
  strict (RealWalk.real.node i) fun w =>
    cond (Nat.beq (kOf w) 0) (Nat.beq v (Coarse.point P (1480*rOf w))) true
/-- At a boundary state, passing goodC identifies the word with the coarse checkpoint selected by the record. -/
theorem goodC_read {P : ℕ → ℕ} {i v : ℕ} (h : goodC P i v = true)
    (k : kOf (RealWalk.real.node i) = 0) : v = Coarse.point P (1480*rOf (RealWalk.real.node i)) := by
  rw [goodC,strict_eq,k] at h
  exact Nat.eq_of_beq_eq_true h

noncomputable abbrev rootC : ℕ := FoldTables.coarseRoot

end RealPacket
