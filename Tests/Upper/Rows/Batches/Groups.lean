import Tests.Upper.Rows.Batches.Boundaries
import Tests.Upper.Rows.Reads.Refusals
import Tests.Support.Shared.Refuses

open Assembly Graph.Binding Graph.Binding.Mask Coefficient BlockZ
namespace BatchZ

variable {z : Sharded.Input} (a : PlanZ z) (v : ReadZ.PlanR a)
    (ok : ∀ t, ReadZ.shared a v t = true) (i : Addr)

theorem inactive (h : z.data.p.use i = 0) :
    choose z.data.p i = false ∧ ReadZ.item a v i = true := by
  simp [choose,dense,ReadZ.item,h]

theorem invalid (j : ℕ) (bad : 384 ≤ j) : subwindow a v j = false := by
  simp [subwindow,not_lt.mpr bad]

theorem stale (t : Bool) (bad : ¬ ReadZ.FitsF _ (a.data t) (v.layout t)) :
    ¬ ReadZ.Binds a v := fun h => bad (h.2 t)

theorem staleBlock (active : z.data.p.use i ≠ 0)
    (bad : z.data.rows i ≠ block _ (a.data (z.data.p.coarse i)) (a.values i)) :
    ¬ ReadZ.Binds a v := fun h => bad (h.1.2 i active)

theorem wrongReadPlan (v' : ReadZ.PlanR a) (_bad : Family a v' 384) (good : Family a v 384) :
    Family a v 384 := by
  refuses exact _bad
  exact good

theorem wrongPacket (y : Sharded.Input) (b : PlanZ y) (w : ReadZ.PlanR b)
    (_bad : Family b w 384) (good : Family a v 384) : Family a v 384 := by
  refuses exact _bad
  exact good

theorem wrongIndex (j k : ℕ) (_bad : Slice a v k) (good : Slice a v j) :
    Slice a v j := by
  refuses exact _bad
  exact good

theorem incomplete (_bad : Family a v 383) (good : Family a v 384) :
    Family a v 384 := by
  refuses exact _bad
  exact good

def shortMask (_bad : Fin 63 → Bool) (good : Fin 64 → Bool) : Fin 64 → Bool := by
  refuses exact _bad
  exact good

def shortField (_bad : Fin 25 → ℤ) (good : FreeRound.Vec) : FreeRound.Vec := by
  refuses exact _bad
  exact good

include ok

theorem missingLast (hi : i.val = 392347) (bad : ReadZ.item a v i ≠ true) :
    subwindow a v 383 ≠ true ∧ ¬ All a v := by
  have fail : subwindow a v 383 ≠ true :=
    fun h => bad (((subSpec a v ok 383).mp h).2 i (by omega))
  exact ⟨fail,fun h => fail (h 383 (by omega))⟩

theorem item (pass : All a v) : ReadZ.item a v i = true :=
  ((subSpec a v ok _).mp (pass (i.val/1024) (by omega))).2 i rfl

theorem row (pass : All a v) (active : z.data.p.use i ≠ 0) :
    ReadZ.check _ (a.data (z.data.p.coarse i)) (v.layout (z.data.p.coarse i))
      (a.constants (z.data.p.coarse i)) (v.words (z.data.p.coarse i)) (v.mode (z.data.p.coarse i))
      (a.values i) (GlobalCheck.payBook z.data) z.data.p z.data.u i z.policy z.data.d = true := by
  have h := item a v ok i pass
  rw [ReadZ.item] at h
  simpa only [ite_eq_right active] using h

theorem retains (pass : All a v) (active : z.data.p.use i ≠ 0) :
    let t := z.data.p.coarse i
    let l := a.constants t
    let x := a.values i
    inputOK _ l x = true ∧ routeOK z.data.d z.data.p i x.coarse x.code = true ∧
    normTest _ x l.u l.b l.H = true ∧
    ReadZ.allReads _ (v.layout t) (v.words t) (v.mode t) x (GlobalCheck.payBook z.data)
      z.data.p z.data.u i z.policy = true := by
  have h := row a v ok i pass active
  simp only [ReadZ.check,Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2⟩

theorem unusedStillReads (s : Fin 8) (_unused : ¬ Used z.data.p i s)
    (active : z.data.p.use i ≠ 0)
    (missing : get (GlobalCheck.payBook z.data) z.data.p z.data.u i ((a.values i).code s) = none) :
    ¬ All a v := by
  intro pass
  exact ReadZ.missing _ _ _ _ _ _ _ _ _ _ _ _ _ s missing (row a v ok i pass active)

theorem usedOutput (pass : All a v) (s : Fin 8) (active : z.data.p.use i ≠ 0)
    (used : Used z.data.p i s) :
    outputOK _ (a.constants (z.data.p.coarse i)) ((GlobalCheck.payBook z.data).out i s) = true := by
  have h := row a v ok i pass active
  simp only [ReadZ.check,Bool.and_eq_true] at h
  have wr := PayCheck.all_sites.mp h.2 s
  rw [write,ite_eq_left used,Bool.and_eq_true] at wr
  exact wr.1

end BatchZ
