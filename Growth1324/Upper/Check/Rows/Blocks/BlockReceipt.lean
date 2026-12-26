import Growth1324.Upper.Check.Rows.Blocks.BlockRowTest

namespace BlockZ

/-- The packet fixes the active tier at each address. -/
structure PlanZ (z : Sharded.Input) where
  data : (t : Bool) → Data (z.data.tiers t)
  constants : (t : Bool) → TablesZ (z.data.tiers t)
  values : (i : Fin 392348) → Input (z.data.tiers (z.data.p.coarse i))

variable {z : Sharded.Input} (a : PlanZ z)

def shared (t : Bool) := ready _ (a.data t) (a.constants t) (z.policy t)

def item (i : Fin 392348) :=
  let t := z.data.p.coarse i
  if z.data.p.use i = 0 then true else
    check _ (a.data t) (a.constants t) (a.values i) (GlobalCheck.payBook z.data)
      z.data.p z.data.u i z.policy z.data.d

def Binds :=
  (∀ t, z.expansion t = expansion _ (a.data t)) ∧
  ∀ i : Fin 392348, z.data.p.use i ≠ 0 →
    z.data.rows i = block _ (a.data (z.data.p.coarse i)) (a.values i)

theorem oneRow (bind : Binds a) (ok : ∀ t, shared a t = true)
    (i : Fin 392348) (h : item a i = true) : Sharded.row z i = true := by
  by_cases hi : z.data.p.use i = 0
  · apply decide_eq_true
    exact fun hn => False.elim (hn hi)
  apply typed z i _ (a.constants (z.data.p.coarse i)) (a.values i)
    (bind.2 i hi) (bind.1 _)
  simp only [item,ite_eq_right hi] at h
  rw [active,ite_eq_right hi,Bool.and_eq_true]
  exact ⟨ok _,h⟩

theorem receipt (bind : Binds a) (ok : ∀ t, shared a t = true)
    (j : ℕ) (pass : Sharded.window (item a) j = true) :
    Sharded.Receipt z Sharded.block j := by
  obtain ⟨valid,all⟩ := (Sharded.window_iff _).mp pass
  exact ⟨(Sharded.window_iff _).mpr ⟨valid,fun i hi => oneRow a bind ok i (all i hi)⟩⟩
/-- With the plan bound and both shared checks passed, all 96 item windows give block completeness. -/
theorem complete (bind : Binds a) (ok : ∀ t, shared a t = true)
    (all : ∀ j, j < 96 → Sharded.window (item a) j = true) :
    Sharded.Complete z Sharded.block 96 :=
  fun j hj => receipt a bind ok j (all j hj)

theorem lastFailure (i : Fin 392348) (hi : i.val = 392347) (bad : item a i ≠ true) :
    Sharded.window (item a) 95 ≠ true := by
  intro h
  exact bad (((Sharded.window_iff _).mp h).2 i (by omega))

theorem nonDyadic (i : Fin 392348) (used : z.data.p.use i ≠ 0)
    (j : Assembly.Col (z.data.tiers (z.data.p.coarse i)).k)
    (bad : ∀ v : ℤ, (z.data.rows i).x j ≠
      (v : ℚ) / 2^((a.data (z.data.p.coarse i)).r+1)) : ¬ Binds a := by
  intro bind
  apply bad ((a.values i).X j)
  rw [bind.2 i used]
  rfl

end BlockZ
