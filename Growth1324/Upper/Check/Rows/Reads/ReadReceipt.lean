import Growth1324.Upper.Check.Rows.Reads.ReadTest

open BlockZ
namespace ReadZ

variable {z : Sharded.Input} (a : PlanZ z)

structure PlanR {z : Sharded.Input} (a : PlanZ z) where
  layout : (t : Bool) → Layout (z.data.tiers t)
  words : (t : Bool) → Words (z.data.tiers t)
  mode : Bool → Bool

variable (v : PlanR a)

def Binds := BlockZ.Binds a ∧ ∀ t, FitsF _ (a.data t) (v.layout t)

def shared (t : Bool) :=
  BlockZ.shared a t && ready _ (a.data t) (v.layout t) (a.constants t) (v.words t) (v.mode t)

def item (i : Fin 392348) :=
  let t := z.data.p.coarse i
  if z.data.p.use i = 0 then true else
    check _ (a.data t) (v.layout t) (a.constants t) (v.words t) (v.mode t)
      (a.values i) (GlobalCheck.payBook z.data) z.data.p z.data.u i z.policy z.data.d

theorem project (bind : Binds a v) (ok : ∀ t, shared a v t = true)
    (i : Fin 392348) (pass : item a v i = true) : BlockZ.item a i = true := by
  simp only [item,BlockZ.item] at pass ⊢
  by_cases hi : z.data.p.use i = 0
  · rw [ite_eq_left hi]
  rw [ite_eq_right hi] at pass ⊢
  exact ((replace _ _ _ _ _ _ _ _ _ _ _ _ _ (bind.2 _) (Bool.and_eq_true_iff.mp
    (ok (z.data.p.coarse i))).2).mp pass).2

theorem window (bind : Binds a v) (ok : ∀ t, shared a v t = true)
    (j : ℕ) (pass : Sharded.window (item a v) j = true) :
    Sharded.window (BlockZ.item a) j = true := by
  obtain ⟨valid,all⟩ := (Sharded.window_iff _).mp pass
  exact (Sharded.window_iff _).mpr ⟨valid,fun i hi => project a v bind ok i (all i hi)⟩
/-- Given binding and both shared checks, 96 passing read windows establish completeness for the block rows. -/
theorem complete (bind : Binds a v) (ok : ∀ t, shared a v t = true)
    (all : ∀ j, j < 96 → Sharded.window (item a v) j = true) :
    Sharded.Complete z Sharded.block 96 :=
  BlockZ.complete a bind.1 (fun t => (Bool.and_eq_true_iff.mp (ok t)).1)
    (fun j hj => window a v bind ok j (all j hj))

end ReadZ
