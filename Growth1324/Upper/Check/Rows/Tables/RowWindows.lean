import Growth1324.Upper.Check.Rows.Tables.RowPacket

/-! Ordinals are common to all passes, but their bounds and receipt types
distinguish the tier, pass, bundle and cache. -/
namespace RowSource
open Sharded Graph.Binding.Mask BoundaryParts

inductive Job where
  | sources
  | points (a : Family)

variable (b : Bundle) (c : Hoist.Cache (input b)) (t : Bool)

def extent : Job → ℕ
  | .sources => b.n*8
  | .points a => size (input b) t a

def pred : (a : Job) → Fin (extent b t a) → Bool
  | .sources => testSource (b.decks t)
  | .points .slots => onSlot (b.decks t) c.values (c.matrices t)
  | .points .rows => onBudget (b.decks t) (Hoist.upper (tier (b.decks t)) c.values) (pattern (tier (b.decks t)))

def run (a : Job) (j : ℕ) : Bool :=
  match a with
  | .sources => sourceRun (b.decks t) j
  | .points .slots => slotRun (b.decks t) c.values (c.matrices t) j
  | .points .rows => budgetRun (b.decks t) c.values j

theorem run_eq (a : Job) (j : ℕ) : run b c t a j = window (pred b c t a) j := by
  cases a with
  | sources => rfl
  | points f => cases f <;> rfl

structure Ticket (b : Bundle) (c : Hoist.Cache (input b)) (t : Bool) (a : Job) (j : ℕ) : Prop where
  checked : run b c t a j = true

theorem ticket_iff {a : Job} {j : ℕ} :
    Ticket b c t a j ↔ start j < extent b t a ∧
      ∀ i : Fin (extent b t a), i.val / 4096 = j → pred b c t a i = true :=
  Iff.trans (b := run b c t a j = true) ⟨Ticket.checked,Ticket.mk⟩ (by rw [run_eq,window_iff])

theorem bounded {a : Job} {j : ℕ} (h : Ticket b c t a j) :
    j < BoundaryParts.count (extent b t a) ∧
    0 < width (extent b t a) j ∧ width (extent b t a) j ≤ 4096 ∧
      start j + width (extent b t a) j ≤ extent b t a := by
  have liveRow := ((ticket_iff b c t).mp h).1
  refine ⟨live.mpr liveRow,?_⟩
  unfold width
  omega

def Full (a : Job) : Prop :=
  ∀ j : Fin (BoundaryParts.count (extent b t a)), Ticket b c t a j.val

theorem full_iff (a : Job) : Full b c t a ↔ SliceGuard.Runs (pred b c t a) := by
  constructor
  · exact fun h => ⟨fun j hj => (run_eq b c t a j).symm.trans (h ⟨j,live.mpr hj⟩).checked⟩
  exact fun h j => ⟨(run_eq b c t a _).trans (h.windows j.val (live.mp j.isLt))⟩

theorem owner {a : Job} (h : Full b c t a) (i : Fin (extent b t a)) :
    ∃! j, Ticket b c t a j ∧ start j ≤ i.val ∧
      i.val < start j + width (extent b t a) j := by
  have e := (ownership (j := i.val / 4096)).mpr ⟨i.isLt,rfl⟩
  exact ⟨_,⟨h ⟨_,live.mpr (lt_of_le_of_lt e.1 i.isLt)⟩,e⟩,
    fun _ v => (ownership.mp v.2).2.symm⟩

theorem source_iff : Full b c t .sources ↔ SliceGuard.Valid ((input b).data.tiers t) :=
  (full_iff b c t .sources).trans (valid_iff (b.decks t))

theorem source_window (j : ℕ) :
    run b c t .sources j = SliceGuard.sourceWindow ((input b).data.tiers t) j := by
  have eq : testSource (b.decks t) = SliceGuard.words (tier (b.decks t)) :=
    funext (test_eq _)
  exact congrArg (fun f => window f j) eq

theorem point_eq (a : Family) :
    pred b c t (.points a) = SliceGuard.localTest (input b) c t a := by
  cases a with
  | slots =>
    funext i
    exact slot_eq (b.decks t) c.values (c.matrices t) (2^(b.decks t).w)
      ((rankSlot (tier (b.decks t))).symm i).1 ((rankSlot (tier (b.decks t))).symm i).2
  | rows => exact funext (budget_eq (b.decks t) c.values (pattern (tier (b.decks t))))

theorem point_window (a : Family) (j : ℕ) :
    run b c t (.points a) j = SliceGuard.localWindow (input b) c t a j := by
  rw [run_eq,point_eq,SliceGuard.window_eq]
  rfl

theorem local_iff (a : Family) (j : ℕ) :
    Ticket b c t (.points a) j ↔ SliceGuard.Local (input b) c t a j := by
  refine Iff.trans (b := run b c t (.points a) j = true) ⟨Ticket.checked,Ticket.mk⟩ ?_
  rw [point_window]
  exact ⟨SliceGuard.Local.mk,SliceGuard.Local.checked⟩

theorem points_iff :
    (∀ a, Full b c t (.points a)) ↔ SliceGuard.Points (input b) c t := by
  constructor
  · exact fun h a j hj => (local_iff b c t a j).mp (h a ⟨j,live.mpr hj⟩)
  exact fun h a j => (local_iff b c t a j.val).mpr (h a _ (live.mp j.isLt))

theorem complete_iff :
    (∀ a, Full b c t a) ↔ ∀ a, BoundaryParts.Complete (input b) c t a := by
  rw [← SliceGuard.all_iff,← source_iff b c t,← points_iff b c t]
  exact ⟨fun h => ⟨h .sources,fun a => h (.points a)⟩,
    fun h => fun | .sources => h.1 | .points a => h.2 a⟩

end RowSource
