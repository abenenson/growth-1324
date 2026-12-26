import Growth1324.Upper.Check.SiteWalk.Boundary.BoundaryRows

/-! Only the live range is inspected. The two ranks use the packet's
existing site numbers. Each site occupies eight consecutive reserve ranks, from 8*i through 8*i+7. -/
namespace BoundaryParts
open Assembly Sharded Signed Graph.Binding.Mask

variable {n : ℕ} (D : Tier n)

def rankRow (n : ℕ) : Reserve n ≃ Fin (n*8) :=
  (Equiv.prodComm _ _).trans finProdFinEquiv

def rankSlot : Reserve n × Fin D.m ≃ Fin (n*8*D.m) :=
  ((rankRow n).prodCongr (Equiv.refl _)).trans finProdFinEquiv

def rankLane : Reserve n × Lane D.r D.k ≃ Fin (n*8*D.m) :=
  ((Equiv.refl _).prodCongr D.idx.symm).trans (rankSlot D)

theorem physical (z : Reserve n) (l : Fin D.m) :
    rankLane D (z,D.idx l) = rankSlot D (z,l) := by
  change rankSlot D (z,D.idx.symm (D.idx l)) = _
  rw [Equiv.symm_apply_apply]

theorem lane_count : D.m = D.r + 8*D.k := by
  simpa only [Lane,Col,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using
    Fintype.card_congr D.idx

theorem reserve_order (i : Fin n) (r : Fin 8) :
    (rankRow n (r,i)).val = r.val + 8*i.val := rfl

inductive Family where
  | slots
  | rows

variable (x : Input) (c : Hoist.Cache x) (t : Bool)

def size : Family → ℕ
  | .slots => x.data.n * 8 * (x.data.tiers t).m
  | .rows => x.data.n * 8

def onSlots (f : Reserve n → Fin D.m → Bool) (i : Fin (n*8*D.m)) : Bool :=
  let q := (rankSlot D).symm i
  f q.1 q.2

def onRows (p : Pattern) (v : Hoist.Features n) (i : Fin (n*8)) : Bool :=
  upAt D v p ((rankRow n).symm i)

def test : (a : Family) → Fin (size x t a) → Bool
  | .slots => onSlots (x.data.tiers t) (combined (x.data.tiers t) c.values (c.matrices t))
  | .rows => onRows (x.data.tiers t) (pattern (x.data.tiers t)) c.values

def via (decode : Fin (n*8*D.m) → Reserve n × Fin D.m)
    (f : Reserve n → Fin D.m → Bool) (i : Fin (n*8*D.m)) : Bool :=
  let q := decode i
  f q.1 q.2

def slotWindow (v : Hoist.Features n) (M : Hoist.Matrix D) (j : ℕ) : Bool :=
  window (via D (rankSlot D).symm (withLimit D v M (2^D.w))) j

def rowWindow (v : Hoist.Features n) (j : ℕ) : Bool :=
  window (onRows D (pattern D) v) j

def check (a : Family) (j : ℕ) : Bool :=
  match a with
  | .slots => slotWindow (x.data.tiers t) c.values (c.matrices t) j
  | .rows => rowWindow (x.data.tiers t) c.values j

theorem check_eq (a : Family) (j : ℕ) : check x c t a j = window (test x c t a) j := by
  cases a <;> rfl

structure Ticket (x : Input) (c : Hoist.Cache x) (t : Bool) (a : Family) (j : ℕ) : Prop where
  checked : check x c t a j = true

def Complete (a : Family) : Prop := ∀ j, start j < size x t a → Ticket x c t a j
/-- A ticket means the window starts within the family and every index with quotient j on division by 4096 passes. -/
theorem ticket_iff {x : Input} {c : Hoist.Cache x} {t : Bool} {a : Family} {j : ℕ} :
    Ticket x c t a j ↔ start j < size x t a ∧
      ∀ p : Fin (size x t a), p.val / 4096 = j → test x c t a p = true := by
  refine Iff.trans (b := check x c t a j = true) ⟨Ticket.checked,Ticket.mk⟩ ?_
  rw [check_eq,window_iff]

theorem covered (a : Family) : Complete x c t a ↔ ∀ p, test x c t a p = true := by
  constructor
  · intro h p
    have b := (ownership (j := p.val / 4096)).mpr ⟨p.isLt,rfl⟩
    exact (ticket_iff.mp (h _ (lt_of_le_of_lt b.1 p.isLt))).2 p rfl
  exact fun h j b => ticket_iff.mpr ⟨b,fun p _ => h p⟩
/-- Slot completeness is equivalent to passing the combined test at every reserve and physical lane. -/
theorem slots_iff :
    Complete x c t .slots ↔
      ∀ z l, combined (x.data.tiers t) c.values (c.matrices t) z l = true := by
  rw [covered]
  constructor
  · intro h z l
    have b := h (rankSlot (x.data.tiers t) (z,l))
    simpa only [test,onSlots,Equiv.symm_apply_apply] using b
  intro h p
  exact h _ _
/-- Row completeness is equivalent to passing the upward test at every reserve. -/
theorem rows_iff :
    Complete x c t .rows ↔
      ∀ z, upAt (x.data.tiers t) c.values (pattern (x.data.tiers t)) z = true := by
  rw [covered]
  constructor
  · intro h z
    have b := h (rankRow x.data.n z)
    simpa only [test,onRows,Equiv.symm_apply_apply] using b
  intro h p
  exact h _

/-- Optional independent checks for the three predicates on one interval.
Use a combined ticket directly to share lane, boundary, X and row reads. -/
structure Nearest (x : Input) (c : Hoist.Cache x) (t : Bool) (j : ℕ) : Prop where
  ok : window (onSlots (x.data.tiers t)
    (nearAt (x.data.tiers t) c.values (c.matrices t))) j = true

structure Placement (x : Input) (c : Hoist.Cache x) (t : Bool) (j : ℕ) : Prop where
  ok : window (onSlots (x.data.tiers t) (placeAt (x.data.tiers t))) j = true

structure Layout (x : Input) (c : Hoist.Cache x) (t : Bool) (j : ℕ) : Prop where
  ok : window (onSlots (x.data.tiers t) (fieldAt (x.data.tiers t))) j = true

structure Pieces (x : Input) (c : Hoist.Cache x) (t : Bool) (j : ℕ) : Prop where
  nearest : Nearest x c t j
  placement : Placement x c t j
  layout : Layout x c t j

theorem pieces_iff (j : ℕ) : Ticket x c t .slots j ↔ Pieces x c t j := by
  constructor
  · intro h
    obtain ⟨b,all⟩ := (window_iff _).mp h.checked
    have get (p : Fin (size x t .slots)) (i : p.val / 4096 = j) :=
      (combined_iff (x.data.tiers t) c.values (c.matrices t)
        ((rankSlot (x.data.tiers t)).symm p).1 ((rankSlot (x.data.tiers t)).symm p).2).mp (all p i)
    exact ⟨⟨(window_iff _).mpr ⟨b,fun p i => (get p i).1⟩⟩,
      ⟨(window_iff _).mpr ⟨b,fun p i => (get p i).2.1⟩⟩,
      ⟨(window_iff _).mpr ⟨b,fun p i => (get p i).2.2⟩⟩⟩
  intro h
  obtain ⟨b,all⟩ := (window_iff _).mp h.nearest.ok
  refine ⟨(window_iff _).mpr ⟨b,?_⟩⟩
  intro p i
  exact (combined_iff (x.data.tiers t) c.values (c.matrices t)
    ((rankSlot (x.data.tiers t)).symm p).1 ((rankSlot (x.data.tiers t)).symm p).2).mpr
      ⟨all p i,((window_iff _).mp h.placement.ok).2 p i,((window_iff _).mp h.layout.ok).2 p i⟩

end BoundaryParts
