import Growth1324.Upper.Check.Receipts.Evidence
import Tests.Upper.Basis.ReserveRefusals
import Tests.Support.Shared.Refuses

/-! Type-level substitutions, positive consumers and rejection of a stale reserve entry. -/
namespace GaugeTests
open Gauge PayTab

variable (p q : Packet) (v w : TreeCache (input p)) (C D : PayShare.Columns)
  {d : ContourParts.Directory} {cc cap : ℕ} {ns : List ℕ}

/-- A foreign packet or a changed cache, columns or cap cannot supply this client. -/
theorem indices (u : TreeCache (input q)) (_other : Evidence q u C d cc cap ns)
    (_cache : Evidence p w C d cc cap ns) (_cols : Evidence p v D d cc cap ns)
    (_caps : Evidence p v C d cap cc ns) (_prior : Joined p v C d cc cap ns)
    (good : Evidence p v C d cc cap ns) : Evidence p v C d cc cap ns := by
  refuses exact _other
  refuses exact _cache
  refuses exact _cols
  refuses exact _caps
  refuses exact _prior
  exact good

theorem components (a : BasisHeader.Data (input p))
    (_wrong : BasisHeader.Checked (input p) v C a (fun _ => 40))
    (_other : Unified.Work (packet q)) (h : Evidence p v C d cc cap ns) :
    BasisHeader.Checked (input p) v C (tables p) (fun _ => 40) ∧ Unified.Work (packet p) := by
  constructor
  · refuses exact _wrong
    exact Gauge.header p v C h
  refuses exact _other
  exact h.work

/-- The auxiliary arguments can always be supplied from the same evidence.
This does not assert existence of a successful production packet. -/
theorem compatible (h : Evidence p v C d cc cap ns) :
    ∃ (a : BasisHeader.Data (input p)) (other : Packet),
      BasisHeader.Checked (input p) v C a (fun _ => 40) ∧ Unified.Work (packet other) :=
  ⟨tables p, p, Gauge.header p v C h, h.work⟩

theorem selfComponents (h : Evidence p v C d cc cap ns) :
    BasisHeader.Checked (input p) v C (tables p) (fun _ => 40) ∧ Unified.Work (packet p) :=
  components p p v C (tables p) (Gauge.header p v C h) h.work h

theorem uniqueShift (h : Evidence p v C d cc cap ns) (δ : Bool → ℕ)
    (checked : BasisHeader.Checked (input p) v C (tables p) δ) : δ = fun _ => 40 := by
  funext t
  exact Nat.add_left_cancel ((of_decide_eq_true (checked.aligned t)).trans
    (shift p t (h.work.sides t)).symm)

theorem excludeOld (h : Evidence p v C d cc cap ns) :
    ¬ BasisHeader.Checked (input p) v C (tables p) (fun _ => 39) := by
  intro bad
  exact (by decide : (39 : ℕ) ≠ 40) (congrFun (uniqueShift p v C h _ bad) false)

theorem offScale (h : Evidence p v C d cc cap ns) (t : Bool) :
    ExtraZ.check (input p).data.e p.q (tables p t) 39 = false ∧
    ExtraZ.check (input p).data.e p.q (tables p t) 41 = false :=
  ExtraHostile.off_scale _ _ _ (shift p t (h.work.sides t))

theorem accepted (h : Evidence p v C d cc cap ns) :
    Sharded.accept (input p) = true ∧ GlobalCheck.accept (input p).data = true :=
  Unified.accepted (packet p) (Gauge.join p v C h)

theorem columnUnique {n : ℕ} {b : PayCheck.Book n} (src : BasisZ.Source C b)
    {β γ : ℤ} {f g : Fin n → ℤ} {x y : FreeRound.Vec} (same : x = y)
    (left : BasisZ.column C β x f = true) (right : BasisZ.column C γ y g = true)
    (i : Fin n) : f i = g i := by
  subst y
  have mix := PayPack.mixSpec src.1 src.2 x
  have l := ((BasisPack.check_iff (g := BasisZ.extendZ f) (β := β) src.1 mix).mp left).2
    i.val i.isLt
  have r := ((BasisPack.check_iff (g := BasisZ.extendZ g) (β := γ) src.1 mix).mp right).2
    i.val i.isLt
  have eq := l.symm.trans r
  simpa only [BasisZ.extendZ,dite_eq_left i.isLt] using eq

/-- A stale X or Y under the same source vector fails the actual packed Boolean,
even if the alternate table changes its bias. -/
theorem stale (h : Evidence p v C d cc cap ns) (t : Bool) (r : Fin 8)
    (l : Fin (p.sheets t).l) (i : Fin 16796) (a : BasisZ.Tables 16796 (p.sheets t).l)
    (bad : ((tables p t).F r l = a.F r l ∧ (tables p t).X r l i ≠ a.X r l i) ∨
      ((tables p t).R r l = a.R r l ∧ (tables p t).Y r l i ≠ a.Y r l i)) :
    BasisZ.check a C = false := by
  apply Bool.eq_false_of_not_eq_true
  intro alt
  have src := BasisHeader.source (input p) v C h.paid.columns
  have old := Bool.and_eq_true_iff.mp
    (PayCheck.all_sites.mp (PayCheck.all_sites.mp (h.packed t) r) l)
  have new := Bool.and_eq_true_iff.mp
    (PayCheck.all_sites.mp (PayCheck.all_sites.mp alt r) l)
  rcases bad with hX | hY
  · exact hX.2 (columnUnique C src hX.1 old.1 new.1 i)
  exact hY.2 (columnUnique C src hY.1 old.2 new.2 i)

theorem badScale (t : Bool) (bad : (tables p t).σF + 40 ≠ (tables p t).σR) :
    ¬ Evidence p v C d cc cap ns :=
  fun h => bad (shift p t (h.work.sides t))

end GaugeTests
