import Growth1324.Upper.Check.Receipts.Families

/-! Identify the precise additional local guards relative to the rational checks.
With shared copy checks, a passing block supplies the output fit bound. `destExtra` still requires space for each requested destination. -/
namespace Unified
open GlobalCheck Coefficient

variable {x : Sharded.Input} (a : BlockZ.PlanZ x) (v : ReadZ.PlanR a) (c : CopyZ.PlanC x)

def blockExtra (i : Fin 392348) : Prop :=
  let t := x.data.p.coarse i
  x.data.p.use i ≠ 0 →
    ReadZ.guards _ (v.words t) (v.mode t) (a.values i) (payBook x.data) x.data.p x.data.u i = true ∧
    BlockZ.guards _ (a.constants t) (a.values i) (payBook x.data) x.data.p i = true

theorem blockExact (bind : ReadZ.Binds a v) (ok : ∀ t, ReadZ.shared a v t = true)
    (i : Fin 392348) :
    ReadZ.item a v i = true ↔ blockExtra a v i ∧ Sharded.row x i = true := by
  by_cases active : x.data.p.use i = 0
  · simp [ReadZ.item,blockExtra,Sharded.row,active]
  have h := Bool.and_eq_true_iff.mp (ok (x.data.p.coarse i))
  simp only [ReadZ.item,blockExtra,Sharded.row,decide_eq_true_eq,
    Ne,active,not_false_eq_true,true_implies,ite_false]
  rw [bind.1.2 i active,bind.1.1 _,and_assoc]
  exact ReadZ.client _ _ _ _ _ _ _ _ _ _ _ _ _ (bind.2 _) h.2 h.1

def space {m : ℕ} (D : CopyZ.Layout m) (G : ℤ) :=
  G < Packed.base D.beta ∧ BlockZ.room D.t m D.b (CopyZ.q D G) = true

def destExtra (i : Fin 392348) :=
  ∀ s, CopyZ.requested x.data.p i s → space c.D (c.dest i s)

def labelExtra (l : Fin 6919) :=
  CopyZ.marked x.data.p l →
    CopyZ.fits c.D (x.data.label l) = true ∧ space c.D (c.label l)

theorem destExact (bind : CopyZ.Binds c) (cs : CopyZ.shared a c = true)
    (factorOK : factor (payBook x.data) (x.policy true) x.transfer = true)
    (i : Fin 392348) (hit : ReadZ.item a v i = true) :
    CopyZ.destination c i = true ↔ destExtra c i ∧ Sharded.destination x i = true := by
  rw [CopyZ.destination,PayCheck.all_sites,Sharded.destination,PayCheck.all_sites,destExtra,
    ← forall_and]
  apply forall_congr'
  intro s
  change (if CopyZ.requested x.data.p i s then _ else _) = true ↔
    _ ∧ (if CopyZ.requested x.data.p i s then _ else _) = true
  by_cases selected : CopyZ.requested x.data.p i s
  · rw [ite_eq_left selected,ite_eq_left selected,bind.2.1 i s selected,
      CopyZ.compareSpec _ _ _ _ _ _ bind.1 factorOK (Bool.and_eq_true_iff.mp cs).1
        (CopyZ.reuse a v c cs i s selected hit) _]
    exact and_congr ⟨fun h _ => h,fun h => h selected⟩ Iff.rfl
  simp [selected]

theorem labelExact (bind : CopyZ.Binds c) (ready : CopyZ.ready c.D = true)
    (factorOK : factor (payBook x.data) (x.policy true) x.transfer = true)
    (l : Fin 6919) :
    CopyZ.tag c l = true ↔ labelExtra c l ∧ Sharded.tag x l = true := by
  unfold CopyZ.tag labelExtra Sharded.tag
  change (if CopyZ.marked x.data.p l then _ else _) = true ↔
    _ ∧ (if CopyZ.marked x.data.p l then _ else _) = true
  by_cases marked : CopyZ.marked x.data.p l
  · rw [ite_eq_left marked,ite_eq_left marked,bind.2.2 l marked,Bool.and_eq_true]
    constructor
    · rintro ⟨fits,ok⟩
      have h := (CopyZ.compareSpec _ _ _ _ _ _ bind.1 factorOK ready fits _).mp ok
      exact ⟨fun _ => ⟨fits,h.1⟩,h.2⟩
    rintro ⟨extra,ok⟩
    obtain ⟨fits,room⟩ := extra marked
    exact ⟨fits,(CopyZ.compareSpec _ _ _ _ _ _ bind.1 factorOK ready fits _).mpr ⟨room,ok⟩⟩
  simp [marked]

end Unified
