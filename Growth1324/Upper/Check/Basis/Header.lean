import Growth1324.Upper.Check.Basis.ReserveTest
import Growth1324.Upper.Check.Walks.HeaderPayments

namespace BasisHeader
open PayTab Sharded GlobalCheck BoundaryParts Assembly Coefficient

variable (x : Input) (T : TreeCache x) (C : PayShare.Columns)

def residual (i : Fin x.data.n) : Bool :=
  let f := unpack (signed x T i)
  transferAt (x.policy true) x.transfer f i && decide (∀ t, siteOK (x.policy t) f = true)

theorem source (h : PaySite.pre x T C = true) : BasisZ.Source C (treeBook x T) :=
  BasisZ.source_group C (b := treeBook x T) (f := PaySite.psi x T) h

theorem residual_iff :
    Five x (residual x T) ↔
    (∀ t, sites (treeBook x T) (x.policy t) = true) ∧
    ∀ i, transferAt (x.policy true) x.transfer (unpack ((treeBook x T).φ i)) i = true := by
  simp only [five_iff,residual,Bool.and_eq_true,decide_eq_true_eq,sites,PayCheck.all_sites]
  exact ⟨fun h => ⟨fun t i => (h i).2 t,fun i => (h i).1⟩,
         fun h i => ⟨h.2 i,fun t => h.1 t i⟩⟩

def col (t : Bool) (i : Fin x.data.n) :=
  columns (x.data.tiers t) (x.expansion t) (Scan.B x.data.e (ExactGap.bias x.data.q))
    (unpack ((treeBook x T).φ i)) i

theorem splitSite (i : Fin x.data.n) :
    PayBranch.treeSite x T i = true ↔ residual x T i = true ∧ ∀ t, col x T t i = true := by
  unfold PayBranch.treeSite atSite residual col
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun h => ⟨⟨h.1,fun t => (h.2 t).1⟩,fun t => (h.2 t).2⟩,
    fun h => ⟨h.1.1,fun t => ⟨h.1.2 t,h.2 t⟩⟩⟩

theorem splitTier (t : Bool) :
    (∀ i, col x T t i = true) ↔
      basis (treeBook x T) (x.data.tiers t) (x.expansion t) = true ∧
        extraOK x.data.e x.data.q (x.data.tiers t) = true := by
  rw [extraOK,column_iff,basis,PayCheck.all_sites]
  unfold col columns
  constructor
  · intro h
    refine ⟨fun i => decide_eq_true fun r l => ?_,?_⟩
    · have z := of_decide_eq_true (h i) r l
      exact ⟨z.1,z.2.1⟩
    rintro ⟨r,i⟩ l
    exact (of_decide_eq_true (h i) r l).2.2
  rintro ⟨hb,he⟩ i
  apply decide_eq_true
  intro r l
  have z := of_decide_eq_true (hb i) r l
  exact ⟨z.1,z.2,he (r,i) l⟩

theorem original :
    PayBranch.once x T = true ↔ PayHeader.fixed x ∧ Five x (residual x T) ∧
      ∀ t, basis (treeBook x T) (x.data.tiers t) (x.expansion t) = true ∧
        extraOK x.data.e x.data.q (x.data.tiers t) = true := by
  rw [PayHeader.once_iff,five_iff,five_iff]
  apply and_congr_right
  intro _
  simp only [splitSite,← splitTier]
  exact ⟨fun h => ⟨fun i => (h i).1,fun t i => (h i).2 t⟩,
    fun h i => ⟨h.1 i,fun t => h.2 t i⟩⟩

abbrev Data := (t : Bool) → BasisZ.Tables x.data.n (x.data.tiers t).l

variable (a : Data x) (δ : Bool → ℕ)

def Binds : Prop := ∀ t, BasisZ.Binds (x.data.tiers t) (a t) ∧
  x.expansion t = BasisZ.expansion (x.data.tiers t) (a t)

def Guard : Prop := ∀ t, BasisZ.Room (a t) C ∧ (a t).σF + δ t = (a t).σR

structure Checked (x : Input) (T : TreeCache x) (C : PayShare.Columns)
    (a : Data x) (δ : Bool → ℕ) : Prop where
  fixed : PayHeader.fixed x
  sites : Five x (residual x T)
  packed : ∀ t, BasisZ.check (a t) C = true
  aligned : ∀ t, decide ((a t).σF + δ t = (a t).σR) = true
  extra : ∀ t, Five x (ExtraZ.siteOK x.data.e x.data.q (a t) (δ t))
/-- Under the column precheck and binding, the checked header is equivalent to the guard together with the original one-time test. -/
theorem checked_iff (hs : PaySite.pre x T C = true) (hb : Binds x a) :
    Checked x T C a δ ↔ Guard x C a δ ∧ PayBranch.once x T = true := by
  have p (t : Bool) := BasisZ.basis_iff _ _ C (source x T C hs) (hb t).1
  have e (t : Bool) (hd : (a t).σF + δ t = (a t).σR) :
      Five x (ExtraZ.siteOK x.data.e x.data.q (a t) (δ t)) ↔
        extraOK x.data.e x.data.q (x.data.tiers t) = true := by
    rw [five_iff,← PayCheck.all_sites]
    exact ExtraZ.extra_iff _ _ _ _ (hb t).1 hd
  rw [original]
  constructor
  · intro h
    have hd (t : Bool) := of_decide_eq_true (h.aligned t)
    refine ⟨fun t => ⟨((p t).mp (h.packed t)).1,hd t⟩,h.fixed,h.sites,fun t => ⟨?_,
      (e t (hd t)).mp (h.extra t)⟩⟩
    rw [(hb t).2]
    exact ((p t).mp (h.packed t)).2
  rintro ⟨g,u,v,k⟩
  refine ⟨u,v,fun t => (p t).mpr ⟨(g t).1,?_⟩,fun t => decide_eq_true (g t).2,
    fun t => (e t (g t).2).mpr (k t).2⟩
  rw [← (hb t).2]
  exact (k t).1

end BasisHeader
