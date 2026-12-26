import Tests.Upper.Receipts.PinnedReserves

namespace GaugePin
open Gauge PayTab

theorem zeroTree (s fuel n a : ℕ) :
    PayShift.build s 0 (fun _ => 0) fuel n a = (0,0) := by
  induction fuel generalizing n a with
  | zero => rfl
  | succ fuel ih =>
    rw [PayShift.build]
    split
    · rfl
    split
    · rfl
    simp only [ih,PayShift.combine_eq,PayPack.combine,mul_zero,add_zero,max_self]

theorem zeroPacked (n l : ℕ) (c : PayShare.Columns) :
    BasisZ.check (GaugeIdentity.zeros n l) c = true := by
  have col : BasisZ.column c 0 (fun _ => 0) (fun _ : Fin n => 0) = true := by
    have ext : BasisZ.extendZ (fun _ : Fin n => 0) = fun _ => 0 := by
      funext i
      unfold BasisZ.extendZ
      split <;> rfl
    simp only [BasisZ.column,BasisPack.check,ext,PayShift.balanced,zeroTree,
      PayPack.mix,zero_mul,abs_zero,Finset.sum_const_zero,sub_zero]
    unfold BasisPack.compareCell
    simp
  exact PayCheck.all_sites.mpr fun _ => PayCheck.all_sites.mpr fun _ =>
    Bool.and_eq_true_iff.mpr ⟨col,col⟩

/-- Same width-0 source and width-1 mutant, both with the real site type.
The external test distinguishes them without evaluating a production file. -/
theorem livePadding (c : PayShare.Columns) :
    let a := GaugeIdentity.zeros 16796 0
    let b := pad a
    BasisZ.check a c = true ∧ BasisZ.check b c = true ∧
    ExtraZ.check SiteIndex.numbering GaugeIdentity.weight a 40 = true ∧
    ExtraZ.check SiteIndex.numbering GaugeIdentity.weight b 40 = true ∧
    check a (own a) = true ∧ check b (own a) = false := by
  dsimp only
  refine ⟨zeroPacked _ _ _,?_,GaugeIdentity.extraZero _ _ _,?_,(exactPin _ _).mpr rfl,padReject _⟩
  · rw [paddedZero]
    exact zeroPacked _ _ _
  · rw [paddedZero]
    exact GaugeIdentity.extraZero _ _ _

variable {n : ℕ}

theorem treeMax (s : ℕ) (β γ : ℤ) (fuel n : ℕ) (f : Packed.Vec) :
    (PayPack.tree s β fuel n f).2 = (PayPack.tree s γ fuel n f).2 := by
  induction fuel generalizing n f with
  | zero => rfl
  | succ fuel ih =>
    rw [PayPack.tree,PayPack.tree]
    split
    · rfl
    split
    · rfl
    exact congrArg₂ max (ih (n/2) f) (ih (n-n/2) fun i => f (n/2+i))

theorem columnRebias {C : PayShare.Columns} {b : PayCheck.Book n} (src : BasisZ.Source C b)
    {β γ : ℤ} (le : β ≤ γ) (x : FreeRound.Vec) (g : Fin n → ℤ)
    (ok : BasisZ.column C β x g = true) : BasisZ.column C γ x g = true := by
  have mix := PayPack.mixSpec src.1 src.2 x
  obtain ⟨fit,eq⟩ := (BasisPack.check_iff (g := BasisZ.extendZ g) (β := β) src.1 mix).mp ok
  refine (BasisPack.check_iff (g := BasisZ.extendZ g) (β := γ) src.1 mix).mpr ⟨?_,eq⟩
  have same : (PayShift.balanced 152 γ n (BasisZ.extendZ g)).2 =
      (PayShift.balanced 152 β n (BasisZ.extendZ g)).2 := by
    rw [PayShift.balanced_eq,PayShift.balanced_eq]
    exact treeMax _ _ _ _ _ _
  unfold BasisPack.room at fit ⊢
  rw [same]
  exact ⟨fit.1.trans le,fit.2⟩

variable (p : Packet) (v : TreeCache (input p)) (C : PayShare.Columns)
  {d : ContourParts.Directory} {cc cap : ℕ} {ns : List ℕ}

theorem biasEvidence (h : Evidence p v C d cc cap ns) :
    Evidence (other p) v C d cc cap ns := by
  have src := BasisHeader.source (input p) v C h.paid.columns
  refine ⟨h.path,h.pos,h.ready,h.paid,h.fixed,h.sites,fun t => ?_,h.extra,h.ranges,h.chains,
    h.seed,h.keys,h.masks,h.work⟩
  refine PayCheck.all_sites.mpr fun r => PayCheck.all_sites.mpr fun j => ?_
  have z := Bool.and_eq_true_iff.mp
    (PayCheck.all_sites.mp (PayCheck.all_sites.mp (h.packed t) r) j)
  exact Bool.and_eq_true_iff.mpr
    ⟨columnRebias src (β := (tables p t).βX) (γ := (tables p t).βX+1) (by omega) _ _ z.1,z.2⟩


theorem namedSurvivor (h : Evidence p v C d cc cap ns) :
    other p ≠ p ∧ Evidence (other p) v C d cc cap ns ∧
    both (other p) (fun t => own (tables p t)) = false :=
  ⟨otherNe p,biasEvidence p v C h,biasReject p⟩

end GaugePin
